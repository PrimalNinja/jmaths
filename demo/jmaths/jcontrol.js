// JControl: a control vector and the machine that walks it. A control vector is a program held as data: an
// N x 3 JMatrix of (operation, addressing mode, operand) triples. The walker keeps a program counter, an
// accumulator, a memory map and any number of ordinal-numbered stacks, and runs within a step budget.
// Operations are entries of the machine's own operations object, fn(objOperand_a, intEntry_a) with the operand
// already resolved through its mode, so a new one is an assignment on the machine that gets it; the opcodes are
// the sorted operation names, which keeps the program a matrix of integers (storable, maskable, computable).
// Proofs are programs: proof() on a number, a matrix or this machine writes rows the machine runs, verify(rows)
// runs them, and the claim / grant / axiom* / check* operations are what such a program is made of.
// Copyright Cyborg Unicorn Pty Ltd
//
// Needs jnumber.js and jmatrix.js.
//
// Addressing modes (the machine's addressing object): immediate (the operand is the value), direct (the operand is a memory
// address), indirect (the operand is the address of a cell holding the address), accumulator (the value is the
// accumulator; the operand is ignored).
//
// Control flow is arithmetic where the division paper makes it so: jumpTo with a # target halts the machine, a
// #' target falls through, so a branch is a target multiplied by a gate (c/c)' and no compare-and-branch exists.
// Popping an empty stack reads by the machine's absence policy: poison halts, ghost skips the instruction, zero
// reads zero.

/** @constructor */
function JControl()
{
	var m_objThis = this;

	var m_objProgram = null;		// the control vector, N x 3
	var m_arrPrograms = [];			// other control vectors, by ordinal, for substitute
	var m_objMemory = null;			// a JMatrix map, address -> cell
	var m_objStacks = {};			// ordinal -> array of JNumbers
	var m_objAccumulator = null;
	var m_arrReturns = [];			// return addresses for call
	var m_intCounter = 0;
	var m_intSteps = 0;
	var m_intBudget = 0;
	var m_strAbsence = 'poison';
	var m_strState = 'ready';		// ready, running, ended, halted, poisoned, aborted, budget
	var m_objStoppedAt = null;		// where a run aborted: { intEntry, strName, objNode }, or null
	var m_objHalted = null;			// where a run halted: { intEntry, strReason }, or null
	var m_objMode = { divideByZero: true, infinitesimal: false, negativePrimes: false, onPoison: 'carry', onGhost: 'carry' };
	var m_intProofMode = 0;			// proof programs: the modes the axiom operations judge under (divideByZero 1, infinitesimal 2, negativePrimes 4)
	var m_intGrants = 0;			// proof programs: the needs granted by the reader before the next axiom operation (1 operands defined, 2 divisor nonzero)

	// proof programs: one axiom operation - the accumulator holds the first operand's guarantee mask, the operand the
	// second's; the needs of the operation are checked (each real, or divideByZero on, or granted; a divisor
	// nonzero, or divideByZero on, or granted) and the mask of what the operation gives replaces the accumulator.
	// This is the machine's reading of the axioms; JNumber's axioms table is the writer's, so a run checks one against
	// the other
	function axiomStep(strOp_a, objOperand_a, intEntry_a)
	{
		var objAxiom = number(0).axioms[strOp_a];
		var objA = guaranteeRecord(m_objAccumulator.toNumber(), 'accumulator');
		var objB = guaranteeRecord(objOperand_a.toNumber(), 'operand');
		var objMode = { divideByZero: (m_intProofMode & 1) === 1, infinitesimal: (m_intProofMode & 2) === 2, negativePrimes: (m_intProofMode & 4) === 4 };
		var arrGrantNames = ['operands defined', 'divisor nonzero'];
		var intI = 0;
		var intJ = 0;
		var blnGranted = false;
		var strHalt = '';

		// each need is discharged by the operands' guarantees or the mode (the axiom's own reading), else by a grant
		for (intI = 0; intI < objAxiom.arrNeeds.length && strHalt === ''; intI = intI + 1)
		{
			if (objAxiom.arrNeeds[intI].fnDischarge(objA, objB, objMode) === null)
			{
				blnGranted = false;

				for (intJ = 0; intJ < arrGrantNames.length; intJ = intJ + 1)
				{
					if (arrGrantNames[intJ] === objAxiom.arrNeeds[intI].strName && (m_intGrants & (1 << intJ)) !== 0)
					{
						blnGranted = true;
					}
					else
					{
						doNothing();
					}
				}

				if (!blnGranted)
				{
					strHalt = strOp_a + ': ' + objAxiom.arrNeeds[intI].strName + ' is not discharged';
				}
				else
				{
					// granted: the operands are taken to have what was granted, for what the axiom gives
					if (intI === 1)
					{
						objB.arrGuarantees.push('nonzero');
					}
					else
					{
						objA.arrGuarantees.push('real');
						objB.arrGuarantees.push('real');
					}
				}
			}
			else
			{
				doNothing();
			}
		}

		if (strHalt !== '')
		{
			haltAt(intEntry_a, strHalt);
		}
		else
		{
			m_objThis.setAccumulator(number(guaranteeMaskOf(objAxiom.fnGives(objA, objB, objMode))));
		}

		m_intGrants = 0;
	}

	function doNothing()
	{
	}

	// proof programs: the guarantees a value carries - real 1, nonzero 2, nonnegative 4; a poison 8, a ghost 16
	function guaranteeMask(objValue_a)
	{
		var intResult = 0;

		if (objValue_a.isUndefined())
		{
			intResult = (objValue_a.toString() === '#') ? 8 : 16;
		}
		else
		{
			intResult = 1 | (objValue_a.isZero() ? 0 : 2) | ((objValue_a.sign() >= 0) ? 4 : 0);
		}

		return intResult;
	}

	// proof programs: a list of guarantee names to the mask
	function guaranteeMaskOf(arrGuarantees_a)
	{
		var intResult = 0;
		var intI = 0;

		for (intI = 0; intI < arrGuarantees_a.length; intI = intI + 1)
		{
			intResult = intResult | ((arrGuarantees_a[intI] === 'real') ? 1 : ((arrGuarantees_a[intI] === 'nonzero') ? 2 : ((arrGuarantees_a[intI] === 'nonnegative') ? 4 : 0)));
		}

		return intResult;
	}

	// a halt with its reason, recorded with the entry
	// proof programs: a guarantee mask back to a JNumber proof record (what the axioms read)
	function guaranteeRecord(intMask_a, strWhat_a)
	{
		var arrGuarantees = [];

		if ((intMask_a & 1) === 1)
		{
			arrGuarantees.push('real');
		}
		else
		{
			doNothing();
		}

		if ((intMask_a & 2) === 2)
		{
			arrGuarantees.push('nonzero');
		}
		else
		{
			doNothing();
		}

		if ((intMask_a & 4) === 4)
		{
			arrGuarantees.push('nonnegative');
		}
		else
		{
			doNothing();
		}

		return { blnLiteral: false, strValue: strWhat_a, arrGuarantees: arrGuarantees, intStep: 0, intSlot: 0 };
	}

	function haltAt(intEntry_a, strReason_a)
	{
		m_objHalted = { intEntry: intEntry_a, strReason: strReason_a };
		m_strState = 'halted';
	}

	// a JMatrix of the source (or an empty map), with this machine as its machine
	function matrix(varSource_a)
	{
		return new JMatrix(varSource_a, m_objThis);
	}

	// a JNumber in the machine's mode
	function number(varValue_a)
	{
		return new JNumber(varValue_a, m_objThis).mode(m_objMode);
	}

	// the operation names in opcode order
	function opcodeNames()
	{
		var arrResult = [];
		var strKey = '';

		for (strKey in m_objThis.operations)
		{
			if (m_objThis.operations.hasOwnProperty(strKey))
			{
				arrResult.push(strKey);
			}
			else
			{
				doNothing();
			}
		}

		arrResult.sort();

		return arrResult;
	}

	// the opcode of an operation: its position in the operation names sorted, so a program assembled by one machine
	// runs on any other with the same operations
	function opcodeOf(strName_a)
	{
		var arrNames = opcodeNames();
		var intResult = -1;
		var intI = 0;

		if (!m_objThis.operations.hasOwnProperty(strName_a))
		{
			throw new Error('JControl: no operation named ' + strName_a);
		}

		for (intI = 0; intI < arrNames.length && intResult < 0; intI = intI + 1)
		{
			if (arrNames[intI] === strName_a)
			{
				intResult = intI;
			}
			else
			{
				doNothing();
			}
		}

		return intResult;
	}

	// the operand of an entry resolved through its addressing mode
	function resolve(intMode_a, objOperand_a)
	{
		var objResult = null;

		if (intMode_a === m_objThis.addressing.immediate)
		{
			objResult = number(objOperand_a);
		}
		else if (intMode_a === m_objThis.addressing.direct)
		{
			objResult = number(m_objMemory.cell([objOperand_a.toNumber()]));
		}
		else if (intMode_a === m_objThis.addressing.indirect)
		{
			objResult = number(m_objMemory.cell([m_objMemory.cell([objOperand_a.toNumber()]).toNumber()]));
		}
		else if (intMode_a === m_objThis.addressing.accumulator)
		{
			objResult = number(m_objAccumulator);
		}
		else
		{
			throw new Error('JControl: unknown addressing mode ' + intMode_a);
		}

		return objResult;
	}
	this.absence = function(strPolicy_a)
	{
		if (strPolicy_a !== 'poison' && strPolicy_a !== 'ghost' && strPolicy_a !== 'zero')
		{
			throw new Error('JControl: absence must be poison, ghost or zero');
		}

		m_strAbsence = strPolicy_a;
		m_objMemory.absence(strPolicy_a);

		return m_objThis;
	};

	this.accumulator = function()
	{
		return m_objAccumulator;
	};

	// the addressing modes by name, as a program stores them
	this.addressing = { immediate: 0, direct: 1, indirect: 2, accumulator: 3 };

	// a control vector (N x 3 JMatrix) from rows of [operation name, mode name, operand]; an operand may be a
	// number, a decimal string or a JNumber; a missing operand is 0
	this.assemble = function(arrRows_a)
	{
		var arrCells = [];
		var objLabels = {};
		var intEntry = 0;
		var intI = 0;
		var intOpcode = 0;
		var varOperand = null;

		// labels: a row that is a string names the entry that follows it; an operand that is a label is its entry;
		// a fourth column, a comment, is ignored
		for (intI = 0; intI < arrRows_a.length; intI = intI + 1)
		{
			if (typeof arrRows_a[intI] === 'string')
			{
				if (objLabels.hasOwnProperty(arrRows_a[intI]))
				{
					throw new Error('JControl: label ' + arrRows_a[intI] + ' defined twice');
				}

				objLabels[arrRows_a[intI]] = intEntry;
			}
			else
			{
				intEntry = intEntry + 1;
			}
		}

		for (intI = 0; intI < arrRows_a.length; intI = intI + 1)
		{
			if (typeof arrRows_a[intI] === 'string')
			{
				doNothing();
			}
			else
			{
				intOpcode = opcodeOf(arrRows_a[intI][0]);

				if (!m_objThis.addressing.hasOwnProperty(arrRows_a[intI][1]))
				{
					throw new Error('JControl: unknown mode ' + arrRows_a[intI][1] + ' at entry ' + arrCells.length);
				}

				varOperand = (arrRows_a[intI].length > 2) ? arrRows_a[intI][2] : 0;

				if (typeof varOperand === 'string' && objLabels.hasOwnProperty(varOperand))
				{
					varOperand = objLabels[varOperand];
				}
				else
				{
					doNothing();
				}

				arrCells.push([intOpcode, m_objThis.addressing[arrRows_a[intI][1]], varOperand]);
			}
		}

		return matrix(arrCells);
	};

	// the machine state: counter, steps, state, accumulator, the stacks' depths
	this.describe = function()
	{
		var objResult = { strState: m_strState, intCounter: m_intCounter, intSteps: m_intSteps, intBudget: m_intBudget, strAccumulator: m_objAccumulator.toString(), objStackDepths: {}, objStoppedAt: m_objStoppedAt };
		var strKey = '';

		for (strKey in m_objStacks)
		{
			if (m_objStacks.hasOwnProperty(strKey))
			{
				objResult.objStackDepths[strKey] = m_objStacks[strKey].length;
			}
			else
			{
				doNothing();
			}
		}

		return objResult;
	};

	// the rows of a control vector as [operation name, mode name, operand string]
	this.disassemble = function(objProgram_a)
	{
		var arrResult = [];
		var arrShape = objProgram_a.shape();
		var intI = 0;
		var intMode = 0;
		var strMode = '';
		var strKey = '';

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			intMode = objProgram_a.cell([intI, 1]).toNumber();
			strMode = '';

			for (strKey in m_objThis.addressing)
			{
				if (m_objThis.addressing.hasOwnProperty(strKey) && m_objThis.addressing[strKey] === intMode)
				{
					strMode = strKey;
				}
				else
				{
					doNothing();
				}
			}

			arrResult.push([opcodeNames()[objProgram_a.cell([intI, 0]).toNumber()], strMode, objProgram_a.cell([intI, 2]).toString()]);
		}

		return arrResult;
	};

	// stops the machine at the end of the current step
	this.halt = function(strReason_a)
	{
		m_strState = strReason_a;

		return m_objThis;
	};

	// where the last run halted: { intEntry, strReason }, or null
	this.haltedAt = function()
	{
		return m_objHalted;
	};

	// sets the program counter to an entry (checked when the step runs)
	this.jump = function(intTarget_a)
	{
		m_intCounter = intTarget_a;

		return m_objThis;
	};

	// the memory map
	this.memory = function()
	{
		return m_objMemory;
	};

	// sets extensions and policies for the machine's arithmetic: { divideByZero, infinitesimal, negativePrimes,
	// onPoison, onGhost }. onPoison 'abort' makes the first poison end the run with stoppedAt set.
	this.mode = function(objMode_a)
	{
		var strKey = '';

		for (strKey in objMode_a)
		{
			if (objMode_a.hasOwnProperty(strKey))
			{
				if (strKey === 'onPoison' || strKey === 'onGhost')
				{
					if (objMode_a[strKey] !== 'carry' && objMode_a[strKey] !== 'stop' && objMode_a[strKey] !== 'abort')
					{
						throw new Error('JControl: ' + strKey + ' must be carry, stop or abort');
					}
				}
				else if (!m_objMode.hasOwnProperty(strKey) || typeof objMode_a[strKey] !== 'boolean')
				{
					throw new Error('JControl: unknown mode ' + strKey);
				}
				else
				{
					doNothing();
				}

				m_objMode[strKey] = objMode_a[strKey];
			}
			else
			{
				doNothing();
			}
		}

		m_objMemory.mode(m_objMode);
		m_objAccumulator.mode(m_objMode);

		return m_objThis;
	};

	this.modes = function()
	{
		return { divideByZero: m_objMode.divideByZero, infinitesimal: m_objMode.infinitesimal, negativePrimes: m_objMode.negativePrimes, onPoison: m_objMode.onPoison, onGhost: m_objMode.onGhost };
	};

	// the operations by name, each (objOperand_a, intEntry_a) acting on this machine; extend by assignment before
	// assembling (opcodes are the sorted names)
	this.operations = {};

	this.operations.abs = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).abs());
	};

	this.operations.add = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).mode(m_objThis.modes()).add(objOperand_a).result());
	};

	// proof programs: the accumulator becomes the mask given (an assumption written into the proof)
	this.operations.assume = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(objOperand_a));
	};

	this.operations.axiomAdd = function(objOperand_a, intEntry_a)
	{
		axiomStep('add', objOperand_a, intEntry_a);
	};

	this.operations.axiomDivide = function(objOperand_a, intEntry_a)
	{
		axiomStep('divide', objOperand_a, intEntry_a);
	};

	this.operations.axiomMultiply = function(objOperand_a, intEntry_a)
	{
		axiomStep('multiply', objOperand_a, intEntry_a);
	};

	this.operations.axiomRemainder = function(objOperand_a, intEntry_a)
	{
		axiomStep('remainder', objOperand_a, intEntry_a);
	};

	this.operations.axiomSubtract = function(objOperand_a, intEntry_a)
	{
		axiomStep('subtract', objOperand_a, intEntry_a);
	};

	// subroutine: pushes the return address and jumps to the operand
	this.operations.call = function(objOperand_a, intEntry_a)
	{
		m_objThis.returnPush(intEntry_a + 1);
		m_objThis.jump(objOperand_a.toNumber());
	};

	// proof programs: the accumulator (a mode value) is one of the addressing modes
	this.operations.checkMode = function(objOperand_a, intEntry_a)
	{
		var intMode = m_objAccumulator.isUndefined() ? -1 : m_objAccumulator.toNumber();
		var blnFound = false;
		var strKey = '';

		for (strKey in m_objThis.addressing)
		{
			if (m_objThis.addressing.hasOwnProperty(strKey) && m_objThis.addressing[strKey] === intMode)
			{
				blnFound = true;
			}
			else
			{
				doNothing();
			}
		}

		if (!blnFound)
		{
			haltAt(intEntry_a, 'mode ' + m_objAccumulator.toString() + ' is not an addressing mode');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the accumulator is not zero (and not a mark)
	this.operations.checkNonzero = function(objOperand_a, intEntry_a)
	{
		if (m_objAccumulator.isUndefined() || m_objAccumulator.isZero())
		{
			haltAt(intEntry_a, 'check failed: ' + m_objAccumulator.toString() + ' is not nonzero');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the accumulator (an opcode) is below the operand (the operation count)
	this.operations.checkOpcode = function(objOperand_a, intEntry_a)
	{
		if (m_objAccumulator.isUndefined() || m_objAccumulator.sign() < 0 || m_objAccumulator.compare(objOperand_a) >= 0)
		{
			haltAt(intEntry_a, 'opcode ' + m_objAccumulator.toString() + ' names no operation');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the accumulator is a real value or a mark (anything a cell can hold passes; a plan does not reach here)
	this.operations.checkOperand = function(objOperand_a, intEntry_a)
	{
		doNothing();
	};

	// proof programs: the accumulator is above zero
	this.operations.checkPositive = function(objOperand_a, intEntry_a)
	{
		if (m_objAccumulator.isUndefined() || m_objAccumulator.sign() <= 0)
		{
			haltAt(intEntry_a, 'check failed: ' + m_objAccumulator.toString() + ' is not positive');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the accumulator (a jump target) is below the operand's memory cell (the program length)
	this.operations.checkTarget = function(objOperand_a, intEntry_a)
	{
		if (m_objAccumulator.isUndefined() || m_objAccumulator.sign() < 0 || m_objAccumulator.compare(objOperand_a) >= 0)
		{
			haltAt(intEntry_a, 'target ' + m_objAccumulator.toString() + ' is outside the program');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the accumulator is zero
	this.operations.checkZero = function(objOperand_a, intEntry_a)
	{
		if (m_objAccumulator.isUndefined() || !m_objAccumulator.isZero())
		{
			haltAt(intEntry_a, 'check failed: ' + m_objAccumulator.toString() + ' is not zero');
		}
		else
		{
			doNothing();
		}
	};

	// proof programs: the guarantees a literal carries, as a mask - real 1, nonzero 2, nonnegative 4, poison 8, ghost 16
	this.operations.claim = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(guaranteeMask(objOperand_a)));
	};

	this.operations.divide = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).mode(m_objThis.modes()).divide(objOperand_a).result());
	};

	// the accumulator becomes its own gate (acc/acc)': 1 when non-zero, #' when zero. The test of the machine.
	this.operations.gate = function(objOperand_a, intEntry_a)
	{
		var objGate = number(m_objThis.accumulator()).upTack().mode(m_objThis.modes());

		m_objThis.setAccumulator(number(objGate).mode(m_objThis.modes()).divide(objGate).result());
	};

	// proof programs: the reader grants a need for the next axiom operation (1 operands defined, 2 divisor nonzero)
	this.operations.grant = function(objOperand_a, intEntry_a)
	{
		m_intGrants = m_intGrants | objOperand_a.toNumber();
	};

	this.operations.halt = function(objOperand_a, intEntry_a)
	{
		m_objThis.halt('halted');
	};

	// jumps to the operand; the walker has already turned a #' operand into a fall-through and a # into a halt
	this.operations.jumpTo = function(objOperand_a, intEntry_a)
	{
		m_objThis.jump(objOperand_a.toNumber());
	};

	this.operations.load = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(objOperand_a);
	};

	this.operations.multiply = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).mode(m_objThis.modes()).multiply(objOperand_a).result());
	};

	this.operations.negate = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).negate());
	};

	// proof programs: a line that does nothing but carry its comment
	this.operations.note = function(objOperand_a, intEntry_a)
	{
		doNothing();
	};

	// pops stack n (the operand) into the accumulator
	this.operations.pop = function(objOperand_a, intEntry_a)
	{
		var objValue = m_objThis.pop(objOperand_a.toNumber());

		if (objValue.isUndefined() && objValue.toString() === "#'")
		{
			doNothing();
		}
		else
		{
			m_objThis.setAccumulator(objValue);
		}
	};

	// proof programs: the modes the axiom operations judge under
	this.operations.proofMode = function(objOperand_a, intEntry_a)
	{
		m_intProofMode = objOperand_a.toNumber();
	};

	// pushes the accumulator on stack n (the operand)
	this.operations.push = function(objOperand_a, intEntry_a)
	{
		m_objThis.push(objOperand_a.toNumber(), m_objThis.accumulator());
	};

	this.operations.remainder = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).mode(m_objThis.modes()).remainder(objOperand_a).result());
	};

	this.operations['return'] = function(objOperand_a, intEntry_a)
	{
		m_objThis.jump(m_objThis.returnPop());
	};

	// shifts the accumulator's trits by the operand: times 3^k or divided by 3^k
	this.operations.shiftTrits = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).shiftTrits(objOperand_a.toNumber()));
	};

	this.operations.sqrt = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).sqrt());
	};

	// stores the accumulator at the memory address the operand gives (immediate: the address itself; direct: the
	// address held at that address)
	this.operations.store = function(objOperand_a, intEntry_a)
	{
		m_objThis.memory().set([objOperand_a.toNumber()], m_objThis.accumulator());
	};

	// runs the registered control vector of that ordinal in this machine, then continues
	this.operations.substitute = function(objOperand_a, intEntry_a)
	{
		m_objThis.runProgram(objOperand_a.toNumber());
	};

	this.operations.subtract = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).mode(m_objThis.modes()).subtract(objOperand_a).result());
	};

	this.operations.tritAnd = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).tritAnd(objOperand_a));
	};

	this.operations.tritNot = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).tritNot());
	};

	this.operations.tritOr = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).tritOr(objOperand_a));
	};

	this.operations.tritXor = function(objOperand_a, intEntry_a)
	{
		m_objThis.setAccumulator(number(m_objThis.accumulator()).tritXor(objOperand_a));
	};

	// the program as it will run: entries decoded, the budget, the other programs' sizes. Nothing runs.
	this.plan = function()
	{
		var objResult = { arrEntries: m_objThis.disassemble(m_objProgram), intBudget: m_intBudget, arrProgramSizes: [] };
		var intI = 0;

		for (intI = 0; intI < m_arrPrograms.length; intI = intI + 1)
		{
			objResult.arrProgramSizes.push(m_arrPrograms[intI].shape()[0]);
		}

		return objResult;
	};

	// pops stack n into a JNumber; an empty stack reads by the absence policy, and under poison also halts
	this.pop = function(intOrdinal_a)
	{
		var objResult = null;

		if (m_objStacks.hasOwnProperty(intOrdinal_a) && m_objStacks[intOrdinal_a].length > 0)
		{
			objResult = m_objStacks[intOrdinal_a].pop();
		}
		else if (m_strAbsence === 'zero')
		{
			objResult = number(0);
		}
		else if (m_strAbsence === 'ghost')
		{
			objResult = number("#'");
		}
		else
		{
			objResult = number('#');
			m_strState = 'poisoned';
		}

		return objResult;
	};

	// sets the control vector to run: a JMatrix N x 3, or rows for assemble
	this.program = function(varProgram_a)
	{
		m_objProgram = (varProgram_a instanceof JMatrix) ? varProgram_a : m_objThis.assemble(varProgram_a);

		if (m_objProgram.shape() === null || m_objProgram.shape().length !== 2 || m_objProgram.shape()[1] !== 3)
		{
			throw new Error('JControl: a program is an N x 3 matrix');
		}

		return m_objThis;
	};

	// registers another control vector for substitute, returning its ordinal
	this.programRegister = function(varProgram_a)
	{
		m_arrPrograms.push((varProgram_a instanceof JMatrix) ? varProgram_a : m_objThis.assemble(varProgram_a));

		return m_arrPrograms.length - 1;
	};

	// the proof of the loaded control vector as a control vector: one line per claim about each entry (its opcode
	// names an operation, its mode is an addressing mode, its operand is a value or a mark, an immediate jumpTo or
	// call lands inside the program), checked by the check operations, which halt at the first that fails
	this.proof = function()
	{
		var arrRows = [];
		var arrNames = opcodeNames();
		var intEntries = (m_objProgram === null) ? 0 : m_objProgram.shape()[0];
		var intI = 0;
		var intOpcode = 0;
		var strName = '';

		arrRows.push(['proofMode', 'immediate', 0, 'a control vector of ' + intEntries + ' entries']);
		arrRows.push(['load', 'immediate', intEntries, 'the program length']);
		arrRows.push(['checkPositive', 'immediate', 0, 'a program is loaded']);
		arrRows.push(['store', 'immediate', 0, '']);

		for (intI = 0; intI < intEntries; intI = intI + 1)
		{
			intOpcode = m_objProgram.cell([intI, 0]).isUndefined() ? -1 : m_objProgram.cell([intI, 0]).toNumber();
			strName = (intOpcode >= 0 && intOpcode < arrNames.length) ? arrNames[intOpcode] : '?';
			arrRows.push(['load', 'immediate', m_objProgram.cell([intI, 0]).toString(), 'entry ' + intI + ': ' + strName]);
			arrRows.push(['checkOpcode', 'immediate', arrNames.length, 'the opcode names an operation']);
			arrRows.push(['load', 'immediate', m_objProgram.cell([intI, 1]).toString(), '']);
			arrRows.push(['checkMode', 'immediate', 0, 'the mode is immediate, direct, indirect or accumulator']);
			if (m_objProgram.cell([intI, 2]).isUndefined())
			{
				// a mark operand is the walker's own halt (poison) or step-aside (ghost); claimed, not loaded
				arrRows.push(['claim', 'immediate', m_objProgram.cell([intI, 2]).toString(), 'the operand is a mark']);
			}
			else
			{
				arrRows.push(['load', 'immediate', m_objProgram.cell([intI, 2]).toString(), '']);
				arrRows.push(['checkOperand', 'immediate', 0, 'the operand is a real value']);
			}

			if ((strName === 'jumpTo' || strName === 'call') && m_objProgram.cell([intI, 1]).toNumber() === m_objThis.addressing.immediate && !m_objProgram.cell([intI, 2]).isUndefined())
			{
				arrRows.push(['checkTarget', 'direct', 0, 'the target is an entry of the program']);
			}
			else
			{
				doNothing();
			}
		}

		return arrRows;
	};

	// a proof program as text a person can read: one line per entry, the comment after it
	this.proofText = function(arrRows_a)
	{
		var arrLines = [];
		var intI = 0;
		var intEntry = 0;

		for (intI = 0; intI < arrRows_a.length; intI = intI + 1)
		{
			if (typeof arrRows_a[intI] === 'string')
			{
				arrLines.push(arrRows_a[intI] + ':');
			}
			else
			{
				arrLines.push(intEntry + ': ' + arrRows_a[intI][0] + ' ' + arrRows_a[intI][1] + ' ' + String(arrRows_a[intI][2]) + ((arrRows_a[intI].length > 3 && arrRows_a[intI][3] !== '') ? '    ; ' + arrRows_a[intI][3] : ''));
				intEntry = intEntry + 1;
			}
		}

		return arrLines.join('\n');
	};

	this.push = function(intOrdinal_a, varValue_a)
	{
		if (!m_objStacks.hasOwnProperty(intOrdinal_a))
		{
			m_objStacks[intOrdinal_a] = [];
		}
		else
		{
			doNothing();
		}

		m_objStacks[intOrdinal_a].push(number(varValue_a));

		return m_objThis;
	};

	// clears the machine's state - memory, stacks, return addresses, accumulator, counter, where it stopped - as
	// it was when constructed; the loaded program, the registered programs, the modes and the absence policy stay.
	// A program that expects a fresh machine (unset memory, empty stacks) calls this before loading
	this.reset = function()
	{
		m_objMemory = matrix();
		m_objMemory.mode(m_objMode);
		m_objMemory.absence(m_strAbsence);
		m_objStacks = {};
		m_arrReturns = [];
		m_objAccumulator = number(0);
		m_intCounter = 0;
		m_intSteps = 0;
		m_strState = 'ready';
		m_objStoppedAt = null;
		m_objHalted = null;
		m_intProofMode = 0;
		m_intGrants = 0;

		return m_objThis;
	};

	// pushes a return address for call; pops one for return
	this.returnPop = function()
	{
		if (m_arrReturns.length === 0)
		{
			throw new Error('JControl: return with no call');
		}

		return m_arrReturns.pop();
	};

	this.returnPush = function(intAddress_a)
	{
		m_arrReturns.push(intAddress_a);

		return m_objThis;
	};

	// runs from the current counter until the program ends, halts, is poisoned, or the budget is spent.
	// Returns describe().
	// runs until the program ends, halts, poisons, aborts or the step budget runs out. The callback, if given,
	// is called after every step with this machine and the entry just run; an abort from a cell whose mode says
	// abort halts the run with stoppedAt set to the entry and the node.
	/** @param {number} intBudget_a @param {Function=} fnAfter_a */
	this.run = function(intBudget_a, fnAfter_a)
	{
		var arrShape = null;
		var intOpcode = 0;
		var intMode = 0;
		var objOperand = null;
		var objResolved = null;
		var strName = '';
		var intEntry = 0;
		var arrNames = opcodeNames();

		if (m_objProgram === null)
		{
			throw new Error('JControl: no program set');
		}

		if (intBudget_a % 1 !== 0 || intBudget_a < 1)
		{
			throw new Error('JControl: run needs a step budget');
		}

		if (fnAfter_a !== undefined && typeof fnAfter_a !== 'function')
		{
			throw new Error('JControl: run callback must be a function');
		}

		arrShape = m_objProgram.shape();
		m_intBudget = intBudget_a;
		m_strState = 'running';

		while (m_strState === 'running')
		{
			if (m_intCounter < 0 || m_intCounter >= arrShape[0])
			{
				m_strState = 'ended';
			}
			else if (m_intSteps >= m_intBudget)
			{
				m_strState = 'budget';
			}
			else
			{
				intEntry = m_intCounter;
				intOpcode = m_objProgram.cell([intEntry, 0]).toNumber();
				intMode = m_objProgram.cell([intEntry, 1]).toNumber();
				objOperand = m_objProgram.cell([intEntry, 2]);

				if (intOpcode < 0 || intOpcode >= arrNames.length)
				{
					throw new Error('JControl: unknown opcode ' + intOpcode + ' at entry ' + intEntry);
				}

				strName = arrNames[intOpcode];
				m_intCounter = m_intCounter + 1;
				m_intSteps = m_intSteps + 1;
				objResolved = resolve(intMode, objOperand);

				if (strName === 'claim')
				{
					// a claim takes a mark as it takes a value: the mark is what is claimed
					m_objThis.operations.claim(objResolved, intEntry);
				}
				else if (objResolved.isUndefined() && objResolved.toString() === "#'")
				{
					// a ghost operand: the entry steps aside
					doNothing();
				}
				else if (objResolved.isUndefined())
				{
					m_strState = 'poisoned';
				}
				else
				{
					try
					{
						m_objThis.operations[strName](objResolved, intEntry);
					}
					catch (objError)
					{
						if (objError.objJNumberAbort === undefined)
						{
							throw objError;
						}

						m_strState = 'aborted';
						m_objStoppedAt = { intEntry: intEntry, strName: strName, objNode: objError.objJNumberAbort };
					}
				}

				if (fnAfter_a !== undefined)
				{
					fnAfter_a(m_objThis, intEntry);
				}
				else
				{
					doNothing();
				}
			}
		}

		return m_objThis.describe();
	};

	// runs a registered control vector to completion in this machine, then returns here
	this.runProgram = function(intOrdinal_a)
	{
		var objSaved = m_objProgram;
		var intSavedCounter = m_intCounter;

		if (intOrdinal_a < 0 || intOrdinal_a >= m_arrPrograms.length)
		{
			throw new Error('JControl: no program ' + intOrdinal_a);
		}

		m_objProgram = m_arrPrograms[intOrdinal_a];
		m_intCounter = 0;
		m_objThis.run(m_intBudget);
		m_objProgram = objSaved;
		m_intCounter = intSavedCounter;

		if (m_strState === 'ended')
		{
			m_strState = 'running';
		}
		else
		{
			doNothing();
		}

		return m_objThis;
	};

	this.setAccumulator = function(varValue_a)
	{
		m_objAccumulator = number(varValue_a);

		return m_objThis;
	};

	// the contents of stack n, bottom first, as a 1-D JMatrix
	this.stack = function(intOrdinal_a)
	{
		var objResult = matrix();
		var intI = 0;

		objResult.mode(m_objMode);

		if (m_objStacks.hasOwnProperty(intOrdinal_a))
		{
			objResult.shape([m_objStacks[intOrdinal_a].length]);

			for (intI = 0; intI < m_objStacks[intOrdinal_a].length; intI = intI + 1)
			{
				objResult.set([intI], m_objStacks[intOrdinal_a][intI]);
			}
		}
		else
		{
			objResult.shape([0]);
		}

		return objResult;
	};

	// where the last run aborted: { intEntry, strName, objNode }, or null
	this.stoppedAt = function()
	{
		return m_objStoppedAt;
	};

	// runs a proof program (rows from any proof()) on a fresh machine: verified when the program ends, otherwise the
	// entry it halted at and the reason
	this.verify = function(arrRows_a)
	{
		var objMachine = new JControl();
		var objState = null;
		var objResult = { blnVerified: false, intEntry: -1, strReason: '' };

		objMachine.program(arrRows_a);
		objState = objMachine.run(1000000 + arrRows_a.length * 10);

		if (objState.strState === 'ended')
		{
			objResult.blnVerified = true;
		}
		else if (objState.strState === 'halted')
		{
			objResult.intEntry = objMachine.haltedAt().intEntry;
			objResult.strReason = objMachine.haltedAt().strReason;
		}
		else
		{
			objResult.strReason = 'the proof program ' + objState.strState;
		}

		return objResult;
	};

	m_objThis.reset();
}
