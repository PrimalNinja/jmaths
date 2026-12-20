// JMatrix: a collection of JNumbers indexed by tuples. A shape makes it a matrix (every cell present), no
// shape makes it a map, and pointers('tree') makes it a tree (rows are nodes [value, count, left, right], the
// pointer cells constrained to index other rows); the same object in every case. Calculations, traversals, sets,
// reads and axioms are objects on each instance, so a new kind of any is one function assigned to that
// instance's object, never a change to this file: calculations.name(varArgument_a, objParameters_a) -> JMatrix
// or JNumber; traversals.name(objParameters_a) -> array of index tuples; sets.name(objParameters_a) -> JMatrix;
// reads.name(objParameters_a) on a tree. calculate() queues a calculation; plan(), guard() and result() are as
// on JNumber. proof() writes a program for JControl to run.
// Copyright Cyborg Unicorn Pty Ltd
//
// Needs jnumber.js.
//
// Cells are integers. A matrix may declare a scale S: a cell then stands for cell / S, which is how
// probabilities and other fractions are held exactly (default scale 10^9 when scale() is called with nothing).
// A calculation that multiplies two scaled values divides the scale back out; one that divides two of them
// multiplies it back in.
//
// A cell that is not there is read by the matrix's absence policy: 'poison' (the default, the read is #),
// 'ghost' (the read is #', it steps aside) or 'zero'. The two undefined policies switch the cells' JNumbers
// to divideByZero mode, which is what gives the two-run mask of the division paper: run a calculation under
// poison to see which results a hole reaches, under ghost to get the results the present cells support.

// JMatrix(source, machine): the source is nested arrays (rows: [1, 2, 3] is 1-D, [[..], [..]] 2-D, deeper is
// deeper) or another JMatrix; the machine is the JControl its proofs run on (verify()), carried to the matrices
// and numbers it makes. Either may be left out: new JMatrix() is an empty map, new JMatrix(rows),
// new JMatrix(rows, objMachine), new JMatrix(objMachine) - a source is told from a machine by what it is. A tree
// is new JMatrix(objMachine).pointers('tree')
/** @constructor */
function JMatrix(varSource_a, objMachine_a)
{
	var m_objThis = this;
	var m_objMachine = null;	// the JControl this matrix's proofs run on, or null
	var m_varInitial;	// the source given to the constructor, if one was

	var m_objCells = {};		// 'i,j' -> JNumber
	var m_arrShape = null;		// [rows, cols, ...] or null for a map
	var m_intScale = 1;		// a cell stands for cell / m_intScale
	var m_strAbsence = 'poison';	// what a missing cell reads as: poison, ghost or zero
	var m_objMode = { divideByZero: true, infinitesimal: false, negativePrimes: false, onPoison: 'carry', onGhost: 'carry' };	// poison absence needs divideByZero
	var m_objStoppedAt = null;	// where a calculation aborted: { arrIndices, objNode }, or null
	var m_objBuilding = null;	// the result matrix a calculation of this matrix is filling, for an abort to hand back partly done
	var m_arrEachIndices = null;	// the indices an each() of this matrix is visiting, for an abort to report the cell
	var m_objPlan = null;		// the pending chain of calculations: { strName, varArgument, objParameters, fnAfter, objPrevious } or null
	var m_strPointers = 'none';	// 'none', or 'tree': the rows are nodes [value, count, left, right] whose pointer cells index other rows
	var m_arrNodes = [];		// tree: the nodes in arrival order: { objValue, objCount, intOrdinal, intLeft, intRight, objNext, intIndex }
	var m_intRoot = -1;			// tree: the first value's node
	var m_objPoison = null;		// tree: the # node, beside the order: { objValue, objCount, intOrdinal, objNext }
	var m_objGhost = null;		// tree: the #' node, the same
	var m_objTotal = null;		// tree: values added (counts summed)
	var m_intOrdinal = 0;		// tree: arrivals so far

	// private

	// takes the cells, shape, scale, mode and absence of another matrix as this matrix's own
	function adopt(objSource_a)
	{
		m_objCells = {};
		m_arrShape = objSource_a.shape();
		m_objThis.mode(objSource_a.modes());
		m_objThis.scale(objSource_a.scale());
		m_objThis.absence(objSource_a.absence());
		objSource_a.each(function(objCell_a, arrIndices_a)
		{
			m_objCells[indexKey(arrIndices_a)] = objCell_a;
		});
		m_objStoppedAt = objSource_a.stoppedAt();
		m_objThis.objDeterminant = objSource_a.objDeterminant;
	}

	// fires a callback with a result; what it returns, if anything, replaces the result
	function after(strWhat_a, varResult_a, fnAfter_a)
	{
		var varResult = varResult_a;
		var varReturned = null;

		if (fnAfter_a !== undefined)
		{
			if (typeof fnAfter_a !== 'function')
			{
				throw new Error('JMatrix: ' + strWhat_a + ' callback must be a function');
			}

			varReturned = fnAfter_a(varResult_a, { strWhat: strWhat_a });

			if (varReturned !== undefined)
			{
				varResult = varReturned;
			}
			else
			{
				doNothing();
			}
		}
		else
		{
			doNothing();
		}

		return varResult;
	}

	// check lines: row r of a matrix sums to its scale
	function axiomRowSums(objMatrix_a, intRow_a, arrRows_a)
	{
		var arrShape = objMatrix_a.shape();
		var intJ = 0;

		arrRows_a.push(['load', 'immediate', 0, 'row ' + intRow_a + ' summed']);

		for (intJ = 0; intJ < arrShape[1]; intJ = intJ + 1)
		{
			arrRows_a.push(['add', 'immediate', objMatrix_a.cell([intRow_a, intJ]).toString(), '']);
		}

		arrRows_a.push(['subtract', 'immediate', objMatrix_a.scale(), 'less the scale']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'row ' + intRow_a + ' stochastic: it sums to the scale']);
	}

	// check lines: the argument has this matrix's shape
	function axiomSameShape(varArgument_a, arrRows_a)
	{
		var arrA = m_arrShape;
		var arrB = (varArgument_a instanceof JMatrix) ? varArgument_a.shape() : null;
		var intI = 0;

		arrRows_a.push(['load', 'immediate', (arrA === null) ? 0 : arrA.length, 'this shape has this many dimensions']);
		arrRows_a.push(['subtract', 'immediate', (arrB === null) ? ((arrA === null) ? 0 : -1) : arrB.length, 'the argument has this many']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'same shape: dimensions']);

		for (intI = 0; arrA !== null && arrB !== null && intI < arrA.length && intI < arrB.length; intI = intI + 1)
		{
			arrRows_a.push(['load', 'immediate', arrA[intI], '']);
			arrRows_a.push(['subtract', 'immediate', arrB[intI], '']);
			arrRows_a.push(['checkZero', 'immediate', 0, 'same shape: dimension ' + intI]);
		}
	}

	// the Bareiss elimination of a square matrix: { objDeterminant, intN }, exact, no division leaves the integers
	function bareiss(objMatrix_a)
	{
		var arrShape = objMatrix_a.shape();
		var arrRows = [];
		var objPrevious = numberOf(1);
		var objDeterminant = null;
		var intSign = 1;
		var intN = 0;
		var intK = 0;
		var intI = 0;
		var intJ = 0;
		var intPivot = -1;
		var arrSwap = null;

		if (arrShape === null || arrShape.length !== 2 || arrShape[0] !== arrShape[1])
		{
			throw new Error('JMatrix: a square matrix is needed');
		}

		intN = arrShape[0];

		for (intI = 0; intI < intN; intI = intI + 1)
		{
			arrRows.push([]);

			for (intJ = 0; intJ < intN; intJ = intJ + 1)
			{
				arrRows[intI].push(numberOf(objMatrix_a.cell([intI, intJ])));
			}
		}

		for (intK = 0; intK < intN - 1 && intSign !== 0; intK = intK + 1)
		{
			intPivot = -1;

			for (intI = intK; intI < intN && intPivot < 0; intI = intI + 1)
			{
				if (!arrRows[intI][intK].isZero())
				{
					intPivot = intI;
				}
				else
				{
					doNothing();
				}
			}

			if (intPivot < 0)
			{
				intSign = 0;
			}
			else
			{
				if (intPivot !== intK)
				{
					arrSwap = arrRows[intK];
					arrRows[intK] = arrRows[intPivot];
					arrRows[intPivot] = arrSwap;
					intSign = -intSign;
				}
				else
				{
					doNothing();
				}

				for (intI = intK + 1; intI < intN; intI = intI + 1)
				{
					for (intJ = intK + 1; intJ < intN; intJ = intJ + 1)
					{
						arrRows[intI][intJ] = numberOf(arrRows[intI][intJ]).multiply(arrRows[intK][intK]).subtract(numberOf(arrRows[intI][intK]).multiply(arrRows[intK][intJ])).divide(objPrevious).result();
					}
				}

				objPrevious = arrRows[intK][intK];
			}
		}

		objDeterminant = (intSign === 0 || intN === 0) ? numberOf((intN === 0) ? 1 : 0) : numberOf(arrRows[intN - 1][intN - 1]).multiply(intSign).result();

		return { objDeterminant: objDeterminant, intN: intN };
	}

	// runs one calculation of this matrix now and returns its result matrix; an abort inside hands back the partly
	// built result with stoppedAt set
	function calculateNow(strName_a, varArgument_a, objParameters_a, fnAfter_a)
	{
		var varResult = null;
		var objSavedBuilding = m_objBuilding;
		var arrSavedIndices = m_arrEachIndices;
		var varArgument = (varArgument_a instanceof JMatrix && varArgument_a.planNode() !== null) ? varArgument_a.result() : varArgument_a;

		m_objBuilding = null;

		try
		{
			varResult = m_objThis.calculations[strName_a](varArgument, objParameters_a);
		}
		catch (objError)
		{
			if (objError.objJNumberAbort === undefined)
			{
				throw objError;
			}

			varResult = (m_objBuilding === null) ? like(m_objThis) : m_objBuilding;
			varResult.stoppedAt({ arrIndices: m_arrEachIndices, objNode: objError.objJNumberAbort });
		}

		m_objBuilding = objSavedBuilding;
		m_arrEachIndices = arrSavedIndices;

		return after('calculate ' + strName_a, varResult, (fnAfter_a === null) ? undefined : fnAfter_a);
	}

	// ceil(a / b) for b > 0, as a JNumber
	function ceilingDivide(objA_a, objB_a)
	{
		var objQuotient = numberOf(objA_a).divide(objB_a).result();
		var objRemainder = numberOf(objA_a).remainder(objB_a).result();

		if (objRemainder.sign() > 0)
		{
			objQuotient = numberOf(objQuotient).add(1).result();
		}
		else
		{
			doNothing();
		}

		return objQuotient;
	}

	// the cells a shape holds (a map: the cells present)
	function cellsOf(arrShape_a)
	{
		var intResult = 1;
		var intI = 0;
		var strKey = '';

		if (arrShape_a === null)
		{
			intResult = 0;

			for (strKey in m_objCells)
			{
				if (m_objCells.hasOwnProperty(strKey))
				{
					intResult = intResult + 1;
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			for (intI = 0; intI < arrShape_a.length; intI = intI + 1)
			{
				intResult = intResult * arrShape_a[intI];
			}
		}

		return intResult;
	}

	// gathers outcome counts into objCounts_a (value string -> JNumber) from every tuple path that has intWild_a
	// free positions, then the context in order, then the outcome: the free positions come first because a context
	// is the most recent values, so what was dropped is the oldest
	function collect(objTree_a, intWild_a, arrContext_a, objCounts_a)
	{
		var arrWalk = objTree_a.inOrder();
		var objNode = null;
		var intI = 0;

		if (intWild_a > 0)
		{
			arrWalk = arrWalk.concat(markNodes(objTree_a));

			for (intI = 0; intI < arrWalk.length; intI = intI + 1)
			{
				if (arrWalk[intI].objNext !== null)
				{
					collect(arrWalk[intI].objNext, intWild_a - 1, arrContext_a, objCounts_a);
				}
				else
				{
					doNothing();
				}
			}
		}
		else if (arrContext_a.length > 0)
		{
			objNode = objTree_a.node(numberOf(arrContext_a[0]));

			if (objNode !== null && objNode.objNext !== null)
			{
				collect(objNode.objNext, 0, arrContext_a.slice(1), objCounts_a);
			}
			else
			{
				doNothing();
			}
		}
		else
		{
			for (intI = 0; intI < arrWalk.length; intI = intI + 1)
			{
				countInto(objCounts_a, arrWalk[intI].objValue.toString(), arrWalk[intI].objCount);
			}

			if (!objTree_a.marks().objPoison.isZero())
			{
				countInto(objCounts_a, '#', objTree_a.marks().objPoison);
			}
			else
			{
				doNothing();
			}

			if (!objTree_a.marks().objGhost.isZero())
			{
				countInto(objCounts_a, "#'", objTree_a.marks().objGhost);
			}
			else
			{
				doNothing();
			}
		}
	}

	// the sort order of two value strings, numerically
	function compareKeys(strA_a, strB_a)
	{
		return numberOf(strA_a).compare(numberOf(strB_a));
	}

	// adds a count to a key of a count map
	function countInto(objCounts_a, strKey_a, objCount_a)
	{
		objCounts_a[strKey_a] = objCounts_a.hasOwnProperty(strKey_a) ? numberOf(objCounts_a[strKey_a]).add(objCount_a).result() : numberOf(objCount_a);
	}

	// rows [value, count] of a tree
	function distribution(objTree_a)
	{
		var arrWalk = objTree_a.inOrder();
		var arrRows = [];
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			arrRows.push([numberOf(arrWalk[intI].objValue), numberOf(arrWalk[intI].objCount)]);
		}

		return matrix(arrRows);
	}

	function doNothing()
	{
	}

	function elementwise(objA_a, objB_a, strOp_a)
	{
		var objResult = like(objA_a);
		var objSeen = {};
		var arrKeys = objA_a.keys().concat(objB_a.keys());
		var intI = 0;
		var strKey = '';
		var objValue = null;
		var arrShapeA = objA_a.shape();
		var arrShapeB = objB_a.shape();

		if ((arrShapeA === null) !== (arrShapeB === null) || (arrShapeA !== null && arrShapeA.join('x') !== arrShapeB.join('x')))
		{
			throw new Error('JMatrix: ' + strOp_a + ' needs matching shapes');
		}

		for (intI = 0; intI < arrKeys.length; intI = intI + 1)
		{
			strKey = arrKeys[intI].join(',');

			if (!objSeen.hasOwnProperty(strKey))
			{
				objSeen[strKey] = true;
				m_arrEachIndices = arrKeys[intI];
				objValue = numberOf(objA_a.cell(arrKeys[intI])).mode(objA_a.modes())[strOp_a](objB_a.cell(arrKeys[intI]));

				if (strOp_a === 'multiply' && objB_a.scale() !== 1)
				{
					objValue = objValue.divide(objB_a.scale());
				}
				else
				{
					doNothing();
				}

				objResult.set(arrKeys[intI], objValue.result());
			}
			else
			{
				doNothing();
			}
		}

		return objResult;
	}

	// the largest (intSign_a = 1) or smallest (-1) cell over the shape; a poison wins outright, a ghost is skipped
	function extreme(objMatrix_a, intSign_a)
	{
		var objResult = null;
		var arrIndices = objMatrix_a.traverse('all', null);
		var objCell = null;
		var intI = 0;
		var blnPoisoned = false;

		for (intI = 0; intI < arrIndices.length && !blnPoisoned; intI = intI + 1)
		{
			objCell = objMatrix_a.cell(arrIndices[intI]);

			if (objCell.isUndefined())
			{
				if (objCell.toString() === '#')
				{
					objResult = numberOf(objCell);
					blnPoisoned = true;
				}
				else
				{
					doNothing();
				}
			}
			else if (objResult === null || objCell.compare(objResult) * intSign_a > 0)
			{
				objResult = numberOf(objCell);
			}
			else
			{
				doNothing();
			}
		}

		return objResult;
	}

	// the node holding the value, or null; a mark finds its own node
	function find(objValue_a)
	{
		var objNode = nodeAt(m_intRoot);
		var intCompare = 0;

		if (objValue_a.isUndefined())
		{
			objNode = (objValue_a.toString() === '#') ? m_objPoison : m_objGhost;
		}
		else
		{
			while (objNode !== null && (intCompare = objValue_a.compare(objNode.objValue)) !== 0)
			{
				objNode = (intCompare < 0) ? nodeAt(objNode.intLeft) : nodeAt(objNode.intRight);
			}
		}

		return objNode;
	}

	// the harmonic numbers' numerators or denominators in lowest terms
	function harmonic(intCount_a, blnNumerators_a)
	{
		var arrCells = [];
		var objNumerator = numberOf(0);
		var objDenominator = numberOf(1);
		var objG = null;
		var intI = 0;

		for (intI = 1; intI <= intCount_a; intI = intI + 1)
		{
			objNumerator = numberOf(objNumerator).multiply(intI).add(objDenominator).result();
			objDenominator = numberOf(objDenominator).multiply(intI).result();
			objG = numberOf(objNumerator).gcd(objDenominator);
			objNumerator = numberOf(objNumerator).divide(objG).result();
			objDenominator = numberOf(objDenominator).divide(objG).result();
			arrCells.push(blnNumerators_a ? numberOf(objNumerator) : numberOf(objDenominator));
		}

		return matrix(arrCells);
	}

	function indexKey(arrIndices_a)
	{
		return arrIndices_a.join(',');
	}

	function indexParse(strKey_a)
	{
		var arrResult = strKey_a.split(',');
		var intI = 0;

		for (intI = 0; intI < arrResult.length; intI = intI + 1)
		{
			arrResult[intI] = parseInt(arrResult[intI], 10);
		}

		return arrResult;
	}

	// a value, or the head of a tuple with the rest descending into the node's own tree
	function insert(varValue_a)
	{
		var objValue = null;
		var arrRest = null;
		var objNode = null;

		if (Object.prototype.toString.call(varValue_a) === '[object Array]')
		{
			if (varValue_a.length === 0)
			{
				throw new Error('JMatrix: an empty tuple');
			}

			objValue = numberOf(varValue_a[0]);
			arrRest = varValue_a.slice(1);
		}
		else
		{
			objValue = numberOf(varValue_a);
			arrRest = [];
		}

		m_intOrdinal = m_intOrdinal + 1;
		m_objTotal = numberOf(m_objTotal).add(1).result();
		objNode = objValue.isUndefined() ? mark(objValue) : place(objValue);

		if (arrRest.length > 0)
		{
			if (objNode.objNext === null)
			{
				objNode.objNext = matrix().pointers('tree');
			}
			else
			{
				doNothing();
			}

			objNode.objNext.add(arrRest);
		}
		else
		{
			doNothing();
		}
	}

	function inShape(arrIndices_a)
	{
		var blnResult = true;
		var intI = 0;

		if (m_arrShape !== null)
		{
			if (arrIndices_a.length !== m_arrShape.length)
			{
				blnResult = false;
			}
			else
			{
				for (intI = 0; intI < arrIndices_a.length && blnResult; intI = intI + 1)
				{
					if (arrIndices_a[intI] < 0 || arrIndices_a[intI] >= m_arrShape[intI] || arrIndices_a[intI] % 1 !== 0)
					{
						blnResult = false;
					}
					else
					{
						doNothing();
					}
				}
			}
		}
		else
		{
			doNothing();
		}

		return blnResult;
	}

	// the keys of a count map, as values in order, the marks last (# then #')
	function keysOf(objCounts_a)
	{
		var arrKeys = [];
		var arrMarks = [];
		var strKey = '';

		for (strKey in objCounts_a)
		{
			if (objCounts_a.hasOwnProperty(strKey))
			{
				if (strKey === '#' || strKey === "#'")
				{
					arrMarks.push(strKey);
				}
				else
				{
					arrKeys.push(strKey);
				}
			}
			else
			{
				doNothing();
			}
		}

		arrKeys.sort(compareKeys);
		arrMarks.sort();

		return arrKeys.concat(arrMarks);
	}

	// an empty matrix of the same shape, mode, scale and absence policy; registered as the one being built so an
	// abort can hand it back as far as it got
	function like(objMatrix_a)
	{
		var objResult = matrix();

		objResult.shape(objMatrix_a.shape());
		objResult.mode(objMatrix_a.modes());
		objResult.scale(objMatrix_a.scale());
		objResult.absence(objMatrix_a.absence());
		m_objBuilding = objResult;

		return objResult;
	}

	// a poison or ghost: its node beside the order, made on first arrival, its count raised
	function mark(objValue_a)
	{
		var blnPoison = objValue_a.toString() === '#';
		var objNode = blnPoison ? m_objPoison : m_objGhost;

		if (objNode === null)
		{
			objNode = { objValue: objValue_a, objCount: numberOf(0), intOrdinal: 0, objNext: null };

			if (blnPoison)
			{
				m_objPoison = objNode;
			}
			else
			{
				m_objGhost = objNode;
			}
		}
		else
		{
			doNothing();
		}

		objNode.objCount = numberOf(objNode.objCount).add(1).result();
		objNode.intOrdinal = m_intOrdinal;

		return objNode;
	}

	// the mark nodes a tree holds, as an array
	function markNodes(objTree_a)
	{
		var arrResult = [];

		if (objTree_a.node(numberOf('#')) !== null)
		{
			arrResult.push(objTree_a.node(numberOf('#')));
		}
		else
		{
			doNothing();
		}

		if (objTree_a.node(numberOf("#'")) !== null)
		{
			arrResult.push(objTree_a.node(numberOf("#'")));
		}
		else
		{
			doNothing();
		}

		return arrResult;
	}

	// a JMatrix of the source (or an empty map), carrying this matrix's machine
	function matrix(varSource_a)
	{
		return new JMatrix(varSource_a, m_objMachine);
	}

	// after the gap at intGap_a merges its two groups: every position of either group now belongs to the new one
	function mergeGroups(arrGroups_a, intGap_a, intNewId_a, objCount_a)
	{
		var intLeft = arrGroups_a[intGap_a].intId;
		var intRight = arrGroups_a[intGap_a + 1].intId;
		var intI = 0;

		for (intI = 0; intI < arrGroups_a.length; intI = intI + 1)
		{
			if (arrGroups_a[intI].intId === intLeft || arrGroups_a[intI].intId === intRight)
			{
				arrGroups_a[intI] = { intId: intNewId_a, objCount: objCount_a };
			}
			else
			{
				doNothing();
			}
		}
	}

	// the minor of a 2-D matrix with a row and a column removed
	function minor(objMatrix_a, intRow_a, intColumn_a)
	{
		var arrShape = objMatrix_a.shape();
		var objResult = matrix();
		var intI = 0;
		var intJ = 0;

		objResult.shape([arrShape[0] - 1, arrShape[1] - 1]);
		objResult.mode(objMatrix_a.modes());
		objResult.scale(objMatrix_a.scale());

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrShape[1]; intJ = intJ + 1)
			{
				if (intI !== intRow_a && intJ !== intColumn_a)
				{
					objResult.set([(intI < intRow_a) ? intI : intI - 1, (intJ < intColumn_a) ? intJ : intJ - 1], numberOf(objMatrix_a.cell([intI, intJ])));
				}
				else
				{
					doNothing();
				}
			}
		}

		return objResult;
	}

	// throws unless the matrix is 1-D
	function needOneD(objMatrix_a, strWhat_a)
	{
		if (objMatrix_a.shape() === null || objMatrix_a.shape().length !== 1)
		{
			throw new Error('JMatrix: ' + strWhat_a + ' needs a 1-D matrix');
		}
	}

	// tree: the node at an index, or null for -1
	function nodeAt(intIndex_a)
	{
		return (intIndex_a < 0) ? null : m_arrNodes[intIndex_a];
	}

	// a fresh JNumber in this matrix's mode, carrying this matrix's machine
	function number(varValue_a)
	{
		return numberOf(varValue_a).mode(m_objMode);
	}

	// a fresh JNumber of the value, carrying this matrix's machine (the mode as jnumber() gives it)
	function numberOf(varValue_a)
	{
		return new JNumber(varValue_a, m_objMachine);
	}

	// the placement rule. Walks to the gap the value falls in, remembering the left neighbour (the last node
	// passed going right) and the right neighbour (the last node passed going left); one of them owns the empty
	// slot, the other is an ancestor. The nearer neighbour gets the new node on the branch facing the gap, and
	// what that branch held (the subtree the walk came through, all of it on the far side of the new value)
	// moves under the new node.
	function place(objValue_a)
	{
		var objNode = nodeAt(m_intRoot);
		var objLeft = null;
		var objRight = null;
		var objNew = null;
		var intCompare = 0;
		var blnFound = false;

		while (objNode !== null && !blnFound)
		{
			intCompare = objValue_a.compare(objNode.objValue);

			if (intCompare === 0)
			{
				blnFound = true;
			}
			else if (intCompare < 0)
			{
				objRight = objNode;
				objNode = nodeAt(objNode.intLeft);
			}
			else
			{
				objLeft = objNode;
				objNode = nodeAt(objNode.intRight);
			}
		}

		if (blnFound)
		{
			objNode.objCount = numberOf(objNode.objCount).add(1).result();
			objNode.intOrdinal = m_intOrdinal;
			syncNode(objNode);
		}
		else
		{
			objNew = { objValue: objValue_a, objCount: numberOf(1), intOrdinal: m_intOrdinal, intLeft: -1, intRight: -1, objNext: null, intIndex: m_arrNodes.length };
			m_arrNodes.push(objNew);

			if (m_intRoot < 0)
			{
				m_intRoot = objNew.intIndex;
			}
			else if (objRight === null || (objLeft !== null && numberOf(objValue_a).subtract(objLeft.objValue).result().compare(numberOf(objRight.objValue).subtract(objValue_a).result()) <= 0))
			{
				// nearer the left neighbour, or equidistant: its right branch
				objNew.intRight = objLeft.intRight;
				objLeft.intRight = objNew.intIndex;
				syncNode(objLeft);
			}
			else
			{
				// nearer the right neighbour: its left branch
				objNew.intLeft = objRight.intLeft;
				objRight.intLeft = objNew.intIndex;
				syncNode(objRight);
			}

			syncNode(objNew);
			objNode = objNew;
		}

		return objNode;
	}

	// the pending plan as a list, first calculation first
	function planList()
	{
		var arrResult = [];
		var objNode = m_objPlan;

		while (objNode !== null)
		{
			arrResult.unshift(objNode);
			objNode = objNode.objPrevious;
		}

		return arrResult;
	}

	// the shape a calculation gives from a shape, as well as it can be known without running it (null = a map or unknown)
	function planShape(strName_a, arrShape_a, varArgument_a)
	{
		var arrResult = arrShape_a;
		var arrOther = (varArgument_a instanceof JMatrix) ? varArgument_a.shape() : null;

		if (strName_a === 'multiply' && arrShape_a !== null && arrOther !== null && arrShape_a.length === 2 && arrOther.length === 2)
		{
			arrResult = [arrShape_a[0], arrOther[1]];
		}
		else if (strName_a === 'transpose' && arrShape_a !== null && arrShape_a.length === 2)
		{
			arrResult = [arrShape_a[1], arrShape_a[0]];
		}
		else if (strName_a === 'determinant' || strName_a === 'sum' || strName_a === 'product' || strName_a === 'count' || strName_a === 'trace' || strName_a === 'min' || strName_a === 'max' || strName_a === 'mean' || strName_a === 'median' || strName_a === 'rank')
		{
			arrResult = [1];
		}
		else if (strName_a === 'outer' && arrShape_a !== null && arrOther !== null)
		{
			arrResult = [arrShape_a[0], arrOther[0]];
		}
		else if (strName_a === 'kronecker' && arrShape_a !== null && arrOther !== null && arrShape_a.length === 2 && arrOther.length === 2)
		{
			arrResult = [arrShape_a[0] * arrOther[0], arrShape_a[1] * arrOther[1]];
		}
		else
		{
			doNothing();
		}

		return arrResult;
	}

	// the plan, sized: one step per calculation with the shape and the widest cell it may reach and the bytes those
	// take (an estimate from the shapes, marked so); stopped at the first step over the limit when there is one
	function planSteps(intLimitBytes_a)
	{
		var objPlan = { arrSteps: [], intPeakBytes: 0 };
		var arrList = planList();
		var arrShape = m_arrShape;
		var intTrits = widestCell(m_objThis);
		var intBytes = 0;
		var intI = 0;
		var blnStopped = false;

		for (intI = 0; intI < arrList.length && !blnStopped; intI = intI + 1)
		{
			arrShape = planShape(arrList[intI].strName, arrShape, arrList[intI].varArgument);
			intTrits = planTrits(arrList[intI].strName, intTrits, arrList[intI].varArgument, arrShape);
			intBytes = cellsOf(arrShape) * (Math.ceil(intTrits / 4) + 16);

			if (intLimitBytes_a >= 0 && intBytes > intLimitBytes_a)
			{
				blnStopped = true;
				objPlan.intStoppedAt = intI + 1;
			}
			else
			{
				objPlan.arrSteps.push({ intStep: intI + 1, strOp: arrList[intI].strName, arrShape: arrShape, intTritsOut: intTrits, intBytes: intBytes, blnEstimate: true, blnCallback: arrList[intI].fnAfter !== null });

				if (intBytes > objPlan.intPeakBytes)
				{
					objPlan.intPeakBytes = intBytes;
				}
				else
				{
					doNothing();
				}
			}
		}

		return objPlan;
	}

	// the trits a cell of a calculation's result may reach, from the widest cell in (and the argument's)
	function planTrits(strName_a, intTrits_a, varArgument_a, arrShape_a)
	{
		var intOther = (varArgument_a instanceof JMatrix) ? widestCell(varArgument_a) : ((varArgument_a === null || varArgument_a === undefined) ? 0 : numberOf(varArgument_a).tritLength());
		var intCells = cellsOf(arrShape_a);
		var intResult = Math.max(intTrits_a, intOther) + 1;

		if (strName_a === 'multiply' || strName_a === 'hadamard' || strName_a === 'scalar' || strName_a === 'outer' || strName_a === 'kronecker' || strName_a === 'convolve')
		{
			intResult = intTrits_a + intOther + Math.ceil(Math.log(intCells + 1) / Math.log(3));
		}
		else if (strName_a === 'determinant' || strName_a === 'adjugate' || strName_a === 'inverse' || strName_a === 'rank')
		{
			intResult = intTrits_a * ((arrShape_a === null) ? 1 : arrShape_a[0]) + Math.ceil(Math.log(intCells + 1) / Math.log(3));
		}
		else if (strName_a === 'product' || strName_a === 'power')
		{
			intResult = intTrits_a * intCells;
		}
		else
		{
			doNothing();
		}

		return intResult;
	}

	// base^n as a JNumber
	function powerOf(intBase_a, intN_a)
	{
		var objResult = numberOf(1);
		var intI = 0;

		for (intI = 0; intI < intN_a; intI = intI + 1)
		{
			objResult = numberOf(objResult).multiply(intBase_a).result();
		}

		return objResult;
	}

	// an immediate needs the matrix settled: no calculation pending
	function requireSettled(strWhat_a)
	{
		if (m_objPlan !== null)
		{
			throw new Error('JMatrix: ' + strWhat_a + ' needs the matrix settled; call result() first');
		}
	}

	// tree: an operation that needs the pointer constraint
	function requireTree(strWhat_a)
	{
		if (m_strPointers !== 'tree')
		{
			throw new Error('JMatrix: ' + strWhat_a + " needs pointers('tree')");
		}
	}

	// round(a / b) for b > 0, halves away from zero
	function roundDivide(objA_a, objB_a)
	{
		var objResult = numberOf(objA_a).abs().multiply(2).add(objB_a).divide(numberOf(objB_a).multiply(2)).result();

		if (objA_a.sign() < 0)
		{
			objResult = objResult.negate();
		}
		else
		{
			doNothing();
		}

		return objResult;
	}

	// runs a plan node on a matrix (this one, or the result so far) and returns what the calculation gives: a matrix
	// or a value
	function runOn(objMatrix_a, objNode_a)
	{
		return (objMatrix_a === m_objThis) ? calculateNow(objNode_a.strName, objNode_a.varArgument, objNode_a.objParameters, objNode_a.fnAfter) : objMatrix_a.calculate(objNode_a.strName, objNode_a.varArgument, objNode_a.objParameters, (objNode_a.fnAfter === null) ? undefined : objNode_a.fnAfter).result();
	}

	// a 1-D matrix of the cells, carrying the mode, scale and absence of the source
	function setFrom(arrCells_a, objMatrix_a)
	{
		var objResult = matrix(arrCells_a);

		objResult.mode(objMatrix_a.modes());
		objResult.scale(objMatrix_a.scale());
		objResult.absence(objMatrix_a.absence());

		return objResult;
	}

	// the cells ascending by compare
	function sorted(arrCells_a)
	{
		return arrCells_a.slice().sort(function(objA_a, objB_a)
		{
			return objA_a.compare(objB_a);
		});
	}

	// tree: a node's row of cells - value, count, left, right - kept in step with the node
	function syncNode(objNode_a)
	{
		m_objCells[indexKey([objNode_a.intIndex, 0])] = numberOf(objNode_a.objValue);
		m_objCells[indexKey([objNode_a.intIndex, 1])] = numberOf(objNode_a.objCount);
		m_objCells[indexKey([objNode_a.intIndex, 2])] = numberOf(objNode_a.intLeft);
		m_objCells[indexKey([objNode_a.intIndex, 3])] = numberOf(objNode_a.intRight);
		m_arrShape = [m_arrNodes.length, 4];
	}

	// tree: check lines for the order of the nodes (each value below the next in order) and their counts (each at
	// least 1, summing with the marks to the total)
	function treeProof(arrRows_a)
	{
		var arrWalk = m_objThis.inOrder();
		var intI = 0;

		for (intI = 0; intI + 1 < arrWalk.length; intI = intI + 1)
		{
			arrRows_a.push(['load', 'immediate', arrWalk[intI + 1].objValue.toString(), 'node ' + (intI + 1) + ' value']);
			arrRows_a.push(['subtract', 'immediate', arrWalk[intI].objValue.toString(), 'less node ' + intI + ' value']);
			arrRows_a.push(['checkPositive', 'immediate', 0, 'order: node ' + intI + ' is below node ' + (intI + 1)]);
		}

		arrRows_a.push(['load', 'immediate', 0, 'the counts summed']);

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			arrRows_a.push(['add', 'immediate', arrWalk[intI].objCount.toString(), 'node ' + intI + ' count']);
		}

		if (m_objPoison !== null)
		{
			arrRows_a.push(['add', 'immediate', m_objPoison.objCount.toString(), 'the # count']);
		}
		else
		{
			doNothing();
		}

		if (m_objGhost !== null)
		{
			arrRows_a.push(['add', 'immediate', m_objGhost.objCount.toString(), "the #' count"]);
		}
		else
		{
			doNothing();
		}

		arrRows_a.push(['subtract', 'immediate', m_objThis.total().toString(), 'less the total']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'counts: the node counts and the marks sum to the total']);
	}

	// values with counts, in order, then the marks, as "value:count" joined by spaces
	function treeToString()
	{
		var arrWalk = m_objThis.inOrder();
		var arrParts = [];
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			arrParts.push(arrWalk[intI].objValue.toString() + ':' + arrWalk[intI].objCount.toString());
		}

		if (m_objPoison !== null)
		{
			arrParts.push('#:' + m_objPoison.objCount.toString());
		}
		else
		{
			doNothing();
		}

		if (m_objGhost !== null)
		{
			arrParts.push("#':" + m_objGhost.objCount.toString());
		}
		else
		{
			doNothing();
		}

		return arrParts.join(' ');
	}

	function walkNode(objNode_a, arrOut_a)
	{
		if (objNode_a !== null)
		{
			walkNode(nodeAt(objNode_a.intLeft), arrOut_a);
			arrOut_a.push(objNode_a);
			walkNode(nodeAt(objNode_a.intRight), arrOut_a);
		}
		else
		{
			doNothing();
		}
	}

	// the widest cell of a matrix, in trits; this matrix is read directly (its plan may be pending), another through
	// its cells when settled, else taken as 1
	function widestCell(objMatrix_a)
	{
		var intResult = 1;
		var strKey = '';

		function widen(objCell_a)
		{
			if (!objCell_a.isUndefined() && objCell_a.planNode() === null && objCell_a.tritLength() > intResult)
			{
				intResult = objCell_a.tritLength();
			}
			else
			{
				doNothing();
			}
		}

		if (objMatrix_a === m_objThis)
		{
			for (strKey in m_objCells)
			{
				if (m_objCells.hasOwnProperty(strKey))
				{
					widen(m_objCells[strKey]);
				}
				else
				{
					doNothing();
				}
			}
		}
		else if (objMatrix_a.planNode() === null)
		{
			objMatrix_a.each(function(objCell_a, arrIndices_a)
			{
				widen(objCell_a);
			});
		}
		else
		{
			doNothing();
		}

		return intResult;
	}
	// public

	// the absence policy: 'poison', 'ghost' or 'zero'. With no argument, reads it.
	this.absence = function(strPolicy_a)
	{
		var varResult = m_strAbsence;

		if (strPolicy_a !== undefined)
		{
			if (strPolicy_a !== 'poison' && strPolicy_a !== 'ghost' && strPolicy_a !== 'zero')
			{
				throw new Error('JMatrix: absence must be poison, ghost or zero');
			}

			m_strAbsence = strPolicy_a;
			m_objThis.mode({ divideByZero: strPolicy_a !== 'zero' || m_objMode.divideByZero });
			varResult = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	// adds a value (anything numberOf() takes) or a tuple of them
	this.add = function(varValue_a)
	{
		requireTree('add');

		insert(varValue_a);

		return m_objThis;
	};

	// the values on the branch from the root down to a real value's parent, root first; [] for the root or a
	// value not held
	this.ancestors = function(objValue_a)
	{
		requireTree('ancestors');

		var arrResult = [];
		var objNode = nodeAt(m_intRoot);
		var intCompare = 0;
		var blnFound = false;

		while (objNode !== null && !blnFound)
		{
			intCompare = numberOf(objValue_a).compare(objNode.objValue);

			if (intCompare === 0)
			{
				blnFound = true;
			}
			else
			{
				arrResult.push(numberOf(objNode.objValue));
				objNode = (intCompare < 0) ? nodeAt(objNode.intLeft) : nodeAt(objNode.intRight);
			}
		}

		if (!blnFound)
		{
			arrResult = [];
		}
		else
		{
			doNothing();
		}

		return arrResult;
	};

	// the axioms of the calculations, for proof(name, ...): each writes check lines into the rows; extend by assignment
	this.axioms = {};

	this.axioms.add = function(varArgument_a, objParameters_a, arrRows_a)
	{
		axiomSameShape(varArgument_a, arrRows_a);
	};

	this.axioms.gate = function(varArgument_a, objParameters_a, arrRows_a)
	{
		axiomSameShape(varArgument_a, arrRows_a);
	};

	this.axioms.hadamard = function(varArgument_a, objParameters_a, arrRows_a)
	{
		axiomSameShape(varArgument_a, arrRows_a);
	};

	// multiply: this is n x m, the argument m x p
	this.axioms.multiply = function(varArgument_a, objParameters_a, arrRows_a)
	{
		var arrA = m_arrShape;
		var arrB = (varArgument_a instanceof JMatrix) ? varArgument_a.shape() : null;

		arrRows_a.push(['load', 'immediate', (arrA !== null && arrA.length === 2) ? arrA[1] : -1, 'this is n x m: m']);
		arrRows_a.push(['subtract', 'immediate', (arrB !== null && arrB.length === 2) ? arrB[0] : -2, 'the argument is m x p: m']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'shapes conform: this is n x m and the argument is m x p']);
	};

	// normalise: the total the shares are taken against is not zero
	this.axioms.normalise = function(varArgument_a, objParameters_a, arrRows_a)
	{
		var objTotal = (objParameters_a !== null && objParameters_a !== undefined && objParameters_a.total !== undefined) ? numberOf(objParameters_a.total) : m_objThis.calculations.sum(null, null);

		arrRows_a.push(['load', 'immediate', objTotal.toString(), 'the total the shares are taken against']);
		arrRows_a.push(['checkNonzero', 'immediate', 0, 'total nonzero: the sum of the cells (or the total given) is not 0']);
	};

	// residues: the modulus is not zero
	this.axioms.residues = function(varArgument_a, objParameters_a, arrRows_a)
	{
		arrRows_a.push(['load', 'immediate', (objParameters_a !== null && objParameters_a !== undefined && objParameters_a.m !== undefined) ? numberOf(objParameters_a.m).toString() : 0, 'the modulus']);
		arrRows_a.push(['checkNonzero', 'immediate', 0, 'modulus nonzero: m is not 0']);
	};

	// step: the state has n cells, the transition matrix is n x n at the same scale, and every row of it sums to
	// the scale (row-stochastic), checked row by row
	this.axioms.step = function(varArgument_a, objParameters_a, arrRows_a)
	{
		var arrShapeT = (varArgument_a instanceof JMatrix) ? varArgument_a.shape() : null;
		var intN = (m_arrShape === null) ? -1 : ((m_arrShape.length === 1) ? m_arrShape[0] : ((m_arrShape.length === 2 && m_arrShape[0] === 1) ? m_arrShape[1] : -1));
		var intI = 0;

		arrRows_a.push(['load', 'immediate', intN, 'the state has n cells: n']);
		arrRows_a.push(['checkPositive', 'immediate', 0, 'the state is a vector']);
		arrRows_a.push(['subtract', 'immediate', (arrShapeT !== null && arrShapeT.length === 2) ? arrShapeT[0] : -1, 'the transition matrix has n rows']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'shapes conform: rows']);
		arrRows_a.push(['load', 'immediate', intN, '']);
		arrRows_a.push(['subtract', 'immediate', (arrShapeT !== null && arrShapeT.length === 2) ? arrShapeT[1] : -1, 'the transition matrix has n columns']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'shapes conform: columns']);
		arrRows_a.push(['load', 'immediate', m_intScale, 'this scale']);
		arrRows_a.push(['subtract', 'immediate', (varArgument_a instanceof JMatrix) ? varArgument_a.scale() : 0, 'the transition matrix scale']);
		arrRows_a.push(['checkZero', 'immediate', 0, 'same scale']);

		for (intI = 0; intI < intN && arrShapeT !== null && arrShapeT.length === 2 && arrShapeT[0] === intN; intI = intI + 1)
		{
			axiomRowSums(varArgument_a, intI, arrRows_a);
		}
	};

	this.axioms.subtract = function(varArgument_a, objParameters_a, arrRows_a)
	{
		axiomSameShape(varArgument_a, arrRows_a);
	};

	// adds a calculation to the plan: nothing runs until result(). The argument is a matrix, a value or null as the
	// calculation takes; parameters an object or null; the callback, if given, sees the result of this step
	this.calculate = function(strName_a, varArgument_a, objParameters_a, fnAfter_a)
	{
		if (!m_objThis.calculations.hasOwnProperty(strName_a))
		{
			throw new Error('JMatrix: no calculation named ' + strName_a);
		}

		if (fnAfter_a !== undefined && typeof fnAfter_a !== 'function')
		{
			throw new Error('JMatrix: calculate ' + strName_a + ' callback must be a function');
		}

		m_objPlan = { strName: strName_a, varArgument: varArgument_a, objParameters: objParameters_a, fnAfter: (fnAfter_a === undefined) ? null : fnAfter_a, objPrevious: m_objPlan };

		return m_objThis;
	};

	// the calculations by name, each (varArgument_a, objParameters_a) on this matrix returning a matrix or a value;
	// extend by assignment. calculate(name, ...) plans one; calculations.name(...) runs it now
	this.calculations = {};

	// a + b, cell by cell; shapes must match; a map meets a map on the union of keys
	this.calculations.add = function(varArgument_a, objParameters_a)
	{
		return elementwise(m_objThis, varArgument_a, 'add');
	};

	// the adjugate of a square matrix: the transposed cofactors, exact, at the matrix's own scale and cells
	this.calculations.adjugate = function(varArgument_a, objParameters_a)
	{
		var objBareiss = bareiss(m_objThis);
		var objResult = like(m_objThis);
		var intN = objBareiss.intN;
		var intI = 0;
		var intJ = 0;

		for (intI = 0; intI < intN; intI = intI + 1)
		{
			for (intJ = 0; intJ < intN; intJ = intJ + 1)
			{
				objResult.set([intJ, intI], numberOf(((intI + intJ) % 2 === 0) ? 1 : -1).multiply(bareiss(minor(m_objThis, intI, intJ)).objDeterminant).result());
			}
		}

		return objResult;
	};

	// fn(objCell) applied to every cell, in JNumber arithmetic: the map. { fn }, fn given a copy of the cell
	this.calculations.apply = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult.set(arrIndices_a, numberOf(objParameters_a.fn(numberOf(objCell_a).mode(m_objThis.modes()))));
		});

		return objResult;
	};

	// the extent of a set as a 2-cell matrix [least, greatest]; holes read by the absence policy
	this.calculations.bounds = function(varArgument_a, objParameters_a)
	{
		return matrix([m_objThis.calculations.min(null, null), m_objThis.calculations.max(null, null)]);
	};

	// whether the argument value is a cell, as a JNumber 1 or 0
	this.calculations.contains = function(varArgument_a, objParameters_a)
	{
		var objValue = numberOf(varArgument_a);
		var blnFound = false;

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			blnFound = blnFound || objCell_a.equal(objValue);
		});

		return numberOf(blnFound ? 1 : 0);
	};

	// the convolution of two 1-D matrices: the product of the polynomials they are the coefficients of
	this.calculations.convolve = function(varArgument_a, objParameters_a)
	{
		var arrA = m_objThis.toArray(0);
		var arrB = varArgument_a.toArray(0);
		var arrCells = [];
		var intI = 0;
		var intJ = 0;

		if (m_objThis.shape() === null || m_objThis.shape().length !== 1 || varArgument_a.shape() === null || varArgument_a.shape().length !== 1)
		{
			throw new Error('JMatrix: convolve needs two 1-D matrices');
		}

		for (intI = 0; intI < arrA.length + arrB.length - 1; intI = intI + 1)
		{
			arrCells.push(numberOf(0));
		}

		for (intI = 0; intI < arrA.length; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrB.length; intJ = intJ + 1)
			{
				arrCells[intI + intJ] = numberOf(arrCells[intI + intJ]).add(numberOf(arrA[intI]).mode(m_objThis.modes()).multiply(arrB[intJ])).result();
			}
		}

		return setFrom(arrCells, m_objThis);
	};

	// how many cells, as a JNumber
	this.calculations.count = function(varArgument_a, objParameters_a)
	{
		return numberOf(m_objThis.count());
	};

	// the running sum of a 1-D matrix
	this.calculations.cumulative = function(varArgument_a, objParameters_a)
	{
		var arrCells = [];
		var objSum = numberOf(0).mode(m_objThis.modes());

		needOneD(m_objThis, 'cumulative');
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objSum = numberOf(objSum).add(objCell_a).result();
			arrCells.push(numberOf(objSum));
		});

		return setFrom(arrCells, m_objThis);
	};

	// the determinant of a square matrix, exact, by Bareiss fraction-free elimination; the scale is divided out
	// of the result as the matrix's scale to the power n - 1 (cells are value / S, so det is value-det / S^n;
	// returned at scale S means value-det / S^(n-1))
	this.calculations.determinant = function(varArgument_a, objParameters_a)
	{
		var objBareiss = bareiss(m_objThis);
		var objResult = objBareiss.objDeterminant;
		var intI = 0;

		for (intI = 1; intI < objBareiss.intN; intI = intI + 1)
		{
			objResult = numberOf(objResult).divide(m_objThis.scale()).result();
		}

		return objResult;
	};

	// the values in this matrix that are not in the argument, each once, ascending
	this.calculations.difference = function(varArgument_a, objParameters_a)
	{
		var objOther = {};
		var objSeen = {};
		var arrCells = [];

		varArgument_a.each(function(objCell_a, arrIndices_a)
		{
			objOther[objCell_a.toString()] = true;
		});
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			var strKey = objCell_a.toString();

			if (!objOther.hasOwnProperty(strKey) && !objSeen.hasOwnProperty(strKey))
			{
				objSeen[strKey] = true;
				arrCells.push(numberOf(objCell_a));
			}
			else
			{
				doNothing();
			}
		});

		return setFrom(sorted(arrCells), m_objThis);
	};

	// the first differences of a 1-D matrix: n - 1 cells
	this.calculations.differences = function(varArgument_a, objParameters_a)
	{
		var arrCells = [];
		var objLast = null;

		needOneD(m_objThis, 'differences');
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			if (objLast !== null)
			{
				arrCells.push(numberOf(objCell_a).mode(m_objThis.modes()).subtract(objLast).result());
			}
			else
			{
				doNothing();
			}

			objLast = objCell_a;
		});

		return setFrom(arrCells, m_objThis);
	};

	// the distinct values, each once, in traversal order
	this.calculations.distinct = function(varArgument_a, objParameters_a)
	{
		var objSeen = {};
		var arrCells = [];

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			var strKey = objCell_a.toString();

			if (!objSeen.hasOwnProperty(strKey))
			{
				objSeen[strKey] = true;
				arrCells.push(numberOf(objCell_a));
			}
			else
			{
				doNothing();
			}
		});

		return setFrom(arrCells, m_objThis);
	};

	// the cells that pass, as a 1-D matrix in traversal order: { fn } a predicate fn(objCell) -> boolean, or
	// { min, max } either bound optional, inclusive
	this.calculations.filter = function(varArgument_a, objParameters_a)
	{
		var arrCells = [];
		var objMin = (objParameters_a.min !== undefined) ? numberOf(objParameters_a.min) : null;
		var objMax = (objParameters_a.max !== undefined) ? numberOf(objParameters_a.max) : null;
		var blnKeep = false;

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			if (objParameters_a.fn !== undefined)
			{
				blnKeep = objParameters_a.fn(numberOf(objCell_a));
			}
			else
			{
				blnKeep = (objMin === null || objCell_a.compare(objMin) >= 0) && (objMax === null || objCell_a.compare(objMax) <= 0);
			}

			if (blnKeep)
			{
				arrCells.push(numberOf(objCell_a));
			}
			else
			{
				doNothing();
			}
		});

		return setFrom(arrCells, m_objThis);
	};

	// a matrix whose cells are the argument's cells times each of this matrix's gates (c/c)': 1 where this matrix has a
	// non-zero cell, #' where it is zero or missing. The mask of the division paper, section 8.7.
	this.calculations.gate = function(varArgument_a, objParameters_a)
	{
		var objResult = like(varArgument_a);

		objResult.mode({ divideByZero: true });
		varArgument_a.each(function(objCell_a, arrIndices_a)
		{
			var objGate = null;

			if (m_objThis.has(arrIndices_a))
			{
				objGate = numberOf(m_objThis.cell(arrIndices_a)).upTack().mode({ divideByZero: true });
				objGate = numberOf(objGate).mode({ divideByZero: true }).divide(objGate).result();
			}
			else
			{
				objGate = numberOf("#'").mode({ divideByZero: true });
			}

			objResult.set(arrIndices_a, numberOf(objGate).mode({ divideByZero: true }).multiply(numberOf(objCell_a).mode({ divideByZero: true })).result());
		});

		return objResult;
	};

	// the gcd of every cell, as a JNumber
	this.calculations.gcd = function(varArgument_a, objParameters_a)
	{
		var objResult = numberOf(0);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult = numberOf(objResult).gcd(objCell_a);
		});

		return objResult;
	};

	// a * b, cell by cell (the Hadamard product); scales divide out
	this.calculations.hadamard = function(varArgument_a, objParameters_a)
	{
		return elementwise(m_objThis, varArgument_a, 'multiply');
	};

	// counts per residue class mod m: rows [residue, count] for 0..m-1. { m }
	this.calculations.histogram = function(varArgument_a, objParameters_a)
	{
		var objResidues = m_objThis.calculations.residues(null, objParameters_a);
		var arrCounts = [];
		var arrRows = [];
		var intM = numberOf(objParameters_a.m).toNumber();
		var intI = 0;

		for (intI = 0; intI < intM; intI = intI + 1)
		{
			arrCounts.push(0);
		}

		objResidues.each(function(objCell_a, arrIndices_a)
		{
			if (!objCell_a.isUndefined())
			{
				arrCounts[objCell_a.toNumber()] = arrCounts[objCell_a.toNumber()] + 1;
			}
			else
			{
				doNothing();
			}
		});

		for (intI = 0; intI < intM; intI = intI + 1)
		{
			arrRows.push([numberOf(intI), numberOf(arrCounts[intI])]);
		}

		return matrix(arrRows);
	};

	// the position of the first cell equal to the argument in a 1-D matrix, as a JNumber, or -1
	this.calculations.indexOf = function(varArgument_a, objParameters_a)
	{
		var objValue = numberOf(varArgument_a);
		var intResult = -1;

		needOneD(m_objThis, 'indexOf');
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			if (intResult < 0 && objCell_a.equal(objValue))
			{
				intResult = arrIndices_a[0];
			}
			else
			{
				doNothing();
			}
		});

		return numberOf(intResult);
	};

	// the values in both, each once, ascending: a 1-D matrix
	this.calculations.intersection = function(varArgument_a, objParameters_a)
	{
		var objSeen = {};
		var arrCells = [];

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objSeen[objCell_a.toString()] = true;
		});

		varArgument_a.each(function(objCell_a, arrIndices_a)
		{
			var strKey = objCell_a.toString();

			if (objSeen.hasOwnProperty(strKey) && objSeen[strKey] === true)
			{
				objSeen[strKey] = false;
				arrCells.push(numberOf(objCell_a));
			}
			else
			{
				doNothing();
			}
		});

		return setFrom(sorted(arrCells), m_objThis);
	};

	// the inverse of a square matrix, exact, as far as integers allow: the adjugate (at the matrix's own scale and
	// cells), with objDeterminant on the result - inverse = adjugate / determinant, cell by cell, the division
	// left to the reader because a cell cannot hold a ratio yet. Throws on a singular matrix.
	this.calculations.inverse = function(varArgument_a, objParameters_a)
	{
		var objDeterminant = bareiss(m_objThis).objDeterminant;
		var objResult = null;

		if (objDeterminant.isZero())
		{
			throw new Error('JMatrix: inverse of a singular matrix');
		}

		objResult = m_objThis.calculations.adjugate(null, null);
		objResult.objDeterminant = objDeterminant;

		return objResult;
	};

	// whether every value of this matrix is a value of the argument, as a JNumber 1 or 0
	this.calculations.isSubset = function(varArgument_a, objParameters_a)
	{
		var objOther = {};
		var blnResult = true;

		varArgument_a.each(function(objCell_a, arrIndices_a)
		{
			objOther[objCell_a.toString()] = true;
		});
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			blnResult = blnResult && objOther.hasOwnProperty(objCell_a.toString());
		});

		return numberOf(blnResult ? 1 : 0);
	};

	// the Kronecker product of two 2-D matrices: (m p) x (n q), block (i, j) being a_ij times the argument
	this.calculations.kronecker = function(varArgument_a, objParameters_a)
	{
		var arrA = m_objThis.shape();
		var arrB = varArgument_a.shape();
		var objResult = matrix();
		var intI = 0;
		var intJ = 0;
		var intK = 0;
		var intL = 0;

		if (arrA === null || arrB === null || arrA.length !== 2 || arrB.length !== 2)
		{
			throw new Error('JMatrix: kronecker needs two 2-D matrices');
		}

		objResult.shape([arrA[0] * arrB[0], arrA[1] * arrB[1]]);
		objResult.mode(m_objThis.modes());
		objResult.scale(m_objThis.scale());

		for (intI = 0; intI < arrA[0]; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrA[1]; intJ = intJ + 1)
			{
				for (intK = 0; intK < arrB[0]; intK = intK + 1)
				{
					for (intL = 0; intL < arrB[1]; intL = intL + 1)
					{
						objResult.set([intI * arrB[0] + intK, intJ * arrB[1] + intL], numberOf(m_objThis.cell([intI, intJ])).mode(m_objThis.modes()).multiply(varArgument_a.cell([intK, intL])).divide(varArgument_a.scale()).result());
					}
				}
			}
		}

		return objResult;
	};

	// the lcm of every cell, as a JNumber
	this.calculations.lcm = function(varArgument_a, objParameters_a)
	{
		var objResult = numberOf(1);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult = numberOf(objResult).lcm(objCell_a);
		});

		return objResult;
	};

	// the largest cell as a JNumber, over the shape (a hole reads by the absence policy: a poison is the answer,
	// a ghost is skipped, a zero competes)
	this.calculations.max = function(varArgument_a, objParameters_a)
	{
		return extreme(m_objThis, 1);
	};

	// the mean of the cells, floored, as a JNumber (at the matrix's scale)
	this.calculations.mean = function(varArgument_a, objParameters_a)
	{
		if (m_objThis.count() === 0)
		{
			throw new Error('JMatrix: mean of nothing');
		}

		return numberOf(m_objThis.calculations.sum(null, null)).mode(m_objThis.modes()).divide(m_objThis.count()).result();
	};

	// the median of the cells: the middle value, or the floor of the mean of the two middle values
	this.calculations.median = function(varArgument_a, objParameters_a)
	{
		var objSorted = m_objThis.calculations.sort(null, null);
		var intN = objSorted.count();
		var objResult = null;

		if (intN === 0)
		{
			throw new Error('JMatrix: median of nothing');
		}

		if (intN % 2 === 1)
		{
			objResult = numberOf(objSorted.cell([(intN - 1) / 2]));
		}
		else
		{
			objResult = numberOf(objSorted.cell([intN / 2 - 1])).mode(m_objThis.modes()).add(objSorted.cell([intN / 2])).divide(2).result();
		}

		return objResult;
	};

	// the smallest cell as a JNumber, over the shape, as max
	this.calculations.min = function(varArgument_a, objParameters_a)
	{
		return extreme(m_objThis, -1);
	};

	// the matrix product of two 2-D matrices: (n x k) times (k x m); the inner dimensions must agree. A scaled
	// operand's scale is divided back out of each sum.
	this.calculations.multiply = function(varArgument_a, objParameters_a)
	{
		var arrShapeA = m_objThis.shape();
		var arrShapeB = varArgument_a.shape();
		var objResult = matrix();
		var intI = 0;
		var intJ = 0;
		var intK = 0;
		var objSum = null;
		var intDivisor = 1;

		if (arrShapeA === null || arrShapeB === null || arrShapeA.length !== 2 || arrShapeB.length !== 2)
		{
			throw new Error('JMatrix: multiply needs two 2-D matrices');
		}

		if (arrShapeA[1] !== arrShapeB[0])
		{
			throw new Error('JMatrix: multiply needs ' + arrShapeA.join('x') + ' against ' + arrShapeA[1] + 'x?, got ' + arrShapeB.join('x'));
		}

		objResult.shape([arrShapeA[0], arrShapeB[1]]);
		objResult.mode(m_objThis.modes());
		objResult.absence(m_objThis.absence());

		// the result keeps the larger scale; the other scale, if any, is divided out
		if (m_objThis.scale() >= varArgument_a.scale())
		{
			objResult.scale(m_objThis.scale());
			intDivisor = varArgument_a.scale();
		}
		else
		{
			objResult.scale(varArgument_a.scale());
			intDivisor = m_objThis.scale();
		}

		for (intI = 0; intI < arrShapeA[0]; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrShapeB[1]; intJ = intJ + 1)
			{
				objSum = numberOf(0).mode(m_objThis.modes());

				for (intK = 0; intK < arrShapeA[1]; intK = intK + 1)
				{
					objSum = objSum.add(numberOf(m_objThis.cell([intI, intK])).mode(m_objThis.modes()).multiply(varArgument_a.cell([intK, intJ])));
				}

				if (intDivisor !== 1)
				{
					objSum = objSum.divide(intDivisor);
				}
				else
				{
					doNothing();
				}

				m_arrEachIndices = [intI, intJ];
				objResult.set([intI, intJ], objSum.result());
			}
		}

		return objResult;
	};

	// each cell divided by the total so the cells sum to the scale: shares. { total } overrides the divisor.
	this.calculations.normalise = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);
		var objTotal = (objParameters_a !== null && objParameters_a !== undefined && objParameters_a.total !== undefined) ? numberOf(objParameters_a.total) : m_objThis.calculations.sum(null, null);
		var intScale = m_objThis.scale();

		if (objTotal.isZero())
		{
			throw new Error('JMatrix: normalise over a zero total');
		}

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult.set(arrIndices_a, numberOf(objCell_a).mode(m_objThis.modes()).multiply(intScale).divide(objTotal).result());
		});

		return objResult;
	};

	// the outer product of two 1-D matrices: m x n, cell (i, j) = a_i b_j
	this.calculations.outer = function(varArgument_a, objParameters_a)
	{
		var arrA = m_objThis.toArray(0);
		var arrB = varArgument_a.toArray(0);
		var objResult = matrix();
		var intI = 0;
		var intJ = 0;

		needOneD(m_objThis, 'outer');
		needOneD(varArgument_a, 'outer');
		objResult.shape([arrA.length, arrB.length]);
		objResult.mode(m_objThis.modes());
		objResult.scale(m_objThis.scale());

		for (intI = 0; intI < arrA.length; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrB.length; intJ = intJ + 1)
			{
				objResult.set([intI, intJ], numberOf(arrA[intI]).mode(m_objThis.modes()).multiply(arrB[intJ]).divide(varArgument_a.scale()).result());
			}
		}

		return objResult;
	};

	// how many values the two matrices have in common, as a JNumber (each value counted once per side it appears on
	// the fewer times): P against negP + k is the number of ways to write k as a sum of two primes
	this.calculations.overlap = function(varArgument_a, objParameters_a)
	{
		var objCounts = {};
		var intResult = 0;
		var strKey = '';

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			strKey = objCell_a.toString();
			objCounts[strKey] = (objCounts.hasOwnProperty(strKey) ? objCounts[strKey] : 0) + 1;
		});

		varArgument_a.each(function(objCell_a, arrIndices_a)
		{
			strKey = objCell_a.toString();

			if (objCounts.hasOwnProperty(strKey) && objCounts[strKey] > 0)
			{
				objCounts[strKey] = objCounts[strKey] - 1;
				intResult = intResult + 1;
			}
			else
			{
				doNothing();
			}
		});

		return numberOf(intResult);
	};

	// the Plausibility Engine's roll-up. This matrix is the stance table, clues x hypotheses, each cell 1 (the
	// hypothesis supports the clue), -1 (contradicts) or 0 (neutral). The argument is the clue mass vector, a 1-D
	// matrix of clues, scaled (mass = weight x status weight). Returns hypotheses x 3: belief S/T, plausibility
	// 1 - C/T, point (S + N/2)/T, at the mass scale.
	this.calculations.plausibility = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var objResult = matrix();
		var objTotal = varArgument_a.calculations.sum(null, null);
		var intScale = varArgument_a.scale();
		var intH = 0;
		var intC = 0;
		var objSupport = null;
		var objContradict = null;
		var objNeutral = null;
		var intStance = 0;

		if (arrShape === null || arrShape.length !== 2 || varArgument_a.shape()[0] !== arrShape[0])
		{
			throw new Error('JMatrix: plausibility needs a clues x hypotheses stance table and a mass vector of the clues');
		}

		if (objTotal.sign() <= 0)
		{
			objTotal = numberOf(intScale);
		}
		else
		{
			doNothing();
		}

		objResult.shape([arrShape[1], 3]);
		objResult.scale(intScale);

		for (intH = 0; intH < arrShape[1]; intH = intH + 1)
		{
			objSupport = numberOf(0);
			objContradict = numberOf(0);

			for (intC = 0; intC < arrShape[0]; intC = intC + 1)
			{
				intStance = m_objThis.cell([intC, intH]).toNumber();

				if (intStance > 0)
				{
					objSupport = objSupport.add(varArgument_a.cell([intC])).result();
				}
				else if (intStance < 0)
				{
					objContradict = objContradict.add(varArgument_a.cell([intC])).result();
				}
				else
				{
					doNothing();
				}
			}

			objNeutral = numberOf(objTotal).subtract(objSupport).subtract(objContradict).result();

			if (objNeutral.sign() < 0)
			{
				objNeutral = numberOf(0);
			}
			else
			{
				doNothing();
			}

			m_arrEachIndices = [intH, 0];
			objResult.set([intH, 0], numberOf(objSupport).multiply(intScale).divide(objTotal).result());
			objResult.set([intH, 1], numberOf(intScale).subtract(numberOf(objContradict).multiply(intScale).divide(objTotal)).result());
			objResult.set([intH, 2], numberOf(objSupport).multiply(2).add(objNeutral).multiply(intScale).divide(numberOf(objTotal).multiply(2)).result());
		}

		return objResult;
	};

	// a square matrix to a whole power n >= 0 by repeated multiply (n = 0 is the identity at the scale). { n }
	this.calculations.power = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var objResult = null;
		var intI = 0;

		if (arrShape === null || arrShape.length !== 2 || arrShape[0] !== arrShape[1])
		{
			throw new Error('JMatrix: power needs a square matrix');
		}

		if (objParameters_a.n % 1 !== 0 || objParameters_a.n < 0)
		{
			throw new Error('JMatrix: power needs a whole n of at least 0');
		}

		objResult = m_objThis.sets.identity({ n: arrShape[0], scale: m_objThis.scale() });
		objResult.mode(m_objThis.modes());

		for (intI = 0; intI < objParameters_a.n; intI = intI + 1)
		{
			objResult = objResult.calculations.multiply(m_objThis, null);
		}

		return objResult;
	};

	// the Probability Engine's roll-up per group. This matrix is groups x 2: column 0 the group value V, column 1 the
	// row count n. Parameters: { total: T, k: 8, priors: [per group, scaled, or null for 'use the share'] }.
	// Returns groups x 4 at the parameter scale (default 10^9): share V/T, estimate (share n + prior k)/(n + k),
	// low max(0, estimate - margin), high min(1, estimate + margin), margin 0.5 / sqrt(n + k), all exact to the scale.
	this.calculations.probabilityRollup = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var objResult = matrix();
		var intScale = (objParameters_a.scale !== undefined) ? objParameters_a.scale : 1000000000;
		var intK = (objParameters_a.k !== undefined) ? objParameters_a.k : 8;
		var objTotal = numberOf(objParameters_a.total);
		var objScale = numberOf(intScale);
		var objShare = null;
		var objPrior = null;
		var objEstimate = null;
		var objMargin = null;
		var objLow = null;
		var objHigh = null;
		var intN = 0;
		var intG = 0;

		if (arrShape === null || arrShape.length !== 2 || arrShape[1] !== 2)
		{
			throw new Error('JMatrix: probabilityRollup needs groups x 2 (value, count)');
		}

		if (objTotal.sign() <= 0)
		{
			objTotal = numberOf(1);
		}
		else
		{
			doNothing();
		}

		objResult.shape([arrShape[0], 4]);
		objResult.scale(intScale);

		for (intG = 0; intG < arrShape[0]; intG = intG + 1)
		{
			intN = m_objThis.cell([intG, 1]).toNumber();
			objShare = numberOf(m_objThis.cell([intG, 0])).multiply(intScale).divide(objTotal).result();
			objPrior = (objParameters_a.priors !== undefined && objParameters_a.priors[intG] !== null && objParameters_a.priors[intG] !== undefined) ? numberOf(objParameters_a.priors[intG]) : objShare;
			objEstimate = numberOf(objShare).multiply(intN).add(numberOf(objPrior).multiply(intK)).divide(intN + intK).result();
			// margin = floor(S / (2 sqrt(n + k))) = floor(sqrt(S^2 / (4 (n + k))))
			objMargin = numberOf(objScale).multiply(objScale).divide(4 * (intN + intK)).result().sqrt();
			objLow = numberOf(objEstimate).subtract(objMargin).result();
			objHigh = numberOf(objEstimate).add(objMargin).result();

			if (objLow.sign() < 0)
			{
				objLow = numberOf(0);
			}
			else
			{
				doNothing();
			}

			if (objHigh.greaterThan(objScale))
			{
				objHigh = numberOf(intScale);
			}
			else
			{
				doNothing();
			}

			objResult.set([intG, 0], objShare);
			objResult.set([intG, 1], objEstimate);
			objResult.set([intG, 2], objLow);
			objResult.set([intG, 3], objHigh);
		}

		return objResult;
	};

	// the product of every cell, as a JNumber (the scale not divided out)
	this.calculations.product = function(varArgument_a, objParameters_a)
	{
		var objResult = numberOf(1).mode(m_objThis.modes());

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult = numberOf(objResult).multiply(objCell_a).result();
		});

		return objResult;
	};

	// the rank of a 2-D matrix, exact, by fraction-free elimination
	this.calculations.rank = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var arrRows = [];
		var intRank = 0;
		var intRow = 0;
		var intCol = 0;
		var intI = 0;
		var intJ = 0;
		var intPivot = -1;
		var arrSwap = null;

		if (arrShape === null || arrShape.length !== 2)
		{
			throw new Error('JMatrix: rank needs a 2-D matrix');
		}

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			arrRows.push([]);

			for (intJ = 0; intJ < arrShape[1]; intJ = intJ + 1)
			{
				arrRows[intI].push(numberOf(m_objThis.cell([intI, intJ])));
			}
		}

		for (intCol = 0; intCol < arrShape[1] && intRow < arrShape[0]; intCol = intCol + 1)
		{
			intPivot = -1;

			for (intI = intRow; intI < arrShape[0] && intPivot < 0; intI = intI + 1)
			{
				if (!arrRows[intI][intCol].isZero())
				{
					intPivot = intI;
				}
				else
				{
					doNothing();
				}
			}

			if (intPivot >= 0)
			{
				arrSwap = arrRows[intRow];
				arrRows[intRow] = arrRows[intPivot];
				arrRows[intPivot] = arrSwap;

				for (intI = intRow + 1; intI < arrShape[0]; intI = intI + 1)
				{
					for (intJ = intCol + 1; intJ < arrShape[1]; intJ = intJ + 1)
					{
						arrRows[intI][intJ] = numberOf(arrRows[intI][intJ]).multiply(arrRows[intRow][intCol]).subtract(numberOf(arrRows[intI][intCol]).multiply(arrRows[intRow][intJ])).result();
					}

					arrRows[intI][intCol] = numberOf(0);
				}

				intRow = intRow + 1;
				intRank = intRank + 1;
			}
			else
			{
				doNothing();
			}
		}

		return numberOf(intRank);
	};

	// every cell mod m, as a non-negative residue: positions on a circle of m places. { m }
	this.calculations.residues = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);
		var objM = numberOf(objParameters_a.m);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			var objValue = numberOf(objCell_a).mode(m_objThis.modes()).remainder(objM).result();

			if (objValue.sign() < 0)
			{
				objValue = objValue.add(objM).result();
			}
			else
			{
				doNothing();
			}

			objResult.set(arrIndices_a, objValue);
		});

		return objResult;
	};

	// the cells in reverse traversal order, in the same shape
	this.calculations.reverse = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);
		var arrIndices = (m_objThis.shape() === null) ? m_objThis.keys() : m_objThis.traverse('all', null);
		var intI = 0;

		for (intI = 0; intI < arrIndices.length; intI = intI + 1)
		{
			objResult.set(arrIndices[intI], numberOf(m_objThis.cell(arrIndices[arrIndices.length - 1 - intI])));
		}

		return objResult;
	};

	// every cell times a JNumber (or number) scalar; a scaled scalar is passed as { value, scale } in the parameters
	this.calculations.scalar = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);
		var intDivisor = (objParameters_a !== null && objParameters_a !== undefined && objParameters_a.scale !== undefined) ? objParameters_a.scale : 1;

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			var objValue = numberOf(objCell_a).mode(m_objThis.modes()).multiply(varArgument_a);

			if (intDivisor !== 1)
			{
				objValue = objValue.divide(intDivisor);
			}
			else
			{
				doNothing();
			}

			objResult.set(arrIndices_a, objValue.result());
		});

		return objResult;
	};

	// every cell plus a constant: a translation of the set. The argument is the constant.
	this.calculations.shift = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult.set(arrIndices_a, numberOf(objCell_a).mode(m_objThis.modes()).add(varArgument_a).result());
		});

		return objResult;
	};

	// the cells ascending, as a 1-D matrix
	this.calculations.sort = function(varArgument_a, objParameters_a)
	{
		var arrCells = [];

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			arrCells.push(numberOf(objCell_a));
		});

		return setFrom(sorted(arrCells), m_objThis);
	};

	// one step of a Markov chain: this matrix is the state vector (n cells, 1-D or 1 x n, scaled), the argument
	// the row-stochastic transition matrix (n x n, same scale, each row summing to the scale). The product with
	// the scale divided out, the units lost to truncation given back to the cells with the largest remainders, so
	// the state keeps its mass exactly across any number of steps. The result has the state's shape.
	this.calculations.step = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var arrShapeT = varArgument_a.shape();
		var blnFlat = (arrShape !== null && arrShape.length === 1);
		var intN = blnFlat ? arrShape[0] : ((arrShape !== null && arrShape.length === 2 && arrShape[0] === 1) ? arrShape[1] : -1);
		var objScale = numberOf(varArgument_a.scale());
		var objResult = like(m_objThis);
		var arrNumerators = [];
		var arrQuotients = [];
		var arrRemainders = [];
		var arrOrder = [];
		var objMass = numberOf(0);
		var objSum = null;
		var objLost = null;
		var intI = 0;
		var intJ = 0;

		if (intN < 0 || arrShapeT === null || arrShapeT.length !== 2 || arrShapeT[0] !== intN || arrShapeT[1] !== intN)
		{
			throw new Error('JMatrix: step needs a state of n cells and an n x n transition matrix');
		}

		for (intJ = 0; intJ < intN; intJ = intJ + 1)
		{
			objSum = numberOf(0).mode(m_objThis.modes());

			for (intI = 0; intI < intN; intI = intI + 1)
			{
				objSum = objSum.add(numberOf(m_objThis.cell(blnFlat ? [intI] : [0, intI])).mode(m_objThis.modes()).multiply(varArgument_a.cell([intI, intJ])));
			}

			objSum = objSum.result();
			arrNumerators.push(objSum);
			arrQuotients.push(numberOf(objSum).divide(objScale).result());
			arrRemainders.push(numberOf(objSum).remainder(objScale).result());
			arrOrder.push(intJ);
			objMass = objMass.add(objSum);
		}

		// the units lost: (sum of numerators - sum of truncated quotients * scale) / scale, handed to the largest remainders
		objLost = objMass.result();

		for (intJ = 0; intJ < intN; intJ = intJ + 1)
		{
			objLost = numberOf(objLost).subtract(numberOf(arrQuotients[intJ]).multiply(objScale)).result();
		}

		objLost = numberOf(objLost).divide(objScale).result();
		arrOrder.sort(function(intA_a, intB_a)
		{
			return arrRemainders[intB_a].compare(arrRemainders[intA_a]);
		});

		for (intI = 0; intI < intN && objLost.sign() > 0; intI = intI + 1)
		{
			arrQuotients[arrOrder[intI]] = numberOf(arrQuotients[arrOrder[intI]]).add(1).result();
			objLost = numberOf(objLost).subtract(1).result();
		}

		for (intJ = 0; intJ < intN; intJ = intJ + 1)
		{
			objResult.set(blnFlat ? [intJ] : [0, intJ], arrQuotients[intJ]);
		}

		return objResult;
	};

	// a - b, cell by cell
	this.calculations.subtract = function(varArgument_a, objParameters_a)
	{
		return elementwise(m_objThis, varArgument_a, 'subtract');
	};

	// the sum over the shape as a JNumber: a hole reads by the absence policy, so a poison-absence matrix with a
	// hole sums to #, a ghost-absence one sums what is there (a map, having no shape, sums its present cells)
	this.calculations.sum = function(varArgument_a, objParameters_a)
	{
		var objResult = numberOf(0).mode(m_objThis.modes());
		var arrIndices = m_objThis.traverse('all', null);
		var intI = 0;

		for (intI = 0; intI < arrIndices.length; intI = intI + 1)
		{
			objResult = objResult.add(m_objThis.cell(arrIndices[intI]));
		}

		return objResult.result();
	};

	// the values in exactly one of the two matrices, each once, ascending
	this.calculations.symmetricDifference = function(varArgument_a, objParameters_a)
	{
		var objA = m_objThis.calculations.difference(varArgument_a, null);
		var objB = varArgument_a.calculations.difference(m_objThis, null);

		return objA.calculations.union(objB, null);
	};

	// the trace of a square matrix, as a JNumber
	this.calculations.trace = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var objResult = numberOf(0).mode(m_objThis.modes());
		var intI = 0;

		if (arrShape === null || arrShape.length !== 2 || arrShape[0] !== arrShape[1])
		{
			throw new Error('JMatrix: trace needs a square matrix');
		}

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			objResult = numberOf(objResult).add(m_objThis.cell([intI, intI])).result();
		}

		return objResult;
	};

	// applies a transformation to points. This matrix is the points, N x D (one point per row); the argument is the
	// (D+1) x (D+1) homogeneous transformation (scaled or not). Each point gains a 1, is multiplied by the transpose
	// of the transformation, and the result is divided by the transformation's scale. Returns N x D.
	this.calculations.transform = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var arrShapeT = varArgument_a.shape();
		var objPoints = null;
		var objProduct = null;
		var objResult = matrix();
		var intI = 0;
		var intJ = 0;
		var intD = 0;

		if (arrShape === null || arrShape.length !== 2 || arrShapeT === null || arrShapeT.length !== 2 || arrShapeT[0] !== arrShape[1] + 1 || arrShapeT[1] !== arrShape[1] + 1)
		{
			throw new Error('JMatrix: transform needs points N x D and a (D+1) x (D+1) transformation');
		}

		intD = arrShape[1];
		objPoints = matrix();
		objPoints.shape([arrShape[0], intD + 1]);
		objPoints.scale(m_objThis.scale());
		objPoints.mode(m_objThis.modes());
		objPoints.absence(m_objThis.absence());

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			for (intJ = 0; intJ < intD; intJ = intJ + 1)
			{
				objPoints.set([intI, intJ], m_objThis.cell([intI, intJ]));
			}

			objPoints.set([intI, intD], m_objThis.scale());
		}

		objProduct = objPoints.calculations.multiply(varArgument_a.calculations.transpose(null, null), null);
		objResult.shape([arrShape[0], intD]);
		objResult.scale(objProduct.scale());
		objResult.mode(m_objThis.modes());
		objResult.absence(m_objThis.absence());

		for (intI = 0; intI < arrShape[0]; intI = intI + 1)
		{
			for (intJ = 0; intJ < intD; intJ = intJ + 1)
			{
				objResult.set([intI, intJ], objProduct.cell([intI, intJ]));
			}
		}

		return objResult;
	};

	// the transpose of a 2-D matrix
	this.calculations.transpose = function(varArgument_a, objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var objResult = matrix();

		if (arrShape === null || arrShape.length !== 2)
		{
			throw new Error('JMatrix: transpose needs a 2-D matrix');
		}

		objResult.shape([arrShape[1], arrShape[0]]);
		objResult.scale(m_objThis.scale());
		objResult.mode(m_objThis.modes());
		objResult.absence(m_objThis.absence());
		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult.set([arrIndices_a[1], arrIndices_a[0]], objCell_a);
		});

		return objResult;
	};

	// the values in either, each once, ascending: a 1-D matrix
	this.calculations.union = function(varArgument_a, objParameters_a)
	{
		var objSeen = {};
		var arrCells = [];
		var fnTake = function(objCell_a, arrIndices_a)
		{
			var strKey = objCell_a.toString();

			if (!objSeen.hasOwnProperty(strKey))
			{
				objSeen[strKey] = true;
				arrCells.push(numberOf(objCell_a));
			}
			else
			{
				doNothing();
			}
		};

		m_objThis.each(fnTake);
		varArgument_a.each(fnTake);

		return setFrom(sorted(arrCells), m_objThis);
	};

	// cell by cell combine under a callback: fn(objA, objB) -> anything numberOf() takes, over this matrix's cells
	// and the argument's at the same indices. { fn }
	this.calculations.zip = function(varArgument_a, objParameters_a)
	{
		var objResult = like(m_objThis);

		m_objThis.each(function(objCell_a, arrIndices_a)
		{
			objResult.set(arrIndices_a, numberOf(objParameters_a.fn(numberOf(objCell_a).mode(m_objThis.modes()), numberOf(varArgument_a.cell(arrIndices_a)).mode(m_objThis.modes()))));
		});

		return objResult;
	};

	// the cell at the indices: the JNumber itself when present, else what the absence policy says
	this.cell = function(arrIndices_a)
	{
		var strKey = indexKey(arrIndices_a);
		var objResult = null;

		requireSettled('cell');

		if (m_arrShape !== null && !inShape(arrIndices_a))
		{
			throw new Error('JMatrix: index ' + strKey + ' outside the shape ' + m_arrShape.join('x'));
		}

		if (m_objCells.hasOwnProperty(strKey))
		{
			objResult = m_objCells[strKey];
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
		}

		return objResult;
	};

	// a deep copy: cells, shape, scale, absence and mode
	this.copy = function()
	{
		var objResult = matrix();
		var strKey = '';

		requireSettled('copy');

		objResult.shape(m_arrShape === null ? null : m_arrShape.slice(0));
		objResult.mode(m_objMode);
		objResult.scale(m_intScale);
		objResult.absence(m_strAbsence);

		for (strKey in m_objCells)
		{
			if (m_objCells.hasOwnProperty(strKey))
			{
				objResult.set(indexParse(strKey), number(m_objCells[strKey]));
			}
			else
			{
				doNothing();
			}
		}

		return objResult;
	};

	// how many cells are present
	this.count = function()
	{
		var intResult = 0;
		var strKey = '';

		requireSettled('count');

		for (strKey in m_objCells)
		{
			if (m_objCells.hasOwnProperty(strKey))
			{
				intResult = intResult + 1;
			}
			else
			{
				doNothing();
			}
		}

		return intResult;
	};

	// a set by name, as a new matrix; the callback, if given, sees the result and may return a replacement.
	// sets.name(parameters) is the same without the callback
	this.create = function(strName_a, objParameters_a, fnAfter_a)
	{
		if (!m_objThis.sets.hasOwnProperty(strName_a))
		{
			throw new Error('JMatrix: no set named ' + strName_a);
		}

		return after('create ' + strName_a, m_objThis.sets[strName_a](objParameters_a), fnAfter_a);
	};

	// the longest branch, in nodes
	this.depth = function()
	{
		requireTree('depth');

		var intResult = 0;

		function measure(objNode_a, intDepth_a)
		{
			if (objNode_a !== null)
			{
				if (intDepth_a > intResult)
				{
					intResult = intDepth_a;
				}
				else
				{
					doNothing();
				}

				measure(nodeAt(objNode_a.intLeft), intDepth_a + 1);
				measure(nodeAt(objNode_a.intRight), intDepth_a + 1);
			}
			else
			{
				doNothing();
			}
		}

		measure(nodeAt(m_intRoot), 1);

		return intResult;
	};

	// calls fnCallback_a(objJNumber, arrIndices) for every present cell, in key order
	this.each = function(fnCallback_a)
	{
		var arrKeys = m_objThis.keys();
		var intI = 0;

		requireSettled('each');

		for (intI = 0; intI < arrKeys.length; intI = intI + 1)
		{
			m_arrEachIndices = arrKeys[intI];
			fnCallback_a(m_objCells[indexKey(arrKeys[intI])], arrKeys[intI]);
		}

		return m_objThis;
	};

	// the plan, stopped at the first step whose estimated bytes exceed the megabytes given
	this.guard = function(dblMegabytes_a)
	{
		if (typeof dblMegabytes_a !== 'number' || dblMegabytes_a < 0)
		{
			throw new Error('JMatrix: guard needs megabytes, 0 or more');
		}

		return planSteps(Math.floor(dblMegabytes_a * 1048576));
	};

	// is the cell present
	this.has = function(arrIndices_a)
	{
		requireSettled('has');

		return m_objCells.hasOwnProperty(indexKey(arrIndices_a));
	};

	// the nodes in order: [{ objValue, objCount, intOrdinal }, ...]
	this.inOrder = function()
	{
		requireTree('inOrder');

		var arrOut = [];

		walkNode(nodeAt(m_intRoot), arrOut);

		return arrOut;
	};

	// the present indices, sorted row-major
	this.keys = function()
	{
		var arrResult = [];
		var strKey = '';

		requireSettled('keys');

		for (strKey in m_objCells)
		{
			if (m_objCells.hasOwnProperty(strKey))
			{
				arrResult.push(indexParse(strKey));
			}
			else
			{
				doNothing();
			}
		}

		arrResult.sort(function(arrA_a, arrB_a)
		{
			var intResult = 0;
			var intI = 0;

			for (intI = 0; intI < arrA_a.length && intResult === 0; intI = intI + 1)
			{
				intResult = arrA_a[intI] - arrB_a[intI];
			}

			return intResult;
		});

		return arrResult;
	};

	// loads nested arrays (a row of values is 1-D, rows of rows 2-D, and so on; every row the same length), or
	// another JMatrix (copied); nothing gives an empty map (set a shape with shape())
	this.load = function(varSource_a)
	{
		var arrShape = [];
		var objSource = null;

		function walk(varLevel_a, arrPrefix_a)
		{
			var intJ = 0;

			if (Object.prototype.toString.call(varLevel_a) === '[object Array]')
			{
				if (arrShape.length === arrPrefix_a.length)
				{
					arrShape.push(varLevel_a.length);
				}
				else if (arrShape[arrPrefix_a.length] !== varLevel_a.length)
				{
					throw new Error('JMatrix: ragged rows');
				}
				else
				{
					doNothing();
				}

				for (intJ = 0; intJ < varLevel_a.length; intJ = intJ + 1)
				{
					walk(varLevel_a[intJ], arrPrefix_a.concat([intJ]));
				}
			}
			else
			{
				m_objCells[indexKey(arrPrefix_a)] = number(varLevel_a);
			}
		}

		if (varSource_a instanceof JMatrix)
		{
			objSource = varSource_a.copy();
			m_objCells = {};
			m_objThis.shape(objSource.shape());
			m_objThis.mode(objSource.modes());
			m_objThis.scale(objSource.scale());
			m_objThis.absence(objSource.absence());
			objSource.each(function(objCell_a, arrIndices_a)
			{
				m_objCells[indexKey(arrIndices_a)] = objCell_a;
			});
		}
		else if (Object.prototype.toString.call(varSource_a) === '[object Array]')
		{
			m_objCells = {};
			walk(varSource_a, []);
			m_arrShape = arrShape;
		}
		else if (varSource_a === undefined)
		{
			m_objCells = {};
			m_arrShape = null;
		}
		else
		{
			throw new Error('JMatrix: load needs nested arrays or a JMatrix');
		}

		return m_objThis;
	};

	// the counts of failed and half-failed observations: { objPoison, objGhost } as JNumbers
	this.marks = function()
	{
		requireTree('marks');

		return { objPoison: (m_objPoison === null) ? numberOf(0) : numberOf(m_objPoison.objCount), objGhost: (m_objGhost === null) ? numberOf(0) : numberOf(m_objGhost.objCount) };
	};

	// the JNumber mode for the cells; with no argument, reads it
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
						throw new Error('JMatrix: ' + strKey + ' must be carry, stop or abort');
					}
				}
				else if (!m_objMode.hasOwnProperty(strKey) || typeof objMode_a[strKey] !== 'boolean')
				{
					throw new Error('JMatrix: unknown mode ' + strKey);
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

		for (strKey in m_objCells)
		{
			if (m_objCells.hasOwnProperty(strKey))
			{
				m_objCells[strKey].mode(m_objMode);
			}
			else
			{
				doNothing();
			}
		}

		return m_objThis;
	};

	this.modes = function()
	{
		return { divideByZero: m_objMode.divideByZero, infinitesimal: m_objMode.infinitesimal, negativePrimes: m_objMode.negativePrimes, onPoison: m_objMode.onPoison, onGhost: m_objMode.onGhost };
	};

	// the node holding a value, or null; '#' and "#'" find the mark nodes. For the tree reads' own use.
	this.node = function(objValue_a)
	{
		requireTree('node');

		return find(objValue_a);
	};

	// how many distinct real values the tree holds
	this.nodes = function()
	{
		requireTree('nodes');

		return m_arrNodes.length;
	};

	// the parent map of the tree: rows [value, parent value] in order, the root's parent being itself. For
	// looking at the shape the rule built.
	this.parents = function()
	{
		requireTree('parents');

		var arrRows = [];

		function visit(objNode_a, objParent_a)
		{
			if (objNode_a !== null)
			{
				visit(nodeAt(objNode_a.intLeft), objNode_a);
				arrRows.push([numberOf(objNode_a.objValue), numberOf(objParent_a.objValue)]);
				visit(nodeAt(objNode_a.intRight), objNode_a);
			}
			else
			{
				doNothing();
			}
		}

		if (m_intRoot >= 0)
		{
			visit(nodeAt(m_intRoot), nodeAt(m_intRoot));
		}
		else
		{
			doNothing();
		}

		return matrix(arrRows);
	};

	// the plan: one step per pending calculation, sized from the shapes without running anything
	this.plan = function()
	{
		return planSteps(-1);
	};

	// the pending plan's head node, or null when settled
	this.planNode = function()
	{
		return m_objPlan;
	};

	// the pointer constraint on the cells: 'none' (a plain matrix) or 'tree' (rows are nodes [value, count, left,
	// right], the pointer cells indexing other rows, values placed by nearest neighbour, left-loaded). Set before
	// any cell is placed. With no argument, reads it.
	this.pointers = function(strConstraint_a)
	{
		var varResult = m_strPointers;

		if (strConstraint_a !== undefined)
		{
			if (strConstraint_a !== 'tree' && strConstraint_a !== 'none')
			{
				throw new Error('JMatrix: pointers must be tree or none');
			}

			if (m_objThis.count() > 0)
			{
				throw new Error('JMatrix: pointers must be set before cells are placed');
			}

			m_strPointers = strConstraint_a;

			if (strConstraint_a === 'tree')
			{
				m_objTotal = numberOf(0);
				m_arrShape = [0, 4];
				m_objThis.mode({ divideByZero: true });
			}
			else
			{
				doNothing();
			}

			varResult = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	// the proof as a control vector: with no name, each cell's own proof program in turn (a tree: the order and
	// counts of its nodes as well); with a calculation's name, the axioms of that calculation on this matrix and the
	// argument, as check lines. Run with new JControl().verify(rows)
	this.proof = function(strName_a, varArgument_a, objParameters_a)
	{
		var arrRows = [];
		var arrIndices = null;
		var arrCellRows = null;
		var intI = 0;
		var intJ = 0;

		requireSettled('proof');

		if (strName_a === undefined)
		{
			arrRows.push(['note', 'immediate', 0, 'a JMatrix of ' + m_objThis.count() + ' cells' + ((m_arrShape === null) ? ' (a map)' : ' in shape ' + m_arrShape.join('x')) + ((m_strPointers === 'tree') ? ', a tree' : '')]);
			arrRows.push(['load', 'immediate', m_intScale, 'the scale']);
			arrRows.push(['checkPositive', 'immediate', 0, 'the scale is a whole number of at least 1']);
			arrIndices = (m_arrShape === null) ? m_objThis.keys() : m_objThis.traverse('all', null);

			for (intI = 0; intI < arrIndices.length; intI = intI + 1)
			{
				arrRows.push(['note', 'immediate', 0, 'cell ' + arrIndices[intI].join(',')]);
				arrCellRows = m_objThis.cell(arrIndices[intI]).proof();

				for (intJ = 0; intJ < arrCellRows.length; intJ = intJ + 1)
				{
					arrRows.push(arrCellRows[intJ]);
				}
			}

			if (m_strPointers === 'tree')
			{
				treeProof(arrRows);
			}
			else
			{
				doNothing();
			}
		}
		else
		{
			if (!m_objThis.calculations.hasOwnProperty(strName_a))
			{
				throw new Error('JMatrix: no calculation named ' + strName_a);
			}

			arrRows.push(['note', 'immediate', 0, 'the calculation ' + strName_a + ' on a JMatrix of ' + m_objThis.count() + ' cells']);

			if (m_objThis.axioms.hasOwnProperty(strName_a))
			{
				m_objThis.axioms[strName_a](varArgument_a, objParameters_a, arrRows);
			}
			else
			{
				arrRows.push(['assume', 'immediate', 0, 'the calculation ' + strName_a + ' declares no axioms']);
			}
		}

		return arrRows;
	};

	// a read: an entry of this tree's reads object with its parameters (null for none); the callback, if
	// given, gets the result and may return a replacement
	this.read = function(strName_a, objParameters_a, fnAfter_a)
	{
		requireTree('read');

		var varResult = null;
		var varReturned = null;

		if (!m_objThis.reads.hasOwnProperty(strName_a))
		{
			throw new Error('JMatrix: no read named ' + strName_a);
		}

		varResult = m_objThis.reads[strName_a](objParameters_a);

		if (fnAfter_a !== undefined)
		{
			if (typeof fnAfter_a !== 'function')
			{
				throw new Error('JMatrix: read callback must be a function');
			}

			varReturned = fnAfter_a(varResult, { strWhat: 'read ' + strName_a });

			if (varReturned !== undefined)
			{
				varResult = varReturned;
			}
			else
			{
				doNothing();
			}
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	// the reads of a tree-constrained matrix, each (objParameters_a); extend by assignment
	this.reads = {};

	// the values grouped by an increment: { width } puts every value in the bucket (k - 1) * width < v <= k * width,
	// a boundary value belonging to the bucket on its left. Rows [lower, upper, count] for the buckets that hold
	// anything, in order. Reading at tenths, hundredths or thousandths of the scale is this read with that width;
	// the increment is chosen at read time and the data is untouched.
	this.reads.bucket = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var objWidth = numberOf(objParameters_a.width);
		var arrRows = [];
		var objK = null;
		var objLast = null;
		var objCount = numberOf(0);
		var intI = 0;

		if (objWidth.sign() <= 0)
		{
			throw new Error('JMatrix: bucket needs a positive width');
		}

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objK = ceilingDivide(arrWalk[intI].objValue, objWidth);

			if (objLast !== null && !objK.equal(objLast))
			{
				arrRows.push([numberOf(objLast).subtract(1).multiply(objWidth).result(), numberOf(objLast).multiply(objWidth).result(), objCount]);
				objCount = numberOf(0);
			}
			else
			{
				doNothing();
			}

			objCount = numberOf(objCount).add(arrWalk[intI].objCount).result();
			objLast = objK;
		}

		if (objLast !== null)
		{
			arrRows.push([numberOf(objLast).subtract(1).multiply(objWidth).result(), numberOf(objLast).multiply(objWidth).result(), objCount]);
		}
		else
		{
			doNothing();
		}

		return matrix(arrRows);
	};

	// the single-linkage hierarchy of the distinct values: one row per merge, [left group, right group, height,
	// population], groups 0..n-1 being the values in order and n, n+1, ... the merges in the order made. Merges go
	// from the smallest gap up; equal gaps merge leftmost first. This is the dendrogram the tree's gaps imply; it
	// is derived, not the tree's own branch shape, because heights along a branch need not be monotone.
	this.reads.dendrogram = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var arrGroups = [];
		var arrRows = [];
		var arrOrder = [];
		var intI = 0;
		var intGap = 0;
		var intNext = arrWalk.length;
		var arrGapValues = [];

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			arrGroups.push({ intId: intI, objCount: numberOf(arrWalk[intI].objCount) });
		}

		for (intI = 0; intI + 1 < arrWalk.length; intI = intI + 1)
		{
			arrGapValues.push(numberOf(arrWalk[intI + 1].objValue).subtract(arrWalk[intI].objValue).result());
			arrOrder.push(intI);
		}

		arrOrder.sort(function(intA_a, intB_a)
		{
			var intCompare = arrGapValues[intA_a].compare(arrGapValues[intB_a]);

			return (intCompare !== 0) ? intCompare : intA_a - intB_a;
		});

		// each gap merges the group to its left with the group to its right; groups are tracked per position
		for (intI = 0; intI < arrOrder.length; intI = intI + 1)
		{
			intGap = arrOrder[intI];
			arrRows.push([numberOf(arrGroups[intGap].intId), numberOf(arrGroups[intGap + 1].intId), arrGapValues[intGap], numberOf(arrGroups[intGap].objCount).add(arrGroups[intGap + 1].objCount).result()]);
			mergeGroups(arrGroups, intGap, intNext, arrRows[arrRows.length - 1][3]);
			intNext = intNext + 1;
		}

		return matrix(arrRows);
	};

	// the values with their counts and twice the span each one owns (the gap to its left neighbour plus the gap to
	// its right; at an edge the one gap counted twice): [value, count, span2]. count / (span2 / 2) is the density
	// as an exact fraction.
	this.reads.density = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var arrRows = [];
		var objLeft = null;
		var objRight = null;
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objLeft = (intI > 0) ? numberOf(arrWalk[intI].objValue).subtract(arrWalk[intI - 1].objValue).result() : null;
			objRight = (intI + 1 < arrWalk.length) ? numberOf(arrWalk[intI + 1].objValue).subtract(arrWalk[intI].objValue).result() : null;

			if (objLeft === null)
			{
				objLeft = (objRight === null) ? numberOf(0) : objRight;
			}
			else
			{
				doNothing();
			}

			if (objRight === null)
			{
				objRight = objLeft;
			}
			else
			{
				doNothing();
			}

			arrRows.push([numberOf(arrWalk[intI].objValue), numberOf(arrWalk[intI].objCount), numberOf(objLeft).add(objRight).result()]);
		}

		return matrix(arrRows);
	};

	// the entropy of the distribution of the known values in nats, as round(H * scale): { scale, guard } (guard 15
	// unless given). H = ln T - (1 / T) sum c ln c over the real values, T their total, every log taken exactly at
	// scale * 10^guard and rounded once at the end. The failed observations are not folded in as one more outcome
	// - their entropy is unknown - and their share is read from marks() beside this.
	this.reads.entropy = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var intGuard = (objParameters_a.guard !== undefined) ? objParameters_a.guard : 15;
		var objScale = numberOf(objParameters_a.scale);
		var objWide = numberOf(objScale).multiply(powerOf(10, intGuard)).result();
		var objTotal = numberOf(0);
		var objSum = numberOf(0);
		var objResult = null;
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objTotal = numberOf(objTotal).add(arrWalk[intI].objCount).result();
		}

		if (objTotal.isZero())
		{
			throw new Error('JMatrix: entropy with no known values');
		}

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objSum = objSum.add(numberOf(arrWalk[intI].objCount).multiply(numberOf(arrWalk[intI].objCount).functions.log(1, objWide, 0)));
		}

		objSum = objSum.result();
		objResult = numberOf(objTotal).multiply(numberOf(objTotal).functions.log(1, objWide, 0)).subtract(objSum).result();

		return roundDivide(objResult, numberOf(objTotal).multiply(powerOf(10, intGuard)).result());
	};

	// the differences between consecutive distinct values, in order: a 1-D matrix of n - 1 gaps
	this.reads.gaps = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var arrCells = [];
		var intI = 0;

		for (intI = 0; intI + 1 < arrWalk.length; intI = intI + 1)
		{
			arrCells.push(numberOf(arrWalk[intI + 1].objValue).subtract(arrWalk[intI].objValue).result());
		}

		return matrix(arrCells);
	};

	// a two-axis cut of a tree of tuples [x, y]: { widths: [wx, wy] } buckets x by wx and, within each, the y's
	// under those x nodes by wy, both left-loaded as bucket is. Rows [x lower, y lower, count] for the cells that
	// hold anything, x then y in order: a heat map at the increments chosen, read from the one capture.
	this.reads.grid = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var objWidthX = numberOf(objParameters_a.widths[0]);
		var objWidthY = numberOf(objParameters_a.widths[1]);
		var objColumns = {};
		var arrColumnKeys = [];
		var arrRows = [];
		var objKX = null;
		var objKY = null;
		var arrYWalk = null;
		var strKX = '';
		var strKY = '';
		var intI = 0;
		var intJ = 0;

		if (objWidthX.sign() <= 0 || objWidthY.sign() <= 0)
		{
			throw new Error('JMatrix: grid needs positive widths');
		}

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objKX = ceilingDivide(arrWalk[intI].objValue, objWidthX);
			strKX = objKX.toString();

			if (!objColumns.hasOwnProperty(strKX))
			{
				objColumns[strKX] = { objK: objKX, objCells: {}, arrKeys: [] };
				arrColumnKeys.push(strKX);
			}
			else
			{
				doNothing();
			}

			arrYWalk = (arrWalk[intI].objNext === null) ? [] : arrWalk[intI].objNext.inOrder();

			for (intJ = 0; intJ < arrYWalk.length; intJ = intJ + 1)
			{
				objKY = ceilingDivide(arrYWalk[intJ].objValue, objWidthY);
				strKY = objKY.toString();

				if (!objColumns[strKX].objCells.hasOwnProperty(strKY))
				{
					objColumns[strKX].objCells[strKY] = { objK: objKY, objCount: numberOf(0) };
					objColumns[strKX].arrKeys.push(strKY);
				}
				else
				{
					doNothing();
				}

				objColumns[strKX].objCells[strKY].objCount = numberOf(objColumns[strKX].objCells[strKY].objCount).add(arrYWalk[intJ].objCount).result();
			}
		}

		for (intI = 0; intI < arrColumnKeys.length; intI = intI + 1)
		{
			objColumns[arrColumnKeys[intI]].arrKeys.sort(compareKeys);

			for (intJ = 0; intJ < objColumns[arrColumnKeys[intI]].arrKeys.length; intJ = intJ + 1)
			{
				objKX = objColumns[arrColumnKeys[intI]].objK;
				objKY = objColumns[arrColumnKeys[intI]].objCells[objColumns[arrColumnKeys[intI]].arrKeys[intJ]].objK;
				arrRows.push([numberOf(objKX).subtract(1).multiply(objWidthX).result(), numberOf(objKY).subtract(1).multiply(objWidthY).result(), objColumns[arrColumnKeys[intI]].objCells[objColumns[arrColumnKeys[intI]].arrKeys[intJ]].objCount]);
			}
		}

		return matrix(arrRows);
	};

	// the groups at a tightness: { n } cuts at the n largest gaps (equal gaps: leftmost first), giving n + 1 groups,
	// or every value its own group when there are fewer gaps than n - the level asked for, or the deepest the data
	// reaches, whichever is lower. Rows [from, to, count], the counts rolled up to the cut.
	this.reads.level = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var arrGapValues = [];
		var arrOrder = [];
		var arrCut = [];
		var arrRows = [];
		var objCount = null;
		var intStart = 0;
		var intI = 0;

		if (objParameters_a.n % 1 !== 0 || objParameters_a.n < 0)
		{
			throw new Error('JMatrix: level needs a whole number of cuts');
		}

		for (intI = 0; intI + 1 < arrWalk.length; intI = intI + 1)
		{
			arrGapValues.push(numberOf(arrWalk[intI + 1].objValue).subtract(arrWalk[intI].objValue).result());
			arrOrder.push(intI);
			arrCut.push(false);
		}

		arrOrder.sort(function(intA_a, intB_a)
		{
			var intCompare = arrGapValues[intB_a].compare(arrGapValues[intA_a]);

			return (intCompare !== 0) ? intCompare : intA_a - intB_a;
		});

		for (intI = 0; intI < objParameters_a.n && intI < arrOrder.length; intI = intI + 1)
		{
			arrCut[arrOrder[intI]] = true;
		}

		objCount = numberOf(0);

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			objCount = numberOf(objCount).add(arrWalk[intI].objCount).result();

			if (intI + 1 === arrWalk.length || arrCut[intI])
			{
				arrRows.push([numberOf(arrWalk[intStart].objValue), numberOf(arrWalk[intI].objValue), objCount]);
				objCount = numberOf(0);
				intStart = intI + 1;
			}
			else
			{
				doNothing();
			}
		}

		return matrix(arrRows);
	};

	// the distribution of what follows a context: { context: [v1, ..., vk] }, the tuples having been added with k
	// elements of context and one of outcome. Returns rows [value, count] of the outcomes seen after that context,
	// a failed or half-failed outcome among them as # or #' with its count (a context may hold a mark too: what
	// followed an unknown);
	// a context never seen backs off by dropping its oldest element, the remaining suffix matched at the same
	// depth with the dropped positions free, until something matches - at the end the outcomes after any context.
	// The result carries intDepth, how many elements of the context were matched.
	this.reads.next = function(objParameters_a)
	{
		var arrContext = objParameters_a.context.slice();
		var intLength = arrContext.length;
		var objCounts = null;
		var arrRows = [];
		var arrKeys = [];
		var objResult = null;
		var intI = 0;

		while (objCounts === null)
		{
			objCounts = {};
			collect(m_objThis, intLength - arrContext.length, arrContext, objCounts);
			arrKeys = keysOf(objCounts);

			if (arrKeys.length === 0 && arrContext.length > 0)
			{
				objCounts = null;
				arrContext.shift();
			}
			else
			{
				doNothing();
			}
		}

		for (intI = 0; intI < arrKeys.length; intI = intI + 1)
		{
			arrRows.push([numberOf(arrKeys[intI]).mode({ divideByZero: true }), objCounts[arrKeys[intI]]]);
		}

		objResult = matrix(arrRows);
		objResult.intDepth = arrContext.length;

		return objResult;
	};

	// the count of values in [from, to] over the total, with the failed and half-failed observations that are in
	// the total but could be anywhere: [count, total, poison, ghost]. count / total is the lower bound of the
	// probability and (count + poison + ghost) / total the upper; the truth is in between, and that interval is
	// the honest answer when some observations failed.
	this.reads.probability = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var objFrom = numberOf(objParameters_a.from);
		var objTo = numberOf(objParameters_a.to);
		var objCount = numberOf(0);
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			if (arrWalk[intI].objValue.compare(objFrom) >= 0 && arrWalk[intI].objValue.compare(objTo) <= 0)
			{
				objCount = numberOf(objCount).add(arrWalk[intI].objCount).result();
			}
			else
			{
				doNothing();
			}
		}

		return matrix([objCount, m_objThis.total(), m_objThis.marks().objPoison, m_objThis.marks().objGhost]);
	};

	// the values with counts and the ordinal of the last arrival at each: [value, count, lastOrdinal]; the first
	// value added is ordinal 1. Recency weighting is a read over this.
	this.reads.recency = function(objParameters_a)
	{
		var arrWalk = m_objThis.inOrder();
		var arrRows = [];
		var intI = 0;

		for (intI = 0; intI < arrWalk.length; intI = intI + 1)
		{
			arrRows.push([numberOf(arrWalk[intI].objValue), numberOf(arrWalk[intI].objCount), numberOf(arrWalk[intI].intOrdinal)]);
		}

		return matrix(arrRows);
	};

	// the values with their counts in order: rows [value, count]
	this.reads.walk = function(objParameters_a)
	{
		return distribution(m_objThis);
	};

	this.remove = function(arrIndices_a)
	{
		delete m_objCells[indexKey(arrIndices_a)];

		return m_objThis;
	};

	// runs the planned calculations in order. A chain that ends in a matrix is adopted: this matrix becomes the
	// result and is returned; a chain that ends in a value (sum, count, determinant, contains...) returns that value
	// and leaves this matrix as it was. A value in the middle of a chain goes on as a matrix of one cell.
	this.result = function()
	{
		var arrList = planList();
		var objCurrent = m_objThis;
		var varLast = m_objThis;
		var intI = 0;

		m_objPlan = null;

		for (intI = 0; intI < arrList.length; intI = intI + 1)
		{
			varLast = runOn(objCurrent, arrList[intI]);
			objCurrent = (varLast instanceof JMatrix) ? varLast : matrix([varLast]);
		}

		if (varLast instanceof JMatrix)
		{
			if (varLast !== m_objThis)
			{
				adopt(varLast);
			}
			else
			{
				doNothing();
			}

			varLast = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varLast;
	};

	// the scale: a cell stands for cell / scale. With no argument, reads it.
	this.scale = function(intScale_a)
	{
		var varResult = m_intScale;

		if (intScale_a !== undefined)
		{
			if (typeof intScale_a !== 'number' || intScale_a % 1 !== 0 || intScale_a < 1)
			{
				throw new Error('JMatrix: scale must be a positive integer');
			}

			m_intScale = intScale_a;
			varResult = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	// sets a cell; the value is anything numberOf() takes
	this.set = function(arrIndices_a, varValue_a)
	{
		if (m_arrShape !== null && !inShape(arrIndices_a))
		{
			throw new Error('JMatrix: index ' + indexKey(arrIndices_a) + ' outside the shape ' + m_arrShape.join('x'));
		}

		m_objCells[indexKey(arrIndices_a)] = number(varValue_a);

		return m_objThis;
	};

	// the set creators by name, each (objParameters_a) returning a new matrix; extend by assignment
	this.sets = {};

	// the Bell numbers: { count }, by the Bell triangle
	this.sets.bell = function(objParameters_a)
	{
		var arrCells = [];
		var arrRow = [numberOf(1)];
		var arrNext = null;
		var intI = 0;
		var intJ = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(arrRow[0]));
			arrNext = [numberOf(arrRow[arrRow.length - 1])];

			for (intJ = 0; intJ < arrRow.length; intJ = intJ + 1)
			{
				arrNext.push(numberOf(arrNext[intJ]).add(arrRow[intJ]).result());
			}

			arrRow = arrNext;
		}

		return matrix(arrCells);
	};

	// a 1-D matrix of a callback over the index: { count, fn } with fn(intIndex) -> anything numberOf() takes
	this.sets.build = function(objParameters_a)
	{
		var arrCells = [];
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(objParameters_a.fn(intI));
		}

		return matrix(arrCells);
	};

	// the Catalan numbers: { count }, C_0 .. C_(count-1), each from the last exactly
	this.sets.catalan = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(1);
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objValue));
			objValue = numberOf(objValue).multiply(2 * (2 * intI + 1)).divide(intI + 2).result();
		}

		return matrix(arrCells);
	};

	// the Collatz sequence from a start until it reaches 1, within a step budget: { start, budget }
	this.sets.collatz = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(objParameters_a.start);
		var intSteps = 0;

		if (objValue.sign() <= 0)
		{
			throw new Error('JMatrix: collatz needs a positive start');
		}

		arrCells.push(numberOf(objValue));

		while (!objValue.equal(1) && intSteps < objParameters_a.budget)
		{
			if (numberOf(objValue).remainder(2).result().isZero())
			{
				objValue = numberOf(objValue).divide(2).result();
			}
			else
			{
				objValue = numberOf(objValue).multiply(3).add(1).result();
			}

			arrCells.push(numberOf(objValue));
			intSteps = intSteps + 1;
		}

		if (!objValue.equal(1))
		{
			throw new Error('JMatrix: collatz did not reach 1 within the budget');
		}

		return matrix(arrCells);
	};

	// the composites up to a bound: { upTo }
	this.sets.composites = function(objParameters_a)
	{
		var arrCells = [];
		var intI = 0;

		for (intI = 4; intI <= objParameters_a.upTo; intI = intI + 1)
		{
			if (!numberOf(intI).isPrime())
			{
				arrCells.push(numberOf(intI));
			}
			else
			{
				doNothing();
			}
		}

		return matrix(arrCells);
	};

	// every cell the same value: { shape, value }
	this.sets.constant = function(objParameters_a)
	{
		var objResult = matrix();
		var arrIndices = null;
		var intI = 0;

		objResult.shape(objParameters_a.shape);
		arrIndices = objResult.traverse('all', null);

		for (intI = 0; intI < arrIndices.length; intI = intI + 1)
		{
			objResult.set(arrIndices[intI], objParameters_a.value);
		}

		return objResult;
	};

	// the partial quotients of p / q as a continued fraction, at most count of them: { p, q, count }
	this.sets.continuedFraction = function(objParameters_a)
	{
		var arrCells = [];
		var objP = numberOf(objParameters_a.p);
		var objQ = numberOf(objParameters_a.q);
		var objDivision = null;

		if (objQ.isZero())
		{
			throw new Error('JMatrix: continuedFraction needs q not 0');
		}

		while (!objQ.isZero() && arrCells.length < objParameters_a.count)
		{
			objDivision = numberOf(objP).divmod(objQ);

			// floor, not truncation, so the quotients are the standard ones for a negative p
			if (objDivision.objRemainder.sign() < 0)
			{
				objDivision.objQuotient = numberOf(objDivision.objQuotient).subtract(1).result();
				objDivision.objRemainder = numberOf(objDivision.objRemainder).add(objQ).result();
			}
			else
			{
				doNothing();
			}

			arrCells.push(objDivision.objQuotient);
			objP = objQ;
			objQ = objDivision.objRemainder;
		}

		return matrix(arrCells);
	};

	// count numbers from a start upwards, each coprime to all chosen before it (pairwise gcd 1): a set of a
	// defined size with no shared period. { count, from } from defaults to 2. Values are consecutive candidates
	// that pass, so for from = 2 the set is the primes; a larger from gives a run of mutually aperiodic numbers.
	this.sets.coprime = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf((objParameters_a.from !== undefined) ? objParameters_a.from : 2);
		var blnCoprime = false;
		var intI = 0;

		if (objValue.compare(2) < 0)
		{
			throw new Error('JMatrix: coprime needs from of at least 2');
		}

		while (arrCells.length < objParameters_a.count)
		{
			blnCoprime = true;

			for (intI = 0; intI < arrCells.length && blnCoprime; intI = intI + 1)
			{
				blnCoprime = numberOf(objValue).gcd(arrCells[intI]).equal(1);
			}

			if (blnCoprime)
			{
				arrCells.push(numberOf(objValue));
			}
			else
			{
				doNothing();
			}

			objValue = numberOf(objValue).add(1).result();
		}

		return matrix(arrCells);
	};

	// the digits of n in a radix, most significant first: { n, radix }
	this.sets.digits = function(objParameters_a)
	{
		var arrDigits = [];
		var objN = numberOf(objParameters_a.n).abs();
		var objRadix = numberOf(objParameters_a.radix);
		var objDivision = null;

		if (objRadix.compare(2) < 0)
		{
			throw new Error('JMatrix: digits needs a radix of at least 2');
		}

		if (objN.isZero())
		{
			arrDigits.push(numberOf(0));
		}
		else
		{
			while (!objN.isZero())
			{
				objDivision = numberOf(objN).divmod(objRadix);
				arrDigits.push(objDivision.objRemainder);
				objN = objDivision.objQuotient;
			}

			arrDigits.reverse();
		}

		return matrix(arrDigits);
	};

	// the divisors of n, ascending: { n }, by factorisation
	this.sets.divisors = function(objParameters_a)
	{
		var objFactors = m_objThis.sets.factors(objParameters_a);
		var arrDivisors = [numberOf(1)];
		var arrNext = null;
		var objPower = null;
		var intI = 0;
		var intJ = 0;
		var intK = 0;

		for (intI = 0; intI < objFactors.shape()[0]; intI = intI + 1)
		{
			arrNext = [];
			objPower = numberOf(1);

			for (intJ = 0; intJ <= objFactors.cell([intI, 1]).toNumber(); intJ = intJ + 1)
			{
				for (intK = 0; intK < arrDivisors.length; intK = intK + 1)
				{
					arrNext.push(numberOf(arrDivisors[intK]).multiply(objPower).result());
				}

				objPower = numberOf(objPower).multiply(objFactors.cell([intI, 0])).result();
			}

			arrDivisors = arrNext;
		}

		return matrix(sorted(arrDivisors));
	};

	// the prime factorisation of n > 0 as rows [prime, exponent], ascending: { n }. Trial division by the sieve
	// primes (to 10^7), then the cofactor is accepted as prime if isPrime says so, else the set throws: beyond
	// what trial division reaches, this library does not guess
	this.sets.factors = function(objParameters_a)
	{
		var arrRows = [];
		var objN = numberOf(objParameters_a.n);
		var intP = 0;
		var intExponent = 0;
		var objSquare = null;

		if (objN.sign() <= 0)
		{
			throw new Error('JMatrix: factors needs n > 0');
		}

		for (intP = 2; intP <= g_intJNumberSieveLimit && !objN.equal(1); intP = intP + ((intP === 2) ? 1 : 2))
		{
			objSquare = numberOf(intP).multiply(intP).result();

			if (objSquare.compare(objN) > 0)
			{
				intP = g_intJNumberSieveLimit + 1;
			}
			else if (numberOf(intP).isPrime())
			{
				intExponent = 0;

				while (numberOf(objN).remainder(intP).result().isZero())
				{
					objN = numberOf(objN).divide(intP).result();
					intExponent = intExponent + 1;
				}

				if (intExponent > 0)
				{
					arrRows.push([numberOf(intP), numberOf(intExponent)]);
				}
				else
				{
					doNothing();
				}
			}
			else
			{
				doNothing();
			}
		}

		if (!objN.equal(1))
		{
			if (numberOf(objN).isPrime())
			{
				arrRows.push([numberOf(objN), numberOf(1)]);
			}
			else
			{
				throw new Error('JMatrix: a cofactor beyond trial division: ' + objN.toString());
			}
		}
		else
		{
			doNothing();
		}

		return matrix(arrRows);
	};

	// the Fibonacci numbers: { count }
	this.sets.fibonacci = function(objParameters_a)
	{
		var arrCells = [];
		var objA = numberOf(0);
		var objB = numberOf(1);
		var objT = null;
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objA));
			objT = numberOf(objA).add(objB).result();
			objA = objB;
			objB = objT;
		}

		return matrix(arrCells);
	};

	// a function of x sampled into scaled integers, exactly: { count, fn, scale, from, step, denominator, guard }.
	// x runs over (from + i * step) / denominator for i = 0..count-1 (from 0, step 1, denominator 1 unless given;
	// all integers, so pi / 8 is from = round(pi * 10^12), denominator = 8 * 10^12). fn is a name from
	// g_objJMatrixFunctions ('sin', 'cos', 'tan', 'exp', 'log', 'sqrt', 'pi') or a function(objX, objDenominator,
	// objScale, intGuard) -> JNumber; each cell is round(fn(x) * scale), computed in JNumber arithmetic with guard
	// extra digits (15 unless given) and rounded once, and the matrix carries scale. No doubles anywhere.
	this.sets.fill = function(objParameters_a)
	{
		var arrCells = [];
		var fnOf = (typeof objParameters_a.fn === 'function') ? objParameters_a.fn : ((typeof numberOf(0).functions[objParameters_a.fn] === 'function') ? function(objX_a, objDenominator_a, objScale_a, intGuard_a)
		{
			return numberOf(objX_a).functions[objParameters_a.fn](objDenominator_a, objScale_a, intGuard_a);
		} : null);
		var objScale = numberOf((objParameters_a.scale !== undefined) ? objParameters_a.scale : 1);
		var objFrom = numberOf((objParameters_a.from !== undefined) ? objParameters_a.from : 0);
		var objStep = numberOf((objParameters_a.step !== undefined) ? objParameters_a.step : 1);
		var objDenominator = numberOf((objParameters_a.denominator !== undefined) ? objParameters_a.denominator : 1);
		var intGuard = (objParameters_a.guard !== undefined) ? objParameters_a.guard : 15;
		var objX = numberOf(objFrom);
		var objResult = null;
		var intI = 0;

		if (typeof fnOf !== 'function')
		{
			throw new Error('JMatrix: fill needs a function or the name of one in g_objJMatrixFunctions');
		}

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(fnOf(numberOf(objX), objDenominator, objScale, intGuard)));
			objX = numberOf(objX).add(objStep).result();
		}

		objResult = matrix(arrCells);
		objResult.scale(objScale.toNumber());

		return objResult;
	};

	// a geometric progression: { from, ratio, count }
	this.sets.geometric = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(objParameters_a.from);
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objValue));
			objValue = numberOf(objValue).multiply(objParameters_a.ratio).result();
		}

		return matrix(arrCells);
	};

	this.sets.harmonicDenominators = function(objParameters_a)
	{
		return harmonic(objParameters_a.count, false);
	};

	// the numerators of the harmonic numbers H_1 .. H_count in lowest terms: { count }; the denominators are the
	// matching set 'harmonicDenominators'
	this.sets.harmonicNumerators = function(objParameters_a)
	{
		return harmonic(objParameters_a.count, true);
	};

	// the n x n identity, scaled if a scale is given: { n, scale }
	this.sets.identity = function(objParameters_a)
	{
		var intScale = (objParameters_a.scale !== undefined) ? objParameters_a.scale : 1;
		var objResult = m_objThis.sets.constant({ shape: [objParameters_a.n, objParameters_a.n], value: 0 });
		var intI = 0;

		for (intI = 0; intI < objParameters_a.n; intI = intI + 1)
		{
			objResult.set([intI, intI], intScale);
		}

		objResult.scale(intScale);

		return objResult;
	};

	// inverse primes of the paper, finitely: p_n + negP(N - n + 1) for n = 1..N, so the lowest prime meets the
	// farthest negative prime. { N }. Needs negativePrimes on the result, which it sets.
	this.sets.invP = function(objParameters_a)
	{
		var objP = m_objThis.sets.primes({ set: 'P', count: objParameters_a.N });
		var objNegP = m_objThis.sets.primes({ set: 'negP', count: objParameters_a.N }).walk('reverse', null);

		return objP.calculations.add(objNegP, null);
	};

	// the Lucas numbers: { count }
	this.sets.lucas = function(objParameters_a)
	{
		var arrCells = [];
		var objA = numberOf(2);
		var objB = numberOf(1);
		var objT = null;
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objA));
			objT = numberOf(objA).add(objB).result();
			objA = objB;
			objB = objT;
		}

		return matrix(arrCells);
	};

	// the Moebius function mu(1) .. mu(count): { count }
	this.sets.moebius = function(objParameters_a)
	{
		var arrCells = [];
		var objFactors = null;
		var blnSquarefree = true;
		var intI = 0;
		var intJ = 0;

		for (intI = 1; intI <= objParameters_a.count; intI = intI + 1)
		{
			objFactors = m_objThis.sets.factors({ n: intI });
			blnSquarefree = true;

			for (intJ = 0; intJ < objFactors.shape()[0]; intJ = intJ + 1)
			{
				blnSquarefree = blnSquarefree && objFactors.cell([intJ, 1]).equal(1);
			}

			arrCells.push(numberOf(blnSquarefree ? ((objFactors.shape()[0] % 2 === 0) ? 1 : -1) : 0));
		}

		return matrix(arrCells);
	};

	// the partition numbers p(0) .. p(count-1): { count }, by Euler's pentagonal recurrence
	this.sets.partitions = function(objParameters_a)
	{
		var arrP = [numberOf(1)];
		var objSum = null;
		var intN = 0;
		var intK = 0;
		var intG = 0;
		var intSign = 0;

		for (intN = 1; intN < objParameters_a.count; intN = intN + 1)
		{
			objSum = numberOf(0);
			intK = 1;
			intG = 1;

			while (intG <= intN)
			{
				intSign = (intK % 2 === 1) ? 1 : -1;
				objSum = numberOf(objSum).add(numberOf(arrP[intN - intG]).multiply(intSign)).result();
				intG = intK * (3 * intK + 1) / 2;

				if (intG <= intN)
				{
					objSum = numberOf(objSum).add(numberOf(arrP[intN - intG]).multiply(intSign)).result();
				}
				else
				{
					doNothing();
				}

				intK = intK + 1;
				intG = intK * (3 * intK - 1) / 2;
			}

			arrP.push(objSum);
		}

		return matrix(arrP.slice(0, objParameters_a.count));
	};

	// the Pell numbers: { count }
	this.sets.pell = function(objParameters_a)
	{
		var arrCells = [];
		var objA = numberOf(0);
		var objB = numberOf(1);
		var objT = null;
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objA));
			objT = numberOf(objB).multiply(2).add(objA).result();
			objA = objB;
			objB = objT;
		}

		return matrix(arrCells);
	};

	// p(x) for x = 0 .. count-1 in exact arithmetic: { coefficients: [c0, c1, ...], count }
	this.sets.polynomial = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = null;
		var intX = 0;
		var intI = 0;

		for (intX = 0; intX < objParameters_a.count; intX = intX + 1)
		{
			objValue = numberOf(0);

			for (intI = objParameters_a.coefficients.length - 1; intI >= 0; intI = intI - 1)
			{
				objValue = numberOf(objValue).multiply(intX).add(objParameters_a.coefficients[intI]).result();
			}

			arrCells.push(objValue);
		}

		return matrix(arrCells);
	};

	// powers of a base: { base, count } gives base^0 .. base^(count-1)
	this.sets.powers = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(1);
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(objValue));
			objValue = numberOf(objValue).multiply(objParameters_a.base).result();
		}

		return matrix(arrCells);
	};

	// the primes as an index set: { set: 'P' or 'negP', count } the first count members by ordinal, or
	// { set, upTo } every member whose magnitude is at most upTo. negP needs negativePrimes on, which the result
	// carries. Within JNumber's sieve.
	this.sets.primes = function(objParameters_a)
	{
		var arrCells = [];
		var strSet = (objParameters_a.set !== undefined) ? objParameters_a.set : 'P';
		var intSign = (strSet === 'negP') ? -1 : 1;
		var objResult = null;
		var objN = null;
		var intI = 0;

		if (strSet !== 'P' && strSet !== 'negP')
		{
			throw new Error('JMatrix: primes set must be P or negP');
		}

		if (objParameters_a.count !== undefined)
		{
			for (intI = 1; intI <= objParameters_a.count; intI = intI + 1)
			{
				arrCells.push(numberOf(0).mode({ negativePrimes: true }).nthPrime(intI * intSign));
			}
		}
		else if (objParameters_a.upTo !== undefined)
		{
			for (intI = 2; intI <= objParameters_a.upTo; intI = intI + 1)
			{
				objN = numberOf(intI);

				if (objN.isPrime())
				{
					arrCells.push(numberOf(intI * intSign));
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			throw new Error('JMatrix: primes needs count or upTo');
		}

		objResult = matrix(arrCells);
		objResult.mode({ negativePrimes: true });

		return objResult;
	};

	// the cartesian product of two 1-D matrices as rows [a, b], a outer: { a, b }; or with fn, a 1-D matrix of
	// fn(a, b) over the pairs
	this.sets.product = function(objParameters_a)
	{
		var arrA = objParameters_a.a.toArray(0);
		var arrB = objParameters_a.b.toArray(0);
		var arrRows = [];
		var intI = 0;
		var intJ = 0;

		for (intI = 0; intI < arrA.length; intI = intI + 1)
		{
			for (intJ = 0; intJ < arrB.length; intJ = intJ + 1)
			{
				if (objParameters_a.fn !== undefined)
				{
					arrRows.push(numberOf(objParameters_a.fn(numberOf(arrA[intI]), numberOf(arrB[intJ]))));
				}
				else
				{
					arrRows.push([numberOf(arrA[intI]), numberOf(arrB[intJ])]);
				}
			}
		}

		return matrix(arrRows);
	};

	// the primitive Pythagorean triples with hypotenuse at most upTo, as rows [a, b, c] with a < b, ascending by
	// c then a: { upTo }, by Euclid's formula
	this.sets.pythagorean = function(objParameters_a)
	{
		var arrRows = [];
		var intM = 0;
		var intN = 0;
		var intA = 0;
		var intB = 0;
		var intC = 0;

		for (intM = 2; intM * intM <= objParameters_a.upTo; intM = intM + 1)
		{
			for (intN = 1; intN < intM; intN = intN + 1)
			{
				intC = intM * intM + intN * intN;

				if (intC <= objParameters_a.upTo && (intM - intN) % 2 === 1 && numberOf(intM).gcd(intN).equal(1))
				{
					intA = intM * intM - intN * intN;
					intB = 2 * intM * intN;
					arrRows.push([numberOf(Math.min(intA, intB)), numberOf(Math.max(intA, intB)), numberOf(intC)]);
				}
				else
				{
					doNothing();
				}
			}
		}

		arrRows.sort(function(arrX_a, arrY_a)
		{
			var intCompare = arrX_a[2].compare(arrY_a[2]);

			return (intCompare !== 0) ? intCompare : arrX_a[0].compare(arrY_a[0]);
		});

		return matrix(arrRows);
	};

	// count random values of the trits given, from the library's seeded generator: { count, trits }
	this.sets.random = function(objParameters_a)
	{
		var arrCells = [];
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(0).functions.random(objParameters_a.trits));
		}

		return matrix(arrCells);
	};

	// an arithmetic progression: { from, to, step } inclusive of to when it lands on it
	this.sets.range = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(objParameters_a.from);
		var objTo = numberOf(objParameters_a.to);
		var intStep = (objParameters_a.step !== undefined) ? objParameters_a.step : 1;
		var intDirection = (intStep > 0) ? 1 : -1;

		if (intStep === 0)
		{
			throw new Error('JMatrix: range step cannot be 0');
		}

		while (objValue.compare(objTo) * intDirection <= 0)
		{
			arrCells.push(numberOf(objValue));
			objValue = numberOf(objValue).add(intStep).result();
		}

		return matrix(arrCells);
	};

	// the semiprimes (a product of exactly two primes, equal allowed) up to a bound: { upTo }
	this.sets.semiprimes = function(objParameters_a)
	{
		var arrCells = [];
		var objFactors = null;
		var intI = 0;
		var intJ = 0;
		var intPrimes = 0;

		for (intI = 4; intI <= objParameters_a.upTo; intI = intI + 1)
		{
			objFactors = m_objThis.sets.factors({ n: intI });
			intPrimes = 0;

			for (intJ = 0; intJ < objFactors.shape()[0]; intJ = intJ + 1)
			{
				intPrimes = intPrimes + objFactors.cell([intJ, 1]).toNumber();
			}

			if (intPrimes === 2)
			{
				arrCells.push(numberOf(intI));
			}
			else
			{
				doNothing();
			}
		}

		return matrix(arrCells);
	};

	// the sum of divisors sigma(1) .. sigma(count): { count }
	this.sets.sigma = function(objParameters_a)
	{
		var arrCells = [];
		var intI = 0;

		for (intI = 1; intI <= objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(m_objThis.sets.divisors({ n: intI }).calculations.sum(null, null));
		}

		return matrix(arrCells);
	};

	// the squarefree numbers up to a bound: { upTo }
	this.sets.squarefree = function(objParameters_a)
	{
		var arrCells = [];
		var objMoebius = m_objThis.sets.moebius({ count: objParameters_a.upTo });
		var intI = 0;

		for (intI = 1; intI <= objParameters_a.upTo; intI = intI + 1)
		{
			if (!objMoebius.cell([intI - 1]).isZero())
			{
				arrCells.push(numberOf(intI));
			}
			else
			{
				doNothing();
			}
		}

		return matrix(arrCells);
	};

	// the squares: { count } gives 0^2 .. (count-1)^2
	this.sets.squares = function(objParameters_a)
	{
		var arrCells = [];
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			arrCells.push(numberOf(intI).multiply(intI).result());
		}

		return matrix(arrCells);
	};

	// Euler's totient phi(1) .. phi(count): { count }
	this.sets.totients = function(objParameters_a)
	{
		var arrCells = [];
		var objFactors = null;
		var objPhi = null;
		var intI = 0;
		var intJ = 0;

		for (intI = 1; intI <= objParameters_a.count; intI = intI + 1)
		{
			objFactors = m_objThis.sets.factors({ n: intI });
			objPhi = numberOf(intI);

			for (intJ = 0; intJ < objFactors.shape()[0]; intJ = intJ + 1)
			{
				objPhi = numberOf(objPhi).divide(objFactors.cell([intJ, 0])).multiply(numberOf(objFactors.cell([intJ, 0])).subtract(1)).result();
			}

			arrCells.push(objPhi);
		}

		return matrix(arrCells);
	};

	// the triangular numbers: { count }
	this.sets.triangular = function(objParameters_a)
	{
		var arrCells = [];
		var objValue = numberOf(0);
		var intI = 0;

		for (intI = 0; intI < objParameters_a.count; intI = intI + 1)
		{
			objValue = numberOf(objValue).add(intI).result();
			arrCells.push(numberOf(objValue));
		}

		return matrix(arrCells);
	};

	// the trits of n, most significant first, as -1, 0, 1: { n }
	this.sets.trits = function(objParameters_a)
	{
		var strTrits = numberOf(objParameters_a.n).result(g_objJNumberForm.trits);
		var arrCells = [];
		var intI = 0;

		for (intI = 0; intI < strTrits.length; intI = intI + 1)
		{
			if (strTrits.charAt(intI) === '+' || strTrits.charAt(intI) === '-' || strTrits.charAt(intI) === '0')
			{
				arrCells.push(numberOf((strTrits.charAt(intI) === '+') ? 1 : ((strTrits.charAt(intI) === '-') ? -1 : 0)));
			}
			else
			{
				doNothing();
			}
		}

		return matrix(arrCells);
	};

	// the shape as an array, null for a map. With an argument, sets it (null makes a map); present cells
	// outside a new shape are an error.
	this.shape = function(arrShape_a)
	{
		var varResult = (m_arrShape === null) ? null : m_arrShape.slice(0);
		var arrKeys = null;
		var intI = 0;

		if (arrShape_a !== undefined)
		{
			m_arrShape = (arrShape_a === null) ? null : arrShape_a.slice(0);
			arrKeys = m_objThis.keys();

			for (intI = 0; intI < arrKeys.length; intI = intI + 1)
			{
				if (!inShape(arrKeys[intI]))
				{
					throw new Error('JMatrix: cell ' + indexKey(arrKeys[intI]) + ' outside the shape');
				}
				else
				{
					doNothing();
				}
			}

			varResult = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	// the cells as nested arrays by shape (a map gives an object keyed 'i,j'), each cell as result(form)
	// of its JNumber, the form a g_objJNumberForm value or name; the form 'scaled' prints a scaled cell as a
	// decimal fraction
	// where the last calculate() aborted: { arrIndices: the cell being computed (null when not inside an each),
	// objNode: the JNumber record of the node }, or null. With an argument, sets it. For JMatrix's own use.
	this.stoppedAt = function(objStoppedAt_a)
	{
		var varResult = m_objStoppedAt;

		if (objStoppedAt_a !== undefined)
		{
			m_objStoppedAt = objStoppedAt_a;
			varResult = m_objThis;
		}
		else
		{
			doNothing();
		}

		return varResult;
	};

	this.toArray = function(varForm_a)
	{
		var varResult = null;
		var arrKeys = m_objThis.keys();
		var intI = 0;

		requireSettled('toArray');

		if (typeof varForm_a === 'string' && varForm_a !== 'scaled')
		{
			if (!g_objJNumberForm.hasOwnProperty(varForm_a))
			{
				throw new Error('JMatrix: unknown form ' + varForm_a);
			}

			varForm_a = g_objJNumberForm[varForm_a];
		}
		else
		{
			doNothing();
		}

		function cellOut(objCell_a)
		{
			var varOut = null;
			var strDigits = '';
			var strWhole = '';
			var strFraction = '';
			var intWidth = String(m_intScale).length - 1;
			var blnNegative = false;

			if (varForm_a === 'scaled')
			{
				if (objCell_a.isUndefined())
				{
					varOut = objCell_a.toString();
				}
				else if (m_intScale === 1)
				{
					varOut = objCell_a.toString();
				}
				else
				{
					if (String(m_intScale) !== '1' + new Array(intWidth + 1).join('0'))
					{
						throw new Error('JMatrix: scaled output needs a power-of-ten scale');
					}

					blnNegative = objCell_a.sign() < 0;
					strDigits = numberOf(objCell_a).abs().toString();

					while (strDigits.length <= intWidth)
					{
						strDigits = '0' + strDigits;
					}

					strWhole = strDigits.substring(0, strDigits.length - intWidth);
					strFraction = strDigits.substring(strDigits.length - intWidth);

					while (strFraction.length > 0 && strFraction.charAt(strFraction.length - 1) === '0')
					{
						strFraction = strFraction.substring(0, strFraction.length - 1);
					}

					varOut = (blnNegative ? '-' : '') + strWhole + (strFraction === '' ? '' : '.' + strFraction);
				}
			}
			else
			{
				varOut = objCell_a.result(varForm_a);
			}

			return varOut;
		}

		function build(arrPrefix_a)
		{
			var arrOut = [];
			var intJ = 0;

			if (arrPrefix_a.length === m_arrShape.length)
			{
				arrOut = cellOut(m_objThis.cell(arrPrefix_a));
			}
			else
			{
				for (intJ = 0; intJ < m_arrShape[arrPrefix_a.length]; intJ = intJ + 1)
				{
					arrOut.push(build(arrPrefix_a.concat([intJ])));
				}
			}

			return arrOut;
		}

		if (m_arrShape === null)
		{
			varResult = {};

			for (intI = 0; intI < arrKeys.length; intI = intI + 1)
			{
				varResult[indexKey(arrKeys[intI])] = cellOut(m_objCells[indexKey(arrKeys[intI])]);
			}
		}
		else
		{
			varResult = build([]);
		}

		return varResult;
	};

	this.toString = function()
	{
		requireSettled('toString');

		return (m_strPointers === 'tree') ? treeToString() : JSON.stringify(m_objThis.toArray('scaled'));
	};

	// how many values have been added, marks included, as a JNumber
	this.total = function()
	{
		requireTree('total');

		return numberOf(m_objTotal);
	};

	// the traversals by name, each (objParameters_a) returning the index tuples it visits; extend by assignment
	this.traversals = {};

	// every cell of the shape, row-major
	this.traversals.all = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var arrResult = [];

		function walk(arrPrefix_a)
		{
			var intJ = 0;

			if (arrPrefix_a.length === arrShape.length)
			{
				arrResult.push(arrPrefix_a);
			}
			else
			{
				for (intJ = 0; intJ < arrShape[arrPrefix_a.length]; intJ = intJ + 1)
				{
					walk(arrPrefix_a.concat([intJ]));
				}
			}
		}

		if (arrShape === null)
		{
			arrResult = m_objThis.keys();
		}
		else
		{
			walk([]);
		}

		return arrResult;
	};

	// column j of a 2-D matrix: { column: j }
	this.traversals.column = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();

		return m_objThis.traverse('line', { origin: [0, objParameters_a.column], direction: [1, 0], count: arrShape[0] });
	};

	// the main diagonal of a square 2-D matrix
	this.traversals.diagonal = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();

		return m_objThis.traverse('line', { origin: [0, 0], direction: [1, 1], count: Math.min(arrShape[0], arrShape[1]) });
	};

	// every nth cell of a 1-D matrix from an offset: { n, offset }
	this.traversals.everyNth = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var intOffset = (objParameters_a.offset !== undefined) ? objParameters_a.offset : 0;

		if (arrShape === null || arrShape.length !== 1)
		{
			throw new Error('JMatrix: everyNth needs a 1-D matrix');
		}

		return m_objThis.traverse('line', { origin: [intOffset], direction: [objParameters_a.n], count: Math.floor((arrShape[0] - 1 - intOffset) / objParameters_a.n) + 1 });
	};

	// origin + k * direction for k = 0 .. count - 1, in any number of dimensions: { origin, direction, count, wrap }.
	// Leaving the shape is an error unless wrap is true, when each index wraps modulo its extent.
	this.traversals.line = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();
		var arrResult = [];
		var arrIndex = null;
		var intK = 0;
		var intD = 0;
		var blnWrap = objParameters_a.wrap === true;

		if (arrShape === null)
		{
			throw new Error('JMatrix: a line needs a shape');
		}

		if (objParameters_a.origin.length !== arrShape.length || objParameters_a.direction.length !== arrShape.length)
		{
			throw new Error('JMatrix: origin and direction must have one entry per dimension');
		}

		for (intK = 0; intK < objParameters_a.count; intK = intK + 1)
		{
			arrIndex = [];

			for (intD = 0; intD < arrShape.length; intD = intD + 1)
			{
				arrIndex.push(objParameters_a.origin[intD] + intK * objParameters_a.direction[intD]);

				if (arrIndex[intD] < 0 || arrIndex[intD] >= arrShape[intD])
				{
					if (blnWrap)
					{
						arrIndex[intD] = ((arrIndex[intD] % arrShape[intD]) + arrShape[intD]) % arrShape[intD];
					}
					else
					{
						throw new Error('JMatrix: line leaves the shape at step ' + intK);
					}
				}
				else
				{
					doNothing();
				}
			}

			arrResult.push(arrIndex);
		}

		return arrResult;
	};

	// a 1-D matrix from its far end: counting from infinity, finitely
	this.traversals.reverse = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();

		if (arrShape === null || arrShape.length !== 1)
		{
			throw new Error('JMatrix: reverse needs a 1-D matrix');
		}

		return m_objThis.traverse('line', { origin: [arrShape[0] - 1], direction: [-1], count: arrShape[0] });
	};

	// row i of a 2-D matrix: { row: i }
	this.traversals.row = function(objParameters_a)
	{
		var arrShape = m_objThis.shape();

		return m_objThis.traverse('line', { origin: [objParameters_a.row, 0], direction: [0, 1], count: arrShape[1] });
	};

	// the cells of a 1-D matrix in a random order (a Fisher-Yates shuffle on the library's seeded generator)
	this.traversals.shuffle = function(objParameters_a)
	{
		var arrIndices = m_objThis.traverse('all', null);
		var arrSwap = null;
		var intI = 0;
		var intJ = 0;

		for (intI = arrIndices.length - 1; intI > 0; intI = intI - 1)
		{
			intJ = Math.floor(Math.random() * (intI + 1));
			arrSwap = arrIndices[intI];
			arrIndices[intI] = arrIndices[intJ];
			arrIndices[intJ] = arrSwap;
		}

		return arrIndices;
	};

	// the index tuples a registered traversal visits
	/** @param {string} strName_a @param {Object} objParameters_a @param {Function=} fnAfter_a */
	this.traverse = function(strName_a, objParameters_a, fnAfter_a)
	{
		if (!m_objThis.traversals.hasOwnProperty(strName_a))
		{
			throw new Error('JMatrix: no traversal named ' + strName_a);
		}

		return after('traverse ' + strName_a, m_objThis.traversals[strName_a](objParameters_a), fnAfter_a);
	};

	// the tree of what follows a sequence of values, or null when the sequence has not been seen; an empty
	// sequence is this tree
	this.under = function(arrContext_a)
	{
		requireTree('under');

		var objTree = m_objThis;
		var objNode = null;
		var intI = 0;

		for (intI = 0; intI < arrContext_a.length && objTree !== null; intI = intI + 1)
		{
			objNode = objTree.node(numberOf(arrContext_a[intI]));
			objTree = (objNode === null) ? null : objNode.objNext;
		}

		return objTree;
	};

	// the cells a traversal visits, as a 1-D JMatrix in visiting order
	/** @param {string} strName_a @param {Object} objParameters_a @param {Function=} fnAfter_a */

	// runs a proof program on the machine this matrix was made with: with no name the matrix's own proof, with a
	// calculation's name that calculation's axioms on this matrix and the argument. { blnVerified, intEntry, strReason }
	this.verify = function(strName_a, varArgument_a, objParameters_a)
	{
		if (m_objMachine === null)
		{
			throw new Error('JMatrix: verify needs a machine; give one to the constructor or the factory');
		}

		return m_objMachine.verify(m_objThis.proof(strName_a, varArgument_a, objParameters_a));
	};

	this.walk = function(strName_a, objParameters_a, fnAfter_a)
	{
		var arrIndices = m_objThis.traverse(strName_a, objParameters_a);
		var objResult = matrix();
		var intI = 0;

		objResult.shape([arrIndices.length]);
		objResult.mode(m_objMode);
		objResult.scale(m_intScale);
		objResult.absence(m_strAbsence);

		for (intI = 0; intI < arrIndices.length; intI = intI + 1)
		{
			objResult.set([intI], m_objThis.cell(arrIndices[intI]));
		}

		return after('walk ' + strName_a, objResult, fnAfter_a);
	};


	if (varSource_a instanceof Array || varSource_a instanceof JMatrix)
	{
		m_varInitial = varSource_a;
		m_objMachine = (objMachine_a === undefined || objMachine_a === null) ? null : objMachine_a;
	}
	else if (varSource_a !== undefined && varSource_a !== null)
	{
		m_objMachine = varSource_a;
	}
	else
	{
		m_objMachine = (objMachine_a === undefined || objMachine_a === null) ? null : objMachine_a;
	}

	if (m_varInitial !== undefined)
	{
		m_objThis.load(m_varInitial);
	}
	else
	{
		doNothing();
	}

}
