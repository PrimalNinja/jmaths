// JControl regression test: GCD by Euclid (loops, the gate branch, a stack), a two-stack tape machine, call and
// return, substitution, indirection, the step budget, the three absence policies on an empty pop, the tritwise
// operations, masking a program, and adding an operation to the registry.
// Copyright Cyborg Unicorn Pty Ltd

var g_intPassed = 0;
var g_intFailed = 0;

function check(strName_a, strGot_a, strWant_a)
{
	if (strGot_a === strWant_a)
	{
		g_intPassed = g_intPassed + 1;
	}
	else
	{
		g_intFailed = g_intFailed + 1;
		console.log('FAIL ' + strName_a + ': got ' + strGot_a + ' want ' + strWant_a);
	}
}

function gcdProgram()
{
	return [
		['load', 'direct', 1],
		['gate', 'accumulator'],
		['multiply', 'immediate', 5],
		['jumpTo', 'accumulator'],
		['halt', 'immediate'],
		['load', 'direct', 0],
		['remainder', 'direct', 1],
		['push', 'immediate', 1],
		['load', 'direct', 1],
		['store', 'immediate', 0],
		['pop', 'immediate', 1],
		['store', 'immediate', 1],
		['jumpTo', 'immediate', 0]
	];
}

function doNothing()
{
}

// loads the library files as plain scripts into this process's global scope, as a browser would (the libraries
// have no module plumbing); the folder is the first command-line argument, else the repository root
function loadLibrary(arrFiles_a)
{
	var objFs = require('fs');
	var objPath = require('path');
	var objVm = require('vm');
	var strDir = (process.argv.length > 2) ? process.argv[2] : objPath.join(__dirname, '..', '..');
	var intI = 0;

	for (intI = 0; intI < arrFiles_a.length; intI = intI + 1)
	{
		objVm.runInThisContext(objFs.readFileSync(objPath.join(strDir, arrFiles_a[intI]), 'utf8'), { filename: arrFiles_a[intI] });
	}
}

function run()
{
	var objMachine = null;
	var objState = null;
	var objProgram = null;
	var intOrdinal = 0;

	// GCD
	objMachine = new JControl();
	objMachine.memory().set([0], 1071).set([1], 462);
	objState = objMachine.program(gcdProgram()).run(1000);
	check('gcd state', objState.strState, 'halted');
	check('gcd 1071 462', objMachine.memory().cell([0]).toString(), '21');
	objMachine = new JControl();
	objMachine.memory().set([0], '123456789012345678901234567890').set([1], '987654321098765432109876543210');
	objMachine.program(gcdProgram()).run(10000);
	check('gcd big', objMachine.memory().cell([0]).toString(), String(gcdBig(123456789012345678901234567890n, 987654321098765432109876543210n)));
	objMachine = new JControl();
	objMachine.memory().set([0], 17).set([1], 0);
	objMachine.program(gcdProgram()).run(100);
	check('gcd with b = 0 halts at once', objMachine.memory().cell([0]).toString() + ' ' + objMachine.describe().intSteps, '17 5');

	// the program is a matrix: assemble and disassemble round trip, and it can be masked
	objProgram = objMachine.assemble(gcdProgram());
	check('program shape', objProgram.shape().join('x'), '13x3');
	check('disassemble', JSON.stringify(objMachine.disassemble(objProgram)[6]), '["remainder","direct","1"]');
	objMachine = new JControl();
	objMachine.memory().set([0], 1071).set([1], 462);
	objMachine.program(objProgram).run(1000);
	check('gcd from the matrix', objMachine.memory().cell([0]).toString(), '21');

	// two-stack tape: left of the head on stack 1, the head and right of it on stack 2.
	// write 7, move right, write 8, move right, write 9, move left, move left: the head reads 7
	objMachine = new JControl().absence('zero');
	objMachine.program([
		['load', 'immediate', 7],
		['push', 'immediate', 1],
		['load', 'immediate', 8],
		['push', 'immediate', 1],
		['load', 'immediate', 9],
		['push', 'immediate', 1],
		['pop', 'immediate', 1],
		['push', 'immediate', 2],
		['pop', 'immediate', 1],
		['push', 'immediate', 2],
		['pop', 'immediate', 1],
		['halt', 'immediate']
	]).run(100);
	check('tape head reads 7', objMachine.accumulator().toString(), '7');
	check('tape right of head', objMachine.stack(2).toString(), '["9","8"]');
	check('tape left of head empty', objMachine.stack(1).toString(), '[]');

	// call and return
	objMachine = new JControl();
	objMachine.program([
		['load', 'immediate', 10],
		['call', 'immediate', 4],
		['store', 'immediate', 0],
		['halt', 'immediate'],
		['multiply', 'immediate', 3],
		['add', 'immediate', 1],
		['return', 'immediate']
	]).run(100);
	check('call and return', objMachine.memory().cell([0]).toString(), '31');

	// substitution: another control vector run in place
	objMachine = new JControl();
	intOrdinal = objMachine.programRegister([['multiply', 'immediate', 2], ['push', 'immediate', 1]]);
	objMachine.program([
		['load', 'immediate', 5],
		['substitute', 'immediate', intOrdinal],
		['substitute', 'immediate', intOrdinal],
		['halt', 'immediate']
	]).run(100);
	check('substitute twice', objMachine.accumulator().toString() + ' ' + objMachine.stack(1).toString(), '20 ["10","20"]');

	// indirection
	objMachine = new JControl();
	objMachine.memory().set([5], 7).set([7], 99);
	objMachine.program([['load', 'indirect', 5], ['halt', 'immediate']]).run(10);
	check('indirect load', objMachine.accumulator().toString(), '99');

	// budget
	objMachine = new JControl();
	objState = objMachine.program([['jumpTo', 'immediate', 0]]).run(50);
	check('budget stops a loop', objState.strState + ' ' + objState.intSteps, 'budget 50');

	// absence on an empty pop
	objMachine = new JControl();
	objState = objMachine.program([['pop', 'immediate', 3], ['load', 'immediate', 9]]).run(10);
	check('empty pop poisons', objState.strState + ' ' + objState.strAccumulator, 'poisoned #');
	objMachine = new JControl().absence('ghost');
	objState = objMachine.program([['pop', 'immediate', 3], ['load', 'immediate', 9]]).run(10);
	check('empty pop ghost skips', objState.strState + ' ' + objState.strAccumulator, 'ended 9');
	objMachine = new JControl().absence('zero');
	objState = objMachine.program([['pop', 'immediate', 3], ['halt', 'immediate']]).run(10);
	check('empty pop zero', objState.strState + ' ' + objState.strAccumulator, 'halted 0');

	// a # operand halts, a #' operand falls through
	objMachine = new JControl();
	objMachine.memory().set([0], '#');
	objState = objMachine.program([['jumpTo', 'direct', 0], ['load', 'immediate', 1]]).run(10);
	check('poison target halts', objState.strState, 'poisoned');
	objMachine = new JControl();
	objMachine.memory().set([0], "#'");
	objState = objMachine.program([['jumpTo', 'direct', 0], ['load', 'immediate', 1]]).run(10);
	check('ghost target falls through', objState.strState + ' ' + objState.strAccumulator, 'ended 1');

	// masking the program: a gate over the entries turns masked operands to #', and those entries step aside
	objProgram = objMachine.assemble([['load', 'immediate', 1], ['add', 'immediate', 10], ['add', 'immediate', 100]]);
	objProgram = new JMatrix([[1, 1, 1], [1, 1, 0], [1, 1, 1]]).calculate('gate', objProgram, null).result();
	objMachine = new JControl();
	objMachine.program(objProgram).run(10);
	check('masked entry skipped', objMachine.accumulator().toString(), '101');

	// tritwise
	objMachine = new JControl();
	objMachine.program([['load', 'immediate', 7], ['tritAnd', 'immediate', 5], ['push', 'immediate', 1], ['load', 'immediate', 7], ['tritXor', 'immediate', 5], ['push', 'immediate', 1], ['load', 'immediate', 5], ['shiftTrits', 'immediate', 3], ['push', 'immediate', 1], ['load', 'immediate', 7], ['tritNot', 'immediate'], ['push', 'immediate', 1], ['halt', 'immediate']]).run(100);
	check('tritwise', objMachine.stack(1).toString(), '["5","-6","135","-7"]');

	// a new operation: one assignment
	objMachine = new JControl();
	objMachine.operations.square = function(objOperand_a, intEntry_a)
	{
		objMachine.setAccumulator(new JNumber(objMachine.accumulator()).multiply(objMachine.accumulator()).result());
	};
	objMachine.program([['load', 'immediate', 12], ['square', 'immediate'], ['halt', 'immediate']]).run(10);
	check('custom operation', objMachine.accumulator().toString(), '144');
	check('another machine does not have it', (function() { var blnT = false; try { new JControl().program([['square', 'immediate']]); } catch (objError) { blnT = true; } return String(blnT); })(), 'true');
	check('plan lists entries', String(objMachine.plan().arrEntries.length), '3');

	// policies and the run callback
	objMachine = new JControl();
	objMachine.program(objMachine.assemble([['load', 'immediate', 5], ['divide', 'immediate', 0], ['add', 'immediate', 1], ['halt', 'immediate', 0]]));
	objState = objMachine.run(100);
	check('carry: the poison flows to the halt', objState.strState + ' ' + objState.strAccumulator + ' ' + objState.intSteps, 'halted # 4');
	objMachine = new JControl().mode({ onPoison: 'abort' });
	objMachine.program(objMachine.assemble([['load', 'immediate', 5], ['divide', 'immediate', 0], ['add', 'immediate', 1], ['halt', 'immediate', 0]]));
	objState = objMachine.run(100);
	check('abort: the run ends at the entry', objState.strState + ' ' + objState.intSteps + ' ' + objState.objStoppedAt.intEntry + ' ' + objState.objStoppedAt.strName + ' ' + objState.strAccumulator, 'aborted 2 1 divide 5');
	objMachine = new JControl().mode({ onPoison: 'stop' });
	objMachine.program(objMachine.assemble([['load', 'immediate', 5], ['divide', 'immediate', 0], ['add', 'immediate', 1], ['halt', 'immediate', 0]]));
	objState = objMachine.run(100);
	check('stop: each entry is its own tree, the run goes on', objState.strState + ' ' + objState.intSteps + ' ' + objMachine.accumulator().stoppedAt().strOp, 'halted 4 add');
	check('run callback sees every entry', (function()
	{
		var arrSeen = [];
		var objM = new JControl();
		objM.program(objMachine.assemble([['load', 'immediate', 5], ['add', 'immediate', 1], ['halt', 'immediate', 0]]));
		objM.run(100, function(objMachine_a, intEntry_a) { arrSeen.push(intEntry_a + ':' + objMachine_a.accumulator().toString()); });
		return arrSeen.join(' ');
	})(), '0:5 1:6 2:6');
	check('policy mode validated', (function() { var blnT = false; try { new JControl().mode({ onPoison: 'x' }); } catch (objError) { blnT = true; } return String(blnT); })(), 'true');

	// labels in the assembler
	objMachine = new JControl();
	objMachine.program(objMachine.assemble([['load', 'immediate', 1], ['jumpTo', 'immediate', 'end'], ['load', 'immediate', 2], 'end', ['halt', 'immediate']]));
	objState = objMachine.run(10);
	check('labels resolve to entries', objState.strAccumulator + ' ' + objState.intSteps, '1 3');
	check('a label defined twice throws', (function() { var blnT = false; try { objMachine.assemble(['a', ['halt', 'immediate'], 'a', ['halt', 'immediate']]); } catch (objError) { blnT = true; } return String(blnT); })(), 'true');

	// the sudoku solver: a control vector doing a depth-first search with backtracking (tools/sudoku)
	check('sudoku: 20 empties solved to the known grid', (function()
	{
		var strSolution = '534678912672195348198342567859761423426853791713924856961537284287419635345286179';
		var arrGrid = sudokuFromString(strSolution);
		var objResult = null;
		var intI = 0;

		for (intI = 61; intI < 81; intI = intI + 1)
		{
			arrGrid[intI] = 0;
		}

		objResult = sudokuSolve(arrGrid, 1000000, new JControl());

		return String(objResult.blnSolved) + ' ' + String(objResult.arrGrid.join('') === strSolution);
	})(), 'true true');
	check('sudoku: 30 empties gives a valid grid keeping the givens', (function()
	{
		var strSolution = '534678912672195348198342567859761423426853791713924856961537284287419635345286179';
		var arrGrid = sudokuFromString(strSolution);
		var objResult = null;
		var intI = 0;

		for (intI = 51; intI < 81; intI = intI + 1)
		{
			arrGrid[intI] = 0;
		}

		objResult = sudokuSolve(arrGrid, 2000000, new JControl());

		return String(objResult.blnSolved) + ' ' + String(sudokuValid(objResult.arrGrid, arrGrid));
	})(), 'true true');
	check('sudoku: no solution ends with the empty stack', (function()
	{
		var objResult = sudokuSolve(sudokuFromString('123456780000000009000000000000000000000000000000000000000000000000000000000000000'), 100000, new JControl());
		return String(objResult.blnSolved) + ' ' + objResult.strState + ' ' + objResult.arrGrid[8];
	})(), 'false halted 0');
	check('sudoku: the budget stops a run', sudokuSolve(sudokuFromString('530070000600195000098000060800060003400803001700020006060000280000419005000080079'), 5000, new JControl()).strState, 'budget');

	// proof(): the loaded program as a control vector of checks on each entry, run by a machine; verify(rows) on any
	objMachine = new JControl();
	objMachine.program(sudokuProgram());
	check('the sudoku program proves entry by entry', (objMachine.proof().length > 4 * objMachine.assemble(sudokuProgram()).shape()[0]) + ' ' + objMachine.verify(objMachine.proof()).blnVerified, 'true true');
	objMachine = new JControl();
	objMachine.program([['load', 'immediate', 1], ['jumpTo', 'immediate', 9]]);
	check('a jumpTo off the program fails at its entry', JSON.stringify(objMachine.verify(objMachine.proof())), '{"blnVerified":false,"intEntry":16,"strReason":"target 9 is outside the program"}');
	check('no program fails the first check', new JControl().verify(new JControl().proof()).strReason, 'check failed: 0 is not positive');
	objMachine = new JControl();
	objMachine.program([['load', 'immediate', 1], ['jumpTo', 'immediate', '#'], ['halt', 'immediate']]);
	check('a mark operand is allowed: it is the walker\'s halt', String(objMachine.verify(objMachine.proof()).blnVerified), 'true');
	check('verify takes rows with a comment column, proofText renders them', objMachine.verify([['load', 'immediate', 3, 'three'], ['checkPositive', 'immediate', 0, 'it is positive']]).blnVerified + ' ' + objMachine.proofText([['load', 'immediate', 3, 'three']]), 'true 0: load immediate 3    ; three');
	check('a failed check names its entry', JSON.stringify(objMachine.verify([['load', 'immediate', -3], ['checkPositive', 'immediate', 0]])), '{"blnVerified":false,"intEntry":1,"strReason":"check failed: -3 is not positive"}');
	check('an axiom step without its grant fails, with it passes', objMachine.verify([['proofMode', 'immediate', 0], ['claim', 'immediate', 6], ['store', 'immediate', 0], ['claim', 'immediate', 0], ['store', 'immediate', 1], ['load', 'direct', 0], ['axiomDivide', 'direct', 1]]).strReason + ' | ' + objMachine.verify([['proofMode', 'immediate', 0], ['claim', 'immediate', 6], ['store', 'immediate', 0], ['claim', 'immediate', 0], ['store', 'immediate', 1], ['load', 'direct', 0], ['grant', 'immediate', 2], ['axiomDivide', 'direct', 1]]).blnVerified, 'divide: divisor nonzero is not discharged | true');
	check('reset clears the state and keeps the program, so a used machine solves a grid', (function()
	{
		var objM = new JControl();
		var strGrid = '534678912672195348198342567859761423426853791713924856961537284287419635345286000';
		objM.program([['load', 'immediate', 5], ['store', 'immediate', 0], ['push', 'immediate', 1], ['halt', 'immediate']]).run(10);
		objM.reset();
		return objM.memory().count() + ' ' + objM.stack(1).count() + ' ' + objM.accumulator().toString() + ' ' + objM.run(10).strState + ' ' + sudokuSolve(sudokuFromString(strGrid), 1000000, objM).blnSolved;
	})(), '0 0 0 halted true');
	check('the machine\'s memory, stacks and accumulator carry the machine', (function()
	{
		var objM = new JControl();
		objM.program([['load', 'immediate', 5], ['push', 'immediate', 1], ['store', 'immediate', 0], ['halt', 'immediate']]).run(10);
		return objM.memory().cell([0]).verify().blnVerified + ' ' + objM.stack(1).verify().blnVerified + ' ' + objM.accumulator().verify().blnVerified;
	})(), 'true true true');
	check('haltedAt reports where and why the last run stopped', (function()
	{
		var objM = new JControl();
		objM.program([['load', 'immediate', 0], ['checkNonzero', 'immediate', 0]]).run(10);
		return objM.haltedAt().intEntry + ' ' + objM.haltedAt().strReason;
	})(), '1 check failed: 0 is not nonzero');

	console.log('passed ' + g_intPassed + ', failed ' + g_intFailed);
}

// a full grid is valid when every row, column and box holds 1..9 once, and the givens are unchanged
function sudokuValid(arrGrid_a, arrGivens_a)
{
	var blnResult = true;
	var intI = 0;
	var intJ = 0;
	var objSeen = null;
	var intCell = 0;

	for (intI = 0; intI < 81 && blnResult; intI = intI + 1)
	{
		if (arrGivens_a[intI] !== 0 && arrGrid_a[intI] !== arrGivens_a[intI])
		{
			blnResult = false;
		}
		else
		{
			doNothing();
		}
	}

	for (intI = 0; intI < 9 && blnResult; intI = intI + 1)
	{
		objSeen = { row: {}, column: {}, box: {} };

		for (intJ = 0; intJ < 9 && blnResult; intJ = intJ + 1)
		{
			intCell = arrGrid_a[intI * 9 + intJ];
			blnResult = blnResult && intCell >= 1 && intCell <= 9 && !objSeen.row.hasOwnProperty(intCell);
			objSeen.row[intCell] = true;
			intCell = arrGrid_a[intJ * 9 + intI];
			blnResult = blnResult && !objSeen.column.hasOwnProperty(intCell);
			objSeen.column[intCell] = true;
			intCell = arrGrid_a[Math.floor(intI / 3) * 27 + (intI % 3) * 3 + Math.floor(intJ / 3) * 9 + (intJ % 3)];
			blnResult = blnResult && !objSeen.box.hasOwnProperty(intCell);
			objSeen.box[intCell] = true;
		}
	}

	return blnResult;
}

function gcdBig(bigA_a, bigB_a)
{
	var bigA = bigA_a;
	var bigB = bigB_a;
	var bigT = 0n;

	while (bigB !== 0n)
	{
		bigT = bigA % bigB;
		bigA = bigB;
		bigB = bigT;
	}

	return bigA;
}

loadLibrary(['jnumber.js', 'jmatrix.js', 'jcontrol.js']);
loadLibrary(['tools/sudoku/sudoku.js']);
run();
