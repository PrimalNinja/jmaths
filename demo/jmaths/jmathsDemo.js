// JMaths demo: every section runs the libraries in the browser and shows the result through the suite's own
// components - listRenderer for tables, textEditor for long text. The page binds only to ge- classes.
// Copyright Cyborg Unicorn Pty Ltd

// the shell API the components expect: element(scope, selector) looks a selector up within a scope (a form, or
// here the page root); element(selector) alone looks it up in the document, which is how the components ask
// for their own form by id
var g_objAPI = {
	element: function(strScope_a, strClass_a)
	{
		var objResult = (strClass_a === undefined) ? $(strScope_a) : $(strClass_a, strScope_a);

		return objResult;
	}
};

var g_objEditors = {};		// textEditor instances by ge- class
var g_objTables = {};
var g_strPageScope = '.ge-page';		// the page root every lookup is scoped to, as a form's lookups are scoped to the form
var g_objLimits = {};		// per limits note: input class -> the line explaining its clamp, while it is clamped		// listRenderer instances by ge- class
var g_arrProofProgram = null;	// the last proof program written, for the tamper button
var g_objMachine = null;	// the page's one JControl: every number and matrix the page makes is given it, so verify() runs there

function ControlGcd_onClick(objThis_a, objElement_a, objEvent_a)
{
	var objMachine = g_objMachine;
	var objProgram = objMachine.assemble(gcdProgram());
	var objState = null;
	var arrRows = [];
	var arrDisassembled = objMachine.disassemble(objProgram);
	var intI = 0;
	var intStart = 0;

	objMachine.reset();
	objMachine.program(objProgram);
	objMachine.memory().set([0], readText('.ge-control-a'));
	objMachine.memory().set([1], readText('.ge-control-b'));
	intStart = new Date().getTime();
	objState = objMachine.run(100000);
	table('.ge-control-table', ['what', 'value'], [
		['gcd by repeated remainder, in the machine', objMachine.memory().cell([0]).toString()],
		['gcd by JNumber for comparison', new JNumber(readText('.ge-control-a')).gcd(readText('.ge-control-b')).toString()],
		['machine state', objState.strState],
		['steps', String(objState.intSteps)],
		['time', (new Date().getTime() - intStart) + ' ms'],
		['the program proves entry by entry', String(objMachine.verify(objMachine.proof()).blnVerified)]
	]);

	for (intI = 0; intI < arrDisassembled.length; intI = intI + 1)
	{
		arrRows.push([String(intI), arrDisassembled[intI][0], arrDisassembled[intI][1], String(arrDisassembled[intI][2])]);
	}

	table('.ge-control-program', ['entry', 'operation', 'mode', 'operand'], arrRows);
	editor('.ge-control-grid', 'run the sudoku solver to see a grid here');
}

function ControlSolve_onClick(objThis_a, objElement_a, objEvent_a)
{
	var strGrid = keepChars(readText('.ge-control-sudoku'), '0123456789.');
	var objResult = null;
	var intStart = new Date().getTime();
	var intEmpty = 0;
	var intI = 0;

	if (strGrid.length !== 81)
	{
		editor('.ge-control-grid', 'the grid needs 81 digits; it has ' + strGrid.length);
	}
	else
	{
		for (intI = 0; intI < 81; intI = intI + 1)
		{
			intEmpty = intEmpty + ((strGrid.charAt(intI) === '0' || strGrid.charAt(intI) === '.') ? 1 : 0);
		}

		if (intEmpty > 40)
		{
			editor('.ge-control-grid', intEmpty + ' empties: the machine runs at about 130,000 steps a second and a hard puzzle is millions of steps. Leave at most 40 empty for a browser demo (the classic 51-empty puzzle takes about a minute in Node).');
		}
		else
		{
			objResult = sudokuSolve(sudokuFromString(strGrid), 3000000, g_objMachine);
			table('.ge-control-sudoku-table', ['what', 'value'], [
				['empties', String(intEmpty)],
				['solved', String(objResult.blnSolved)],
				['machine state', objResult.strState],
				['steps', String(objResult.intSteps)],
				['time', (new Date().getTime() - intStart) + ' ms']
			]);
			editor('.ge-control-grid', sudokuToString(objResult.arrGrid));
		}
	}
}

function doNothingDemo()
{
}

// a textEditor in read-only textarea mode holding text; made once per element, then setValue
function editor(strClass_a, strText_a)
{
	var objElement = g_objAPI.element(g_strPageScope, strClass_a);
	var intRows = Math.max(3, Math.min(18, strText_a.split('\n').length + 1));

	if (!g_objEditors.hasOwnProperty(strClass_a))
	{
		objElement.attr('id', strClass_a.replace('.', ''));
		g_objEditors[strClass_a] = new textEditor(g_objAPI, strClass_a.replace('.', ''), {
			mode: 'TEXTAREA',
			rows: intRows,
			readonly: true,
			initialvalue: strText_a,
			showstatus: false,
			allowload: false,
			allowsave: false
		});
	}
	else
	{
		g_objEditors[strClass_a].setValue(strText_a);
	}
}

function EnginePlaus_onClick(objThis_a, objElement_a, objEvent_a)
{
	var arrStances = readRows('.ge-engine-stances');
	var arrMasses = readList('.ge-engine-masses');
	var objPlaus = null;
	var arrRows = [];
	var intI = 0;

	objPlaus = new JMatrix(arrStances).calculate('plausibility', new JMatrix(arrMasses).scale(1000)).result();

	for (intI = 0; intI < objPlaus.shape()[0]; intI = intI + 1)
	{
		arrRows.push(['H' + (intI + 1), objPlaus.cell([intI, 0]).toString(), objPlaus.cell([intI, 1]).toString(), objPlaus.cell([intI, 2]).toString()]);
	}

	table('.ge-engine-plaus-table', ['hypothesis', 'belief S/T', 'plausibility 1 - C/T', 'point (S + N/2)/T'], arrRows);
}

function EngineRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var arrGroups = readRows('.ge-engine-groups');
	var objRoll = null;
	var arrRows = [];
	var arrPriors = [];
	var intI = 0;

	for (intI = 0; intI < arrGroups.length; intI = intI + 1)
	{
		arrPriors.push(null);
	}

	objRoll = new JMatrix(arrGroups).calculate('probabilityRollup', null, { total: readText('.ge-engine-total'), k: Number(readText('.ge-engine-k')), priors: arrPriors }).result();

	for (intI = 0; intI < arrGroups.length; intI = intI + 1)
	{
		arrRows.push([String(intI), arrGroups[intI][0] + ' of ' + readText('.ge-engine-total'), String(arrGroups[intI][1]), objRoll.cell([intI, 0]).toString(), objRoll.cell([intI, 1]).toString(), objRoll.cell([intI, 2]).toString(), objRoll.cell([intI, 3]).toString()]);
	}

	table('.ge-engine-prob', ['group', 'value / total', 'rows n', 'share', 'estimate (k = ' + readText('.ge-engine-k') + ')', 'low', 'high'], arrRows);
}

// n! in a double, for the comparison column
function factorialDouble(intN_a)
{
	var dblResult = 1;
	var intI = 0;

	for (intI = 2; intI <= intN_a; intI = intI + 1)
	{
		dblResult = dblResult * intI;
	}

	return dblResult;
}

function FnRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var strName = g_objAPI.element(g_strPageScope, '.ge-fn-name').val();
	var intPlaces = readLimited('.ge-fn-places', '.ge-fn-limits', 1, 2000, 60, 'the series is linear in the places and the page would be held for a long time; the library itself has no limit');
	var strScale = '1' + new Array(intPlaces + 1).join('0');
	var objValue = null;
	var strValue = '';
	var dblDouble = 0;
	var intStart = new Date().getTime();
	var intMillis = 0;
	var strX = readText('.ge-fn-x');
	var strD = readText('.ge-fn-d');

	try
	{
		objValue = new JNumber((strName === 'pi') ? 1 : strX).functions[strName]((strName === 'pi') ? 1 : strD, strScale);
		intMillis = new Date().getTime() - intStart;
		strValue = placeDecimal(objValue.toString(), intPlaces);

		if (strName === 'pi')
		{
			dblDouble = Math.PI;
		}
		else
		{
			dblDouble = Math[strName](Number(strX) / Number(strD));
		}

		table('.ge-fn-table', ['what', 'value'], [
			['Math.' + strName + ' in a double', String(dblDouble)],
			['functions.' + strName + ' to ' + intPlaces + ' places, first 40', strValue.substring(0, 42)],
			['time', intMillis + ' ms'],
			['how it was done', 'series in integer arithmetic at 10^' + (intPlaces + 15) + ', range reduced first, rounded once']
		]);
		editor('.ge-fn-out', strValue);
	}
	catch (objError)
	{
		editor('.ge-fn-out', objError.message);
	}
}

// the gcd program of the JControl tests: a loop with a gate branch and a stack as the temporary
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

function InfRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var objMode = { infinitesimal: true, divideByZero: true };
	var objX = new JNumber(0).mode(objMode).value(readText('.ge-inf-x'));
	var objY = new JNumber(0).mode(objMode).value(readText('.ge-inf-y'));
	var arrRows = [];
	var strDivide = '';

	try
	{
		strDivide = new JNumber(objX).mode(objMode).divide(objY).result().toString();
	}
	catch (objError)
	{
		strDivide = 'throws: ' + objError.message;
	}

	arrRows.push(['x', objX.toString(), 'base ' + new JNumber(objX).mode(objMode).standardPart().toString()]);
	arrRows.push(['y', objY.toString(), 'base ' + new JNumber(objY).mode(objMode).standardPart().toString()]);
	arrRows.push(['x compared to 0', String(objX.compare(0)), '-1 below, 0 equal, 1 above: a nudge above zero is above zero']);
	arrRows.push(['x compared to y', String(objX.compare(objY)), 'nudges compare exactly']);
	arrRows.push(['x + y', new JNumber(objX).mode(objMode).add(objY).result().toString(), 'nudges add']);
	arrRows.push(['x - y', new JNumber(objX).mode(objMode).subtract(objY).result().toString(), 'a negative nudge count is written b.-.n']);
	arrRows.push(['x * y', new JNumber(objX).mode(objMode).multiply(objY).result().toString(), 'the tally product of the paper']);
	arrRows.push(['x / y', strDivide, 'a real over a pure infinitesimal is an infinite: no tier for it yet, so it throws; 0...a / 0...b takes the mark']);
	arrRows.push(['standardPart(x)', new JNumber(objX).mode(objMode).standardPart().toString(), 'the ordinary number back']);
	arrRows.push(['in a double', String(Number(new JNumber(objX).mode(objMode).standardPart().toString())) + ' and ' + String(Number(new JNumber(objY).mode(objMode).standardPart().toString())), 'the usual way has no way to tell them apart']);
	table('.ge-inf-table', ['expression', 'JMaths', 'note'], arrRows);
}

// the characters of the text that are in the allowed set, in order
function keepChars(strText_a, strAllowed_a)
{
	var strResult = '';
	var intI = 0;

	for (intI = 0; intI < strText_a.length; intI = intI + 1)
	{
		if (strAllowed_a.indexOf(strText_a.charAt(intI)) >= 0)
		{
			strResult = strResult + strText_a.charAt(intI);
		}
		else
		{
			doNothingDemo();
		}
	}

	return strResult;
}

// a 1-D matrix as a comma list
function listOf(objMatrix_a)
{
	return objMatrix_a.toArray(0).join(', ');
}

function MatrixAlgebra_onClick(objThis_a, objElement_a, objEvent_a)
{
	var objM = new JMatrix(readRows('.ge-matrix-rows'), g_objMachine);
	var objInverse = null;
	var arrRows = [];

	try
	{
		arrRows.push(['determinant (Bareiss, exact)', objM.calculate('determinant', null, null).result().toString()]);
		arrRows.push(['trace', objM.calculate('trace', null, null).result().toString()]);
		arrRows.push(['rank', objM.calculate('rank', null, null).result().toString()]);
		arrRows.push(['adjugate', objM.copy().calculate('adjugate', null, null).result().toString()]);

		if (!objM.calculate('determinant', null, null).result().isZero())
		{
			objInverse = objM.copy().calculate('inverse', null, null).result();
			arrRows.push(['inverse = adjugate / det', objInverse.toString() + ' / ' + objInverse.objDeterminant.toString()]);
			arrRows.push(['M x adjugate', objM.copy().calculate('multiply', objInverse, null).result().toString() + ' (det times the identity)']);
		}
		else
		{
			arrRows.push(['inverse', 'singular: none, and the library throws rather than invent one']);
		}

		arrRows.push(['M squared', objM.copy().calculate('power', null, { n: 2 }).result().toString()]);
		arrRows.push(['proved cell by cell', String(objM.verify().blnVerified)]);
	}
	catch (objError)
	{
		arrRows.push(['error', objError.message]);
	}

	table('.ge-matrix-algebra-table', ['what', 'value'], arrRows);
}

function MatrixRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var intSteps = readLimited('.ge-matrix-steps', '.ge-matrix-limits', 1, 2000, 200, 'each step is an exact matrix multiply and the page would be held for a long time; the library itself has no limit');
	var intScale = readLimited('.ge-matrix-scale', '.ge-matrix-limits', 10, null, 1000, 'below 10 the truncation comparison has nothing to show');
	var objP = new JMatrix([[500, 300, 200], [100, 800, 100], [250, 250, 500]]).scale(intScale);
	var objState = new JMatrix([intScale, 0, 0]).scale(intScale);
	var arrFloat = [1, 0, 0];
	var arrTruncated = [intScale, 0, 0];
	var arrNext = null;
	var arrP = [[0.5, 0.3, 0.2], [0.1, 0.8, 0.1], [0.25, 0.25, 0.5]];
	var intI = 0;
	var intJ = 0;
	var intK = 0;
	var dblSum = 0;
	var intTruncatedSum = 0;

	if (intScale !== 1000)
	{
		objP = new JMatrix([[intScale / 2, intScale * 3 / 10, intScale / 5], [intScale / 10, intScale * 8 / 10, intScale / 10], [intScale / 4, intScale / 4, intScale / 2]]).scale(intScale);
	}
	else
	{
		doNothingDemo();
	}

	for (intI = 0; intI < intSteps; intI = intI + 1)
	{
		objState = objState.calculate('step', objP, null).result();
		arrNext = [0, 0, 0];

		for (intJ = 0; intJ < 3; intJ = intJ + 1)
		{
			for (intK = 0; intK < 3; intK = intK + 1)
			{
				arrNext[intJ] = arrNext[intJ] + arrFloat[intK] * arrP[intK][intJ];
			}
		}

		arrFloat = arrNext;
		arrNext = [0, 0, 0];

		for (intJ = 0; intJ < 3; intJ = intJ + 1)
		{
			for (intK = 0; intK < 3; intK = intK + 1)
			{
				arrNext[intJ] = arrNext[intJ] + arrTruncated[intK] * objP.cell([intK, intJ]).toNumber();
			}

			arrNext[intJ] = Math.floor(arrNext[intJ] / intScale);
		}

		arrTruncated = arrNext;
	}

	dblSum = arrFloat[0] + arrFloat[1] + arrFloat[2];
	intTruncatedSum = arrTruncated[0] + arrTruncated[1] + arrTruncated[2];
	table('.ge-matrix-table', ['method', 'state after ' + intSteps + ' steps', 'sum', 'note'], [
		['doubles', arrFloat.join(', '), String(dblSum), 'drift of ' + (dblSum - 1) + ' from 1'],
		['scaled integers, truncated each step', arrTruncated.join(', ') + ' / ' + intScale, intTruncatedSum + ' / ' + intScale, 'lost ' + (intScale - intTruncatedSum) + ' units of mass'],
		['JMatrix step', objState.toArray(0).join(', ') + ' / ' + intScale, objState.calculate('sum', null, null).result().toString() + ' / ' + intScale, 'exact: the lost units go back to the largest remainders'],
		['the chain proves node by node', '', String(new JMatrix([intScale, 0, 0], g_objMachine).scale(intScale).verify('step', objP, null).blnVerified), 'every row checked to sum to the scale']
	]);
}

// a boolean as yes / no
function noYes(blnValue_a)
{
	return blnValue_a ? 'yes' : 'no';
}

function NumbersRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var intN = readLimited('.ge-factorial-n', '.ge-numbers-limits', 0, 5000, 200, 'n! is n multiplies of a growing number and the page would be held for a long time; the library itself has no limit');
	var intE = readLimited('.ge-pow-exponent', '.ge-numbers-limits', 0, 20000, 500, 'the decimal printing of the result is quadratic in its length and the page would be held for a long time; the library itself has no limit');
	var strBase = readText('.ge-pow-base');
	var intStart = new Date().getTime();
	var objFactorial = new JNumber(intN).factorial();
	var intFactorialMillis = new Date().getTime() - intStart;
	var objPower = null;
	var intPowerMillis = 0;
	var strDecimal = '';

	intStart = new Date().getTime();
	objPower = new JNumber(strBase).pow(intE);
	intPowerMillis = new Date().getTime() - intStart;
	strDecimal = objPower.result(g_objJNumberForm.decimal);
	table('.ge-numbers-table', ['what', 'JMaths', 'a double would say'], [
		[intN + '!', objFactorial.digitCount(10) + ' digits, ' + objFactorial.tritLength() + ' trits, ' + intFactorialMillis + ' ms', (intN > 170) ? 'Infinity' : String(factorialDouble(intN))],
		[strBase + '^' + intE, strDecimal.length + ' digits, ' + intPowerMillis + ' ms', String(Math.pow(Number(strBase), intE))],
		[strBase + '^' + intE + ' is a square', noYes(objPower.isSquare()), ''],
		['trit sum of ' + strBase + '^' + intE, String(objPower.tritSum()), 'balanced-ternary weight']
	]);
	editor('.ge-numbers-factorial', objFactorial.toString());
	editor('.ge-numbers-forms', 'decimal: ' + strDecimal + '\n\nstandard form: ' + objPower.result(g_objJNumberForm.standard) + '\n\ntrits (most significant first): ' + objPower.result(g_objJNumberForm.trits));
}

function Page_onReady()
{
	g_objMachine = new JControl();

	g_objAPI.element(g_strPageScope, '.ge-numbers-run').on('click', NumbersRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-plan-run').on('click', PlanRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-poison-run').on('click', PoisonRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-inf-run').on('click', InfRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-primes-run').on('click', PrimesRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-fn-run').on('click', FnRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-matrix-run').on('click', MatrixRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-matrix-algebra').on('click', MatrixAlgebra_onClick);
	g_objAPI.element(g_strPageScope, '.ge-tree-run').on('click', TreeRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-engine-run').on('click', EngineRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-engine-plaus').on('click', EnginePlaus_onClick);
	g_objAPI.element(g_strPageScope, '.ge-control-gcd').on('click', ControlGcd_onClick);
	g_objAPI.element(g_strPageScope, '.ge-control-solve').on('click', ControlSolve_onClick);
	g_objAPI.element(g_strPageScope, '.ge-proof-run').on('click', ProofRun_onClick);
	g_objAPI.element(g_strPageScope, '.ge-proof-tamper').on('click', ProofTamper_onClick);

	NumbersRun_onClick(null, null, null);
	PlanRun_onClick(null, null, null);
	PoisonRun_onClick(null, null, null);
	InfRun_onClick(null, null, null);
	PrimesRun_onClick(null, null, null);
	FnRun_onClick(null, null, null);
	MatrixRun_onClick(null, null, null);
	MatrixAlgebra_onClick(null, null, null);
	TreeRun_onClick(null, null, null);
	EngineRun_onClick(null, null, null);
	EnginePlaus_onClick(null, null, null);
	ControlGcd_onClick(null, null, null);
	ProofRun_onClick(null, null, null);
}

// the decimal point placed in a scaled integer string at the given places
function placeDecimal(strValue_a, intPlaces_a)
{
	var strSign = '';
	var strDigits = strValue_a;

	if (strDigits.charAt(0) === '-')
	{
		strSign = '-';
		strDigits = strDigits.substring(1);
	}
	else
	{
		doNothingDemo();
	}

	while (strDigits.length <= intPlaces_a)
	{
		strDigits = '0' + strDigits;
	}

	return strSign + strDigits.substring(0, strDigits.length - intPlaces_a) + '.' + strDigits.substring(strDigits.length - intPlaces_a);
}

function PlanRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var intA = readLimited('.ge-plan-a', '.ge-plan-limits', 1, null, 100000, 'a number has at least one digit');
	var intB = readLimited('.ge-plan-b', '.ge-plan-limits', 1, null, 100000, 'a number has at least one digit');
	var intC = readLimited('.ge-plan-c', '.ge-plan-limits', 1, null, 1000, 'a number has at least one digit');
	var dblGuard = Number(readText('.ge-plan-guard')) || 1;
	var strA = '1' + new Array(intA).join('0');
	var strB = '1' + new Array(intB).join('0');
	var strC = '1' + new Array(intC).join('0');
	var objChain = new JNumber(strA).multiply(strB).multiply(new JNumber(strA).multiply(strB)).divide(strC);
	var objPlan = objChain.plan();
	var objGuard = objChain.guard(dblGuard);
	var arrRows = [];
	var intI = 0;

	for (intI = 0; intI < objPlan.arrSteps.length; intI = intI + 1)
	{
		arrRows.push([String(objPlan.arrSteps[intI].intStep), objPlan.arrSteps[intI].strOp, String(objPlan.arrSteps[intI].intTritsIn), String(objPlan.arrSteps[intI].intTritsOperand), String(objPlan.arrSteps[intI].intTritsOut), String(objPlan.arrSteps[intI].intWorkBytes), String(objPlan.arrSteps[intI].intBytes)]);
	}

	table('.ge-plan-table', ['step', 'operation', 'trits in', 'trits operand', 'trits out', 'working bytes', 'bytes at the step'], arrRows);
	g_objAPI.element(g_strPageScope, '.ge-plan-note').text('peak ' + objPlan.intPeakBytes + ' bytes (' + (objPlan.intPeakBytes / 1048576).toFixed(2) + ' MB) for ' + objPlan.arrSteps.length + ' steps; no digit was computed and no literal was parsed.\nguard(' + dblGuard + ' MB): ' + ((objGuard.intStoppedAt === undefined) ? 'passes, every step fits' : 'stops before step ' + objGuard.intStoppedAt + ', which would exceed the limit'));
}

function PoisonRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var strPolicy = g_objAPI.element(g_strPageScope, '.ge-poison-policy').val();
	var objMode = { divideByZero: true, onPoison: strPolicy, onGhost: strPolicy };
	var strA = readText('.ge-poison-a');
	var strB = readText('.ge-poison-b');
	var strC = readText('.ge-poison-c');
	var dblA = Number(strA);
	var dblB = Number(strB);
	var dblC = Number(strC);
	var arrRows = [];
	var arrMarks = [];
	var arrValues = ['5', '0', '#', "#'"];
	var arrOps = ['add', 'subtract', 'multiply', 'divide'];
	var arrRow = null;
	var strSymbol = '';
	var intI = 0;
	var intJ = 0;
	var intK = 0;

	arrRows.push(['JavaScript', String(dblA / dblB + dblC), String(dblA / dblB + dblC), 'Infinity or NaN, and it spreads']);
	arrRows.push(['JMaths, ' + strPolicy, runMarked(new JNumber(strA).mode(objMode).divide(strB).add(strC)), runMarked(new JNumber(strA).mode(objMode).divide(new JNumber(strB).upTack()).add(strC)), 'poison keeps its place; ghost adds like a zero']);
	arrRows.push(['the plan, sized as the best outcome', String(new JNumber(strA).mode(objMode).divide(strB).add(strC).plan().arrSteps.length) + ' steps', String(new JNumber(strA).mode(objMode).divide(new JNumber(strB).upTack()).add(strC).plan().arrSteps.length) + ' steps', 'plan knows nothing of poison']);
	table('.ge-poison-table', ['way', 'a / b + c', "a / new JNumber(b).upTack() + c", 'note'], arrRows);

	for (intI = 0; intI < arrOps.length; intI = intI + 1)
	{
		strSymbol = (arrOps[intI] === 'add') ? '+' : ((arrOps[intI] === 'subtract') ? '-' : ((arrOps[intI] === 'multiply') ? 'x' : '/'));

		for (intJ = 0; intJ < arrValues.length; intJ = intJ + 1)
		{
			arrRow = [arrValues[intJ] + ' ' + strSymbol + ' ...'];

			for (intK = 0; intK < arrValues.length; intK = intK + 1)
			{
				arrRow.push(runMarked(new JNumber(arrValues[intJ]).mode({ divideByZero: true })[arrOps[intI]](arrValues[intK])));
			}

			arrMarks.push(arrRow);
		}
	}

	table('.ge-poison-marks', ['left operand, operation', '5', '0', '# (poison)', "#' (ghost)"], arrMarks);
}

function PrimesRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var strN = readText('.ge-primes-n');
	var intK = readLimited('.ge-primes-k', '.ge-primes-limits', 4, null, 100, 'Goldbach starts at 4');
	var intN = readLimited('.ge-primes-N', '.ge-primes-limits', 1, 60, 8, 'the sets are listed in full in the table; the library builds any N within its sieve');
	var objPlain = new JNumber(strN);
	var objNeg = new JNumber(strN).mode({ negativePrimes: true });
	var objGoldbach = new JMatrix().sets.primes({ upTo: intK }).calculate('overlap', new JMatrix().sets.primes({ set: 'negP', upTo: intK }).calculate('shift', intK, null), null).result();
	var arrRows = [];

	arrRows.push(['isPrime(' + strN + ')', noYes(objPlain.isPrime()), noYes(objNeg.isPrime()), 'the sign is a direction, not a property']);
	arrRows.push(['factorCount(' + strN + ')', String(objPlain.factorCount()), String(objNeg.factorCount()), '1 and p, or +-1 and +-p']);
	arrRows.push(['nthPrime(-5)', 'no negative index', new JNumber(0).mode({ negativePrimes: true }).nthPrime(-5).toString(), 'the primes as an index set in both directions']);
	arrRows.push(['primeIndex(' + strN + ')', (objPlain.sign() > 0 && objPlain.isPrime()) ? objPlain.primeIndex().toString() : 'none', objNeg.isPrime() ? objNeg.primeIndex().toString() : 'none', '']);
	arrRows.push(['ways to write ' + intK + ' as p + q (ordered)', '', objGoldbach.toString(), 'overlap of P with negP + ' + intK]);
	table('.ge-primes-table', ['question', 'positive convention', 'negativePrimes on', 'note'], arrRows);
	table('.ge-primes-sets', ['set', 'members'], [
		['P, first ' + intN, listOf(new JMatrix().sets.primes({ set: 'P', count: intN }))],
		['negP, first ' + intN, listOf(new JMatrix().sets.primes({ set: 'negP', count: intN }))],
		['invP, N = ' + intN + ' (p_n + negP_(N-n+1))', listOf(new JMatrix().sets.invP({ N: intN }))],
		['p_n + negP_2n, first ' + intN, listOf(new JMatrix().sets.primes({ set: 'P', count: intN }).calculate('add', new JMatrix().sets.primes({ set: 'negP', count: 2 * intN }).walk('everyNth', { n: 2, offset: 1 }), null).result())],
		['prime gaps, first ' + intN, listOf(new JMatrix().sets.primes({ count: intN + 1 }).calculate('differences', null, null).result())]
	]);
}

function ProofRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var objMode = { divideByZero: g_objAPI.element(g_strPageScope, '.ge-proof-dz').prop('checked') };
	var objPlan = new JNumber(readText('.ge-proof-a'), g_objMachine).mode(objMode).add(readText('.ge-proof-b')).divide(new JNumber(readText('.ge-proof-c')).subtract(3)).multiply(new JNumber(7).subtract(1));
	var objMachine = g_objMachine;
	var arrProgram = objPlan.proof();
	var objVerdict = objPlan.verify();
	var objBad = new JMatrix([[500, 300, 300], [100, 800, 100], [250, 250, 500]]).scale(1000);
	var objState = new JMatrix([1000, 0, 0], g_objMachine).scale(1000);
	var arrMatrixProgram = objState.proof('step', objBad, null);
	var objMatrixVerdict = objState.verify('step', objBad, null);

	g_arrProofProgram = arrProgram;
	table('.ge-proof-table', ['entry', 'operation', 'mode', 'operand', 'comment'], proofRows(arrProgram, objVerdict));
	editor('.ge-proof-doc', objMachine.proofText(arrProgram) + '\n\nverify(): ' + JSON.stringify(objVerdict));
	table('.ge-proof-matrix', ['entry', 'operation', 'mode', 'operand', 'comment'], proofRows(arrMatrixProgram, objMatrixVerdict));
}

function ProofTamper_onClick(objThis_a, objElement_a, objEvent_a)
{
	var objMachine = g_objMachine;
	var arrEdited = [];
	var objVerdict = null;
	var intGrants = 0;
	var intI = 0;

	if (g_arrProofProgram === null)
	{
		ProofRun_onClick(null, null, null);
	}
	else
	{
		doNothingDemo();
	}

	for (intI = 0; intI < g_arrProofProgram.length; intI = intI + 1)
	{
		if (g_arrProofProgram[intI][0] === 'grant')
		{
			intGrants = intGrants + 1;
		}
		else
		{
			arrEdited.push(g_arrProofProgram[intI]);
		}
	}

	if (intGrants === 0)
	{
		// nothing was granted: the proof stands on literals and modes alone, so edit a literal to zero instead
		for (intI = 0; intI < arrEdited.length; intI = intI + 1)
		{
			if (arrEdited[intI][0] === 'claim' && intI > 2)
			{
				arrEdited[intI] = ['claim', 'immediate', 0, arrEdited[intI][3] + ' (edited to 0)'];
				intI = arrEdited.length;
			}
			else
			{
				doNothingDemo();
			}
		}
	}
	else
	{
		doNothingDemo();
	}

	objVerdict = objMachine.verify(arrEdited);
	table('.ge-proof-table', ['entry', 'operation', 'mode', 'operand', 'comment'], proofRows(arrEdited, objVerdict));
	editor('.ge-proof-doc', ((intGrants > 0) ? 'the program with its ' + intGrants + ' grant line' + ((intGrants === 1) ? '' : 's') + ' removed - the assumption the proof rested on, taken away:' : 'the program with a literal edited to 0:') + '\n\n' + objMachine.proofText(arrEdited) + '\n\nverify(): ' + JSON.stringify(objVerdict));
}

// the rows of a proof program as table rows, the verdict as the last row
function proofRows(arrProgram_a, objVerdict_a)
{
	var arrRows = [];
	var intI = 0;

	for (intI = 0; intI < arrProgram_a.length; intI = intI + 1)
	{
		arrRows.push([String(intI), String(arrProgram_a[intI][0]), String(arrProgram_a[intI][1]), String(arrProgram_a[intI][2]), (arrProgram_a[intI].length > 3) ? String(arrProgram_a[intI][3]) : '']);
	}

	arrRows.push(['', 'verify()', '', '', noYes(objVerdict_a.blnVerified) + ((objVerdict_a.blnVerified) ? '' : ': ' + objVerdict_a.strReason + ' at entry ' + objVerdict_a.intEntry)]);

	return arrRows;
}

// a number from an input, held between a minimum and a maximum (null for no maximum). A value outside
// the range is replaced in the input by the limit it hit and the reason is written to the section's limits
// note, so no clamp is silent; a value back in range removes its line. The limits are the demo page's, never
// the library's: the reasons say so.
function readLimited(strClass_a, strNoteClass_a, intMin_a, intMax_a, intDefault_a, strWhy_a)
{
	var strText = readText(strClass_a);
	var intValue = Number(strText);
	var intResult = 0;
	var strLine = '';
	var arrLines = [];
	var strKey = '';

	if (strText === '' || isNaN(intValue))
	{
		intResult = intDefault_a;
		strLine = strClass_a.replace('.ge-', '') + ': "' + strText + '" is not a number, ' + intDefault_a + ' used';
	}
	else if (intValue < intMin_a)
	{
		intResult = intMin_a;
		strLine = strClass_a.replace('.ge-', '') + ': ' + intValue + ' raised to the minimum ' + intMin_a + ' - ' + strWhy_a;
	}
	else if (intMax_a !== null && intValue > intMax_a)
	{
		intResult = intMax_a;
		strLine = strClass_a.replace('.ge-', '') + ': ' + intValue + ' cut to the page limit ' + intMax_a + ' - ' + strWhy_a;
	}
	else
	{
		intResult = intValue;
	}

	if (!g_objLimits.hasOwnProperty(strNoteClass_a))
	{
		g_objLimits[strNoteClass_a] = {};
	}
	else
	{
		doNothingDemo();
	}

	if (strLine !== '')
	{
		g_objAPI.element(g_strPageScope, strClass_a).val(String(intResult));
		g_objLimits[strNoteClass_a][strClass_a] = strLine;
	}
	else
	{
		delete g_objLimits[strNoteClass_a][strClass_a];
	}

	for (strKey in g_objLimits[strNoteClass_a])
	{
		if (g_objLimits[strNoteClass_a].hasOwnProperty(strKey))
		{
			arrLines.push(g_objLimits[strNoteClass_a][strKey]);
		}
		else
		{
			doNothingDemo();
		}
	}

	g_objAPI.element(g_strPageScope, strNoteClass_a).text(arrLines.join('\n'));

	return intResult;
}

// the comma list of a text input as numbers
function readList(strClass_a)
{
	var arrParts = readText(strClass_a).split(',');
	var arrResult = [];
	var intI = 0;

	for (intI = 0; intI < arrParts.length; intI = intI + 1)
	{
		if (stripSpaces(arrParts[intI]) !== '')
		{
			arrResult.push(stripSpaces(arrParts[intI]));
		}
		else
		{
			doNothingDemo();
		}
	}

	return arrResult;
}

// rows separated by ; and cells by , from a text input
function readRows(strClass_a)
{
	var arrParts = readText(strClass_a).split(';');
	var arrResult = [];
	var arrCells = null;
	var intI = 0;
	var intJ = 0;

	for (intI = 0; intI < arrParts.length; intI = intI + 1)
	{
		arrCells = arrParts[intI].split(',');
		arrResult.push([]);

		for (intJ = 0; intJ < arrCells.length; intJ = intJ + 1)
		{
			arrResult[intI].push(stripSpaces(arrCells[intJ]));
		}
	}

	return arrResult;
}

// the trimmed text of an input
// a whole number from 0 up to but not including intN_a, from Math.random()
function randomBelow(intN_a)
{
	return Math.floor(Math.random() * intN_a);
}

function readText(strClass_a)
{
	return trimText(String(g_objAPI.element(g_strPageScope, strClass_a).val()));
}

// a marked plan evaluated under its policy: the value, or where it stopped, or the abort
function runMarked(objPlan_a)
{
	var strResult = '';
	var objResult = null;

	try
	{
		objResult = objPlan_a.result();
		strResult = objResult.toString();

		if (objResult.stoppedAt() !== null)
		{
			strResult = strResult + ' (stopped at step ' + objResult.stoppedAt().intStep + ', ' + objResult.stoppedAt().strOp + ')';
		}
		else
		{
			doNothingDemo();
		}
	}
	catch (objError)
	{
		strResult = (objError.objJNumberAbort !== undefined) ? 'aborted at step ' + objError.objJNumberAbort.intStep + ' (' + objError.objJNumberAbort.strOp + ')' : 'throws: ' + objError.message;
	}

	return strResult;
}

// the text without any whitespace
function stripSpaces(strText_a)
{
	var strResult = '';
	var intI = 0;

	for (intI = 0; intI < strText_a.length; intI = intI + 1)
	{
		if (' \t\r\n'.indexOf(strText_a.charAt(intI)) < 0)
		{
			strResult = strResult + strText_a.charAt(intI);
		}
		else
		{
			doNothingDemo();
		}
	}

	return strResult;
}

// a listRenderer in EXPAND flow holding rows of strings; made once per element, then setData
function table(strClass_a, arrCaptions_a, arrRows_a)
{
	var objElement = g_objAPI.element(g_strPageScope, strClass_a);
	var arrFields = [{ code: 'ID', caption: 'ID', type: 'STRING', sortable: false, visible: false }];
	var arrData = [];
	var objData = null;
	var intI = 0;
	var intJ = 0;

	for (intI = 0; intI < arrCaptions_a.length; intI = intI + 1)
	{
		arrFields.push({ code: 'C' + intI, caption: arrCaptions_a[intI], type: 'STRING', sortable: false, visible: true });
	}

	for (intI = 0; intI < arrRows_a.length; intI = intI + 1)
	{
		arrData.push(['R' + intI]);

		for (intJ = 0; intJ < arrRows_a[intI].length; intJ = intJ + 1)
		{
			arrData[intI].push(String(arrRows_a[intI][intJ]));
		}
	}

	objData = { control: { offset: 0, limit: arrData.length, more: false, total: arrData.length }, operations: [], fields: arrFields, data: arrData };

	if (!g_objTables.hasOwnProperty(strClass_a))
	{
		objElement.attr('id', strClass_a.replace('.', ''));
		g_objTables[strClass_a] = new listRenderer(g_objAPI, strClass_a.replace('.', ''), {
			dataSource: 'demo',
			type: 'LIST',
			flow: 'EXPAND',
			readonly: true,
			allowsearch: false,
			initialData: objData
		});
		g_objTables[strClass_a].render();
	}
	else
	{
		g_objTables[strClass_a].setData(objData);
	}
}

function TreeRun_onClick(objThis_a, objElement_a, objEvent_a)
{
	var intThrows = readLimited('.ge-tree-throws', '.ge-tree-limits', 1, 5000, 300, 'every throw is an exact insertion and the reads walk the whole tree; the page would be held for a long time; the library itself has no limit');
	var intUnread = readLimited('.ge-tree-unread', '.ge-tree-limits', 0, 100, 10, 'a percentage');
	var intLevel = readLimited('.ge-tree-level', '.ge-tree-limits', 0, null, 2, 'level cuts count from 0');
	var intWidth = readLimited('.ge-tree-width', '.ge-tree-limits', 1, null, 25, 'a bucket has width');
	var objTree = new JMatrix(g_objMachine).pointers('tree');
	var objCaught = null;
	var objFaces = null;
	var objXTree = null;
	var arrFaceRows = [];
	var arrGridRows = [];
	var objGrid = null;
	var objLevel = null;
	var objBucket = null;
	var objProbability = null;
	var intI = 0;
	var intCaught = 0;
	var intFace = 0;
	var intX = 0;
	var intY = 0;
	var varFace = 0;
	var intRoll = 0;
	var intStart = new Date().getTime();

	for (intI = 0; intI < intThrows; intI = intI + 1)
	{
		// the bone is irregular: a catch 70% of the time, faces weighted 40 / 30 / 20 / 10, landings bunched near the centre
		intCaught = (randomBelow(100) < 70) ? 1 : 0;
		intRoll = randomBelow(100);
		intFace = (intRoll < 40) ? 1 : ((intRoll < 70) ? 2 : ((intRoll < 90) ? 3 : 4));
		varFace = (randomBelow(100) < intUnread) ? '#' : intFace;
		intX = 50 + randomBelow(31) + randomBelow(31) - 30;
		intY = 50 + randomBelow(31) + randomBelow(31) - 30;

		if (intCaught === 1)
		{
			objTree.add([1, varFace, intX, intY]);
		}
		else
		{
			objTree.add([0, varFace, intX, intY]);
		}
	}

	objCaught = objTree.read('probability', { from: 1, to: 1 });
	objFaces = objTree.read('next', { context: [1] });
	table('.ge-tree-summary', ['what', 'value'], [
		['throws', objTree.total().toString() + ' in ' + (new Date().getTime() - intStart) + ' ms'],
		['catch rate as an exact fraction [count, total, poison, ghost]', objCaught.toString()],
		['catch rate the usual way', (objCaught.cell([0]).toNumber() / objCaught.cell([1]).toNumber()).toFixed(4)],
		['entropy of the face given a catch, nats x 10^6 (over the read faces)', objTree.under([1]).read('entropy', { scale: 1000000 }).toString()],
		['the tree proves node by node', noYes(objTree.verify().blnVerified)]
	]);

	for (intI = 0; intI < objFaces.shape()[0]; intI = intI + 1)
	{
		arrFaceRows.push([objFaces.cell([intI, 0]).toString(), objFaces.cell([intI, 1]).toString()]);
	}

	objProbability = objTree.under([1]).read('probability', { from: 1, to: 1 });
	arrFaceRows.push(['P(face 1 | caught), lower bound', objProbability.cell([0]).toString() + ' / ' + objProbability.cell([1]).toString()]);
	arrFaceRows.push(['P(face 1 | caught), upper bound (unread faces could be 1)', new JNumber(objProbability.cell([0])).add(objProbability.cell([2])).add(objProbability.cell([3])).result().toString() + ' / ' + objProbability.cell([1]).toString()]);
	arrFaceRows.push(['the usual way, unread throws dropped', (objProbability.cell([0]).toNumber() / (objProbability.cell([1]).toNumber() - objProbability.cell([2]).toNumber() - objProbability.cell([3]).toNumber())).toFixed(4) + ' - a point, more certain than the data']);
	table('.ge-tree-faces', ['face (# unread)', 'count'], arrFaceRows);
	objXTree = objTree.under([1, 1]);

	if (objXTree !== null)
	{
		objGrid = objXTree.read('grid', { widths: [intWidth, intWidth] });

		for (intI = 0; intI < objGrid.shape()[0]; intI = intI + 1)
		{
			arrGridRows.push([objGrid.cell([intI, 0]).toString(), objGrid.cell([intI, 1]).toString(), objGrid.cell([intI, 2]).toString()]);
		}

		table('.ge-tree-grid', ['x from', 'y from', 'count'], arrGridRows);
		objLevel = objXTree.read('level', { n: intLevel });
		arrGridRows = [];

		for (intI = 0; intI < objLevel.shape()[0]; intI = intI + 1)
		{
			arrGridRows.push([objLevel.cell([intI, 0]).toString(), objLevel.cell([intI, 1]).toString(), objLevel.cell([intI, 2]).toString()]);
		}

		table('.ge-tree-level-table', ['from', 'to', 'count'], arrGridRows);
		objBucket = objXTree.read('bucket', { width: intWidth });
		arrGridRows = [];

		for (intI = 0; intI < objBucket.shape()[0]; intI = intI + 1)
		{
			arrGridRows.push([objBucket.cell([intI, 0]).toString(), objBucket.cell([intI, 1]).toString(), objBucket.cell([intI, 2]).toString()]);
		}


		table('.ge-tree-bucket', ['over', 'up to', 'count'], arrGridRows);
	}
	else
	{
		table('.ge-tree-grid', ['note'], [['no throw was caught on face 1']]);
	}
}
// the text without leading or trailing whitespace
function trimText(strText_a)
{
	var intStart = 0;
	var intEnd = strText_a.length;

	while (intStart < intEnd && ' \t\r\n'.indexOf(strText_a.charAt(intStart)) >= 0)
	{
		intStart = intStart + 1;
	}

	while (intEnd > intStart && ' \t\r\n'.indexOf(strText_a.charAt(intEnd - 1)) >= 0)
	{
		intEnd = intEnd - 1;
	}

	return strText_a.substring(intStart, intEnd);
}

$(document).ready(Page_onReady);
