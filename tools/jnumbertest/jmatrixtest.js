// JMatrix regression test: products against BigInt, transforms against hand-worked points, the probability
// roll-ups against the float formulas of the engines' specification (within one unit of the scale), the
// absence policies, the gate mask, traversals, and extending both registries.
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

function threw(fnCall_a)
{
	var blnResult = false;

	try
	{
		fnCall_a();
	}
	catch (objError)
	{
		blnResult = true;
	}

	return String(blnResult);
}

function checkNear(strName_a, strGot_a, dblWant_a, intScale_a)
{
	var intGot = parseInt(strGot_a, 10);
	var intWant = Math.floor(dblWant_a * intScale_a);

	if (Math.abs(intGot - intWant) <= 1)
	{
		g_intPassed = g_intPassed + 1;
	}
	else
	{
		g_intFailed = g_intFailed + 1;
		console.log('FAIL ' + strName_a + ': got ' + intGot + ' want about ' + intWant);
	}
}

function randomMatrix(intRows_a, intCols_a)
{
	var arrResult = [];
	var intI = 0;
	var intJ = 0;

	for (intI = 0; intI < intRows_a; intI = intI + 1)
	{
		arrResult.push([]);

		for (intJ = 0; intJ < intCols_a; intJ = intJ + 1)
		{
			arrResult[intI].push(String(Math.floor(Math.random() * 2000000) - 1000000) + String(Math.floor(Math.random() * 1000000000)));
		}
	}

	return arrResult;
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
	var objMachine = new JControl();
	var objCustom = null;
	var arrA = null;
	var arrB = null;
	var objProduct = null;
	var objH = null;
	var objRoll = null;
	var objStance = null;
	var objMass = null;
	var objPlaus = null;
	var intI = 0;
	var intJ = 0;
	var intK = 0;
	var intScale = 1000000000;
	var bigSum = 0n;
	var dblShare = 0;
	var dblEstimate = 0;
	var dblMargin = 0;
	var dblT = 0;
	var dblS = 0;
	var dblC = 0;
	var dblN = 0;
	var blnThrew = false;

	// products against BigInt
	for (intK = 0; intK < 20; intK = intK + 1)
	{
		arrA = randomMatrix(3, 4);
		arrB = randomMatrix(4, 2);
		objProduct = new JMatrix(arrA).calculate('multiply', new JMatrix(arrB)).result();

		for (intI = 0; intI < 3; intI = intI + 1)
		{
			for (intJ = 0; intJ < 2; intJ = intJ + 1)
			{
				bigSum = 0n;
				bigSum = BigInt(arrA[intI][0]) * BigInt(arrB[0][intJ]) + BigInt(arrA[intI][1]) * BigInt(arrB[1][intJ]) + BigInt(arrA[intI][2]) * BigInt(arrB[2][intJ]) + BigInt(arrA[intI][3]) * BigInt(arrB[3][intJ]);
				check('product ' + intK + ' cell ' + intI + ',' + intJ, objProduct.cell([intI, intJ]).toString(), String(bigSum));
			}
		}
	}

	check('product shape', objProduct.shape().join('x'), '3x2');
	blnThrew = false;

	try
	{
		new JMatrix([[1, 2]]).calculate('multiply', new JMatrix([[1, 2]])).result();
	}
	catch (objError)
	{
		blnThrew = true;
	}

	check('non-conforming product throws', String(blnThrew), 'true');

	// elementwise, transpose, sums, walks
	check('add', new JMatrix([[1, 2], [3, 4]]).calculate('add', new JMatrix([[5, 6], [7, 8]])).result().toString(), '[["6","8"],["10","12"]]');
	check('subtract', new JMatrix([[1, 2], [3, 4]]).calculate('subtract', new JMatrix([[5, 6], [7, 8]])).result().toString(), '[["-4","-4"],["-4","-4"]]');
	check('hadamard', new JMatrix([[1, 2], [3, 4]]).calculate('hadamard', new JMatrix([[5, 6], [7, 8]])).result().toString(), '[["5","12"],["21","32"]]');
	check('transpose', new JMatrix([[1, 2, 3], [4, 5, 6]]).calculate('transpose').result().toString(), '[["1","4"],["2","5"],["3","6"]]');
	check('sum', new JMatrix([[1, 2], [3, 4]]).calculate('sum').result().toString(), '10');
	check('max', new JMatrix([[1, 9], [3, 4]]).calculate('max').result().toString(), '9');
	check('min', new JMatrix([[1, 9], [-3, 4]]).calculate('min').result().toString(), '-3');
	check('scalar', new JMatrix([[1, 2]]).calculate('scalar', 3).result().toString(), '[["3","6"]]');
	check('row', new JMatrix([[1, 2], [3, 4]]).walk('row', { row: 1 }).toString(), '["3","4"]');
	check('column', new JMatrix([[1, 2], [3, 4]]).walk('column', { column: 0 }).toString(), '["1","3"]');
	check('diagonal', new JMatrix([[1, 2], [3, 4]]).walk('diagonal').toString(), '["1","4"]');
	check('line', new JMatrix([[1, 2, 3], [4, 5, 6], [7, 8, 9]]).walk('line', { origin: [2, 0], direction: [-1, 1], count: 3 }).toString(), '["7","5","3"]');
	check('line wrap', new JMatrix([[1, 2, 3], [4, 5, 6]]).walk('line', { origin: [0, 0], direction: [1, 2], count: 4, wrap: true }).toString(), '["1","6","2","4"]');
	blnThrew = false;

	try
	{
		new JMatrix([[1, 2, 3], [4, 5, 6]]).walk('line', { origin: [0, 0], direction: [1, 2], count: 4 });
	}
	catch (objError)
	{
		blnThrew = true;
	}

	check('line leaving the shape throws without wrap', String(blnThrew), 'true');
	check('3-D line', new JMatrix([[[1, 2], [3, 4]], [[5, 6], [7, 8]]]).walk('line', { origin: [0, 0, 0], direction: [1, 1, 1], count: 2 }).toString(), '["1","8"]');
	check('all', new JMatrix([[1, 2], [3, 4]]).walk('all').toString(), '["1","2","3","4"]');

	// transformations
	check('2-D translate then scale', new JMatrix([[1, 1], [2, 0]]).calculate('transform', new JMatrix([[2, 0, 0], [0, 2, 0], [0, 0, 1]]).calculate('multiply', new JMatrix([[1, 0, 3], [0, 1, 4], [0, 0, 1]]))).result().toString(), '[["8","10"],["10","8"]]');
	check('3-D rotate 90 about z (scaled)', new JMatrix([[1, 0, 0], [0, 1, 5]]).calculate('transform', new JMatrix([[0, -1000, 0, 0], [1000, 0, 0, 0], [0, 0, 1000, 0], [0, 0, 0, 1000]]).scale(1000)).result().toString(), '[["0","1","0"],["-1","0","5"]]');
	check('2-D rotate by 3-4-5 (scaled)', new JMatrix([[5, 0]]).calculate('transform', new JMatrix([[6, -8, 0], [8, 6, 0], [0, 0, 10]]).scale(10)).result().toString(), '[["3","4"]]');
	check('scaled points through scaled transform', new JMatrix([[1500, 0]]).scale(1000).calculate('transform', new JMatrix([[2000, 0, 500], [0, 2000, 0], [0, 0, 1000]]).scale(1000)).result().toString(), '[["3.5","0"]]');

	// probability: shares, markov
	check('normalise', new JMatrix([10, 20, 70]).scale(1000).calculate('normalise').result().toString(), '["0.1","0.2","0.7"]');
	check('markov step', new JMatrix([[1000, 0]]).scale(1000).calculate('step', new JMatrix([[900, 100], [500, 500]]).scale(1000)).result().toString(), '[["0.9","0.1"]]');
	check('markov two steps', new JMatrix([[1000, 0]]).scale(1000).calculate('step', new JMatrix([[900, 100], [500, 500]]).scale(1000)).calculate('step', new JMatrix([[900, 100], [500, 500]]).scale(1000)).result().toString(), '[["0.86","0.14"]]');

	// Probability Engine roll-up against the specification's float formulas
	objRoll = new JMatrix([[30, 5], [45, 12], [0, 3]]).calculate('probabilityRollup', null, { total: 100, k: 8, priors: [null, 250000000, null] }).result();
	check('rollup shape', objRoll.shape().join('x'), '3x4');
	dblShare = 30 / 100;
	dblEstimate = (dblShare * 5 + dblShare * 8) / 13;
	dblMargin = 0.5 / Math.sqrt(13);
	checkNear('rollup share', objRoll.cell([0, 0]).toString(), dblShare, intScale);
	checkNear('rollup estimate', objRoll.cell([0, 1]).toString(), dblEstimate, intScale);
	checkNear('rollup low', objRoll.cell([0, 2]).toString(), Math.max(0, dblEstimate - dblMargin), intScale);
	checkNear('rollup high', objRoll.cell([0, 3]).toString(), Math.min(1, dblEstimate + dblMargin), intScale);
	dblShare = 45 / 100;
	dblEstimate = (dblShare * 12 + 0.25 * 8) / 20;
	dblMargin = 0.5 / Math.sqrt(20);
	checkNear('rollup estimate with prior', objRoll.cell([1, 1]).toString(), dblEstimate, intScale);
	checkNear('rollup low with prior', objRoll.cell([1, 2]).toString(), dblEstimate - dblMargin, intScale);
	check('rollup low clamps at 0', objRoll.cell([2, 2]).toString(), '0');

	// Plausibility Engine roll-up: three clues, two hypotheses
	objStance = new JMatrix([[1, -1], [1, 0], [-1, 1]]);
	objMass = new JMatrix([1000, 600, 300]).scale(1000);
	objPlaus = objStance.calculate('plausibility', objMass).result();
	dblT = 1.9;
	dblS = 1.6;
	dblC = 0.3;
	dblN = 0;
	checkNear('belief H1', objPlaus.cell([0, 0]).toString(), dblS / dblT, 1000);
	checkNear('plausibility H1', objPlaus.cell([0, 1]).toString(), 1 - dblC / dblT, 1000);
	checkNear('point H1', objPlaus.cell([0, 2]).toString(), (dblS + dblN / 2) / dblT, 1000);
	dblS = 0.3;
	dblC = 1.0;
	dblN = 0.6;
	checkNear('belief H2', objPlaus.cell([1, 0]).toString(), dblS / dblT, 1000);
	checkNear('plausibility H2', objPlaus.cell([1, 1]).toString(), 1 - dblC / dblT, 1000);
	checkNear('point H2', objPlaus.cell([1, 2]).toString(), (dblS + dblN / 2) / dblT, 1000);

	// absence policies: the two-run mask
	objH = new JMatrix();
	objH.shape([2, 2]);
	objH.set([0, 0], 1);
	objH.set([1, 1], 2);
	check('poison sum', objH.copy().calculate('sum').result().toString(), '#');
	check('poison max', objH.copy().calculate('max').result().toString(), '#');
	check('ghost sum', objH.copy().absence('ghost').calculate('sum').result().toString(), '3');
	check('ghost max', objH.copy().absence('ghost').calculate('max').result().toString(), '2');
	check('zero sum', objH.copy().absence('zero').calculate('sum').result().toString(), '3');
	check('zero min', objH.copy().absence('zero').calculate('min').result().toString(), '0');
	check('poison product', objH.copy().calculate('multiply', new JMatrix([[1, 1], [1, 1]])).result().toString(), '[["#","#"],["#","#"]]');
	check('ghost product', objH.copy().absence('ghost').calculate('multiply', new JMatrix([[1, 1], [1, 1]]).absence('ghost')).result().toString(), '[["1","1"],["2","2"]]');
	check('poison walk', objH.walk('all').toString(), '["1","#","#","2"]');
	check('ghost walk', objH.copy().absence('ghost').walk('all').toString(), '["1","#\'","#\'","2"]');
	check('count', String(objH.count()), '2');
	check('has', String(objH.has([0, 0])) + ' ' + String(objH.has([0, 1])), 'true false');

	// gate mask
	check('gate', new JMatrix([[1, 0], [0, 1]]).calculate('gate', new JMatrix([[5, 6], [7, 8]])).result().toString(), '[["5","#\'"],["#\'","8"]]');
	check('gate sum skips the masked', new JMatrix([[1, 0], [0, 1]]).calculate('gate', new JMatrix([[5, 6], [7, 8]])).result().absence('ghost').calculate('sum').result().toString(), '13');

	// map (no shape)
	objH = new JMatrix();
	objH.set([3, 7], 10);
	objH.set([100, 2], 5);
	check('map sum', objH.copy().calculate('sum').result().toString(), '15');
	check('map keys', JSON.stringify(objH.keys()), '[[3,7],[100,2]]');
	check('map toArray', JSON.stringify(objH.toArray('decimal')), '{"3,7":"10","100,2":"5"}');

	// extending an instance: calculations, traversals and sets are the matrix's own objects
	objCustom = new JMatrix([[1, 2], [3, 4]]);
	objCustom.calculations.diagonalSum = function(varArgument_a, objParameters_a)
	{
		return objCustom.walk('diagonal').calculations.sum(null, null);
	};
	objCustom.traversals.antidiagonal = function(objParameters_a)
	{
		var arrShape = objCustom.shape();

		return objCustom.traverse('line', { origin: [0, arrShape[1] - 1], direction: [1, -1], count: Math.min(arrShape[0], arrShape[1]) });
	};
	check('custom calculation in the plan', objCustom.calculate('diagonalSum', null, null).plan().arrSteps[0].strOp, 'diagonalSum');
	check('custom calculation', objCustom.result().toString(), '5');
	check('custom traversal', objCustom.walk('antidiagonal').toString(), '["2","3"]');
	check('another instance does not have it', threw(function() { new JMatrix([[1, 2], [3, 4]]).calculate('diagonalSum', null, null); }), 'true');

	// sets: the matrix creators
	check('P', new JMatrix().sets.primes({ set: 'P', count: 10 }).toString(), '["2","3","5","7","11","13","17","19","23","29"]');
	check('negP', new JMatrix().sets.primes({ set: 'negP', count: 5 }).toString(), '["-2","-3","-5","-7","-11"]');
	check('primes upTo', new JMatrix().sets.primes({ upTo: 20 }).toString(), '["2","3","5","7","11","13","17","19"]');
	check('negP cells are primes in their mode', String(new JMatrix().sets.primes({ set: 'negP', count: 3 }).cell([2]).isPrime()), 'true');
	check('paper section 5: p_n + negP_2n', new JMatrix().sets.primes({ set: 'P', count: 10 }).calculate('add', new JMatrix().sets.primes({ set: 'negP', count: 20 }).walk('everyNth', { n: 2, offset: 1 }), null).result().toString(), '["-1","-4","-8","-12","-18","-24","-26","-34","-38","-42"]');
	check('invP N=4', new JMatrix().sets.invP({ N: 4 }).toString(), '["-5","-2","2","5"]');
	check('reverse', new JMatrix().sets.range({ from: 1, to: 4 }).walk('reverse', null).toString(), '["4","3","2","1"]');
	check('paper section 6: Goldbach 10', new JMatrix().sets.primes({ upTo: 10 }).calculate('overlap', new JMatrix().sets.primes({ set: 'negP', upTo: 10 }).calculate('shift', 10, null), null).result().toString(), '3');
	check('Goldbach 100 (ordered)', new JMatrix().sets.primes({ upTo: 100 }).calculate('overlap', new JMatrix().sets.primes({ set: 'negP', upTo: 100 }).calculate('shift', 100, null), null).result().toString(), '12');
	check('Goldbach odd 11', new JMatrix().sets.primes({ upTo: 11 }).calculate('overlap', new JMatrix().sets.primes({ set: 'negP', upTo: 11 }).calculate('shift', 11, null), null).result().toString(), '0');
	check('residues mod 7', new JMatrix().sets.primes({ count: 10 }).calculate('residues', null, { m: 7 }).result().toString(), '["2","3","5","0","4","6","3","5","2","1"]');
	check('range down', new JMatrix().sets.range({ from: 10, to: 0, step: -3 }).toString(), '["10","7","4","1"]');
	check('fibonacci', new JMatrix().sets.fibonacci({ count: 10 }).toString(), '["0","1","1","2","3","5","8","13","21","34"]');
	check('powers of 3', new JMatrix().sets.powers({ base: 3, count: 6 }).toString(), '["1","3","9","27","81","243"]');
	check('squares', new JMatrix().sets.squares({ count: 6 }).toString(), '["0","1","4","9","16","25"]');
	check('triangular', new JMatrix().sets.triangular({ count: 6 }).toString(), '["0","1","3","6","10","15"]');
	check('collatz 27 has 112 terms', String(new JMatrix().sets.collatz({ start: 27, budget: 1000 }).count()), '112');
	check('identity scaled', new JMatrix().sets.identity({ n: 2, scale: 1000 }).toString(), '[["1","0"],["0","1"]]');
	check('identity is the unit of multiply', new JMatrix([[1, 2], [3, 4]]).calculate('multiply', new JMatrix().sets.identity({ n: 2 }), null).result().toString(), '[["1","2"],["3","4"]]');
	check('constant', new JMatrix().sets.constant({ shape: [2, 2], value: 7 }).toString(), '[["7","7"],["7","7"]]');
	check('build', new JMatrix().sets.build({ count: 4, fn: function(intI_a) { return intI_a * intI_a * intI_a; } }).toString(), '["0","1","8","27"]');
	objCustom = new JMatrix();
	objCustom.sets.evens = function(objParameters_a)
	{
		return objCustom.sets.range({ from: 0, to: objParameters_a.to, step: 2 });
	};
	check('union', new JMatrix().sets.range({ from: 1, to: 6 }).calculate('union', new JMatrix().sets.primes({ upTo: 11 }), null).result().toString(), '["1","2","3","4","5","6","7","11"]');
	check('intersection', new JMatrix().sets.range({ from: 1, to: 10 }).calculate('intersection', new JMatrix().sets.primes({ upTo: 20 }), null).result().toString(), '["2","3","5","7"]');
	check('intersection keeps mode', String(new JMatrix().sets.range({ from: 1, to: 10 }).calculate('intersection', new JMatrix().sets.primes({ upTo: 20 }), null).result().modes().negativePrimes), 'false');
	check('bounds', new JMatrix().sets.primes({ upTo: 20 }).calculate('bounds', null, null).result().toString(), '["2","19"]');
	check('filter by bounds', new JMatrix().sets.primes({ upTo: 20 }).calculate('filter', null, { min: 5, max: 13 }).result().toString(), '["5","7","11","13"]');
	check('filter by predicate', new JMatrix().sets.primes({ upTo: 20 }).calculate('filter', null, { fn: function(objCell_a) { return objCell_a.remainder(4).result().equal(1); } }).result().toString(), '["5","13","17"]');
	check('filter leaves the source alone', new JMatrix().sets.primes({ upTo: 20 }).calculate('filter', null, { fn: function(objCell_a) { objCell_a.add(1).result(); return true; } }).result().toString(), '["2","3","5","7","11","13","17","19"]');
	check('fill sin at pi/8 steps, exactly', new JMatrix().sets.fill({ count: 5, fn: 'sin', scale: 1000, step: new JNumber(1).functions.pi(1, '1000000000000'), denominator: '8000000000000' }).toArray(0).join(','), '0,383,707,924,1000');
	check('fill carries its scale', String(new JMatrix().sets.fill({ count: 2, fn: 'cos', scale: 1000 }).scale()), '1000');
	check('fill by callback in JNumber arithmetic', new JMatrix().sets.fill({ count: 4, fn: function(objX_a, objDenominator_a, objScale_a, intGuard_a) { return objX_a.multiply(objX_a).multiply(objScale_a).divide(2).result(); }, scale: 10 }).toArray(0).join(','), '0,5,20,45');
	check('fill unknown function throws', threw(function() { new JMatrix().sets.fill({ count: 1, fn: 'sinh', scale: 10 }); }), 'true');
	check('pi to 30 places', new JNumber(1).functions.pi(1, '1000000000000000000000000000000').toString(), '3141592653589793238462643383280');
	check('sin 1 to 20 places', new JNumber(1).functions.sin(1, '100000000000000000000').toString(), '84147098480789650665');
	check('cos 1 to 20 places', new JNumber(1).functions.cos(1, '100000000000000000000').toString(), '54030230586813971740');
	check('tan 1 to 20 places', new JNumber(1).functions.tan(1, '100000000000000000000').toString(), '155740772465490223051');
	check('e to 20 places', new JNumber(1).functions.exp(1, '100000000000000000000').toString(), '271828182845904523536');
	check('ln 2 to 20 places', new JNumber(2).functions.log(1, '100000000000000000000').toString(), '69314718055994530942');
	check('sqrt 2 to 20 places', new JNumber(2).functions.sqrt(1, '100000000000000000000').toString(), '141421356237309504880');
	check('sin(pi/6) and cos(pi/3) are a half', new JNumber(new JNumber(1).functions.pi(1, '1000000000000')).functions.sin('6000000000000', 1000000).toString() + ' ' + new JNumber(new JNumber(1).functions.pi(1, '1000000000000')).functions.cos('3000000000000', 1000000).toString(), '500000 500000');
	check('exp 10, exp -3, log 1000, log 1/10, sin 100, sqrt 1/4', [new JNumber(10).functions.exp(1, 1000000), new JNumber(-3).functions.exp(1, 1000000), new JNumber(1000).functions.log(1, 1000000), new JNumber(1).functions.log(10, 1000000), new JNumber(100).functions.sin(1, 1000000), new JNumber(1).functions.sqrt(4, 1000)].join(','), '22026465795,49787,6907755,-2302585,-506366,500');
	check('tan near the pole is large, not a lie', String(new JNumber(new JNumber(1).functions.pi(1, '1000000000000000000000000')).functions.tan('2000000000000000000000000', 10).toString().length > 10), 'true');
	check('log of zero throws', threw(function() { new JNumber(0).functions.log(1, 10); }), 'true');
	check('sin 1 to 300 places', new JNumber(1).functions.sin(1, '1' + new Array(301).join('0')).toString(), '841470984807896506652502321630298999622563060798371065672751709991910404391239668948639743543052695854349037907920674293259118920991898881193410327729212409480791955826766606999907764011978408782732566347484802870298656157017962455394893572924670127086486281053382030561377218203868449667761674266239');
	check('coprime from 2 is the primes', new JMatrix().sets.coprime({ count: 8 }).toString(), '["2","3","5","7","11","13","17","19"]');
	check('coprime from 100', new JMatrix().sets.coprime({ count: 8, from: 100 }).toString(), '["100","101","103","107","109","111","113","119"]');
	// step keeps the mass, takes a 1-D state, normalise takes null parameters
	check('step conserves mass over 200 steps', (function()
	{
		var objP = new JMatrix([[500, 300, 200], [100, 800, 100], [250, 250, 500]]).scale(1000);
		var objS = new JMatrix([[1000, 0, 0]]).scale(1000);
		var intI = 0;

		for (intI = 0; intI < 200; intI = intI + 1)
		{
			objS = objS.calculate('step', objP, null).result();
		}

		return objS.calculate('sum', null, null).result().toString();
	})(), '1000');
	check('step on a 1-D state gives a 1-D state', (function()
	{
		var objP = new JMatrix([[500, 300, 200], [100, 800, 100], [250, 250, 500]]).scale(1000);
		var objS = new JMatrix([1000, 0, 0]).scale(1000).calculate('step', objP, null).result();

		return objS.shape().join('x') + ' ' + objS.toArray(0).join(',');
	})(), '3 500,300,200');
	check('step matches the float chain within a unit', (function()
	{
		var objP = new JMatrix([[500, 300, 200], [100, 800, 100], [250, 250, 500]]).scale(1000);
		var objS = new JMatrix([1000, 0, 0]).scale(1000);
		var arrF = [1, 0, 0];
		var arrP = [[0.5, 0.3, 0.2], [0.1, 0.8, 0.1], [0.25, 0.25, 0.5]];
		var arrNext = null;
		var intI = 0;
		var intJ = 0;
		var intK = 0;
		var blnClose = true;

		for (intI = 0; intI < 50; intI = intI + 1)
		{
			objS = objS.calculate('step', objP, null).result();
			arrNext = [0, 0, 0];

			for (intJ = 0; intJ < 3; intJ = intJ + 1)
			{
				for (intK = 0; intK < 3; intK = intK + 1)
				{
					arrNext[intJ] = arrNext[intJ] + arrF[intK] * arrP[intK][intJ];
				}
			}

			arrF = arrNext;
		}

		for (intJ = 0; intJ < 3; intJ = intJ + 1)
		{
			blnClose = blnClose && Math.abs(objS.cell([intJ]).toNumber() - arrF[intJ] * 1000) <= 1;
		}

		return String(blnClose);
	})(), 'true');
	check('normalise takes null parameters', new JMatrix([1, 2, 3]).scale(60).calculate('normalise', null, null).result().toArray(0).join(','), '10,20,30');

	// policies and callbacks on the map
	check('holes carry', new JMatrix([[1, 2], [3, 4]]).calculate('add', new JMatrix().shape([2, 2]).set([0, 0], 1).set([1, 1], 2), null).result().toString(), '[["2","#"],["#","6"]]');
	check('holes stop: every cell computed, the poisoned ones carry their node', (function()
	{
		var objResult = new JMatrix([[1, 2], [3, 4]]).mode({ onPoison: 'stop' }).calculate('add', new JMatrix().shape([2, 2]).set([0, 0], 1).set([1, 1], 2), null).result();
		return objResult.toString() + ' ' + objResult.count() + ' ' + objResult.cell([0, 1]).stoppedAt().strOp + ' ' + String(objResult.cell([0, 0]).stoppedAt());
	})(), '[["2","#"],["#","6"]] 4 add null');
	check('holes abort: the first poison ends the map, the done cells kept', (function()
	{
		var objResult = new JMatrix([[1, 2], [3, 4]]).mode({ onPoison: 'abort' }).calculate('add', new JMatrix().shape([2, 2]).set([0, 0], 1).set([1, 1], 2), null).result();
		return objResult.count() + ' ' + objResult.stoppedAt().arrIndices.join(',') + ' ' + objResult.stoppedAt().objNode.strOp + ' ' + objResult.cell([0, 0]).toString();
	})(), '1 0,1 add 2');
	check('abort in a product names the cell', (function()
	{
		var objResult = new JMatrix([[1, 2], [3, 4]]).mode({ onPoison: 'abort' }).calculate('multiply', new JMatrix().shape([2, 2]).set([0, 0], 1).set([1, 0], 1), null).result();
		return String(objResult.stoppedAt().arrIndices);
	})(), '0,1');
	check('calculate callback replaces the result', new JMatrix([1, 2, 3]).calculate('shift', 1, null, function(objResult_a) { return objResult_a.calculate('shift', 10, null).result(); }).result().toString(), '["12","13","14"]');
	check('traverse callback', JSON.stringify(new JMatrix([1, 2, 3]).traverse('all', null, function(arrResult_a) { return arrResult_a.reverse(); })), '[[2],[1],[0]]');
	check('walk callback', new JMatrix([1, 2, 3]).walk('all', null, function(objResult_a) { return objResult_a.calculate('sum', null, null).result(); }).toString(), '6');
	check('callback type checked', threw(function() { new JMatrix([1]).calculate('sum', null, null, 5).result(); }), 'true');
	check('policy mode validated', threw(function() { new JMatrix([1]).mode({ onGhost: 'never' }); }), 'true');
	check('modes carry the policies', JSON.stringify(new JMatrix([1]).mode({ onPoison: 'stop' }).modes()), '{"divideByZero":true,"infinitesimal":false,"negativePrimes":false,"onPoison":"stop","onGhost":"carry"}');

	// proof(): a control vector the machine runs; a calculation's axioms checked row by row, and the matrix's own cells
	check('step: shapes, scale and every row summed by the machine', (function()
	{
		var objP = new JMatrix([[500, 300, 200], [100, 800, 100], [250, 250, 500]]).scale(1000);
		var arrRows = new JMatrix([1000, 0, 0]).scale(1000).proof('step', objP, null);
		return arrRows.length + ' ' + objMachine.verify(arrRows).blnVerified + ' ' + arrRows[16][3];
	})(), '29 true row 0 stochastic: it sums to the scale');
	check('step: a row that does not sum to the scale fails at that row', JSON.stringify(objMachine.verify(new JMatrix([1000, 0, 0]).scale(1000).proof('step', new JMatrix([[500, 300, 300], [100, 800, 100], [250, 250, 500]]).scale(1000), null))), '{"blnVerified":false,"intEntry":16,"strReason":"check failed: 100 is not zero"}');
	check('step: a shape or scale mismatch fails', objMachine.verify(new JMatrix([1000, 0, 0]).scale(1000).proof('step', new JMatrix([[500, 500], [500, 500]]).scale(1000), null)).intEntry + ' ' + objMachine.verify(new JMatrix([1000, 0]).scale(100).proof('step', new JMatrix([[500, 500], [500, 500]]).scale(1000), null)).strReason, '4 check failed: -900 is not zero');
	check('multiply: shapes must conform', objMachine.verify(new JMatrix([[1, 2], [3, 4]]).proof('multiply', new JMatrix([1, 2, 3]), null)).blnVerified + ' ' + objMachine.verify(new JMatrix([[1, 2], [3, 4]]).proof('multiply', new JMatrix([[1], [2]]), null)).blnVerified, 'false true');
	check('add: same shape', objMachine.verify(new JMatrix([1, 2]).proof('add', new JMatrix([1, 2, 3]), null)).blnVerified + ' ' + objMachine.verify(new JMatrix([1, 2]).proof('add', new JMatrix([3, 4]), null)).blnVerified, 'false true');
	check('normalise: total nonzero', objMachine.verify(new JMatrix([1, -1]).proof('normalise', null, null)).blnVerified + ' ' + objMachine.verify(new JMatrix([1, 2]).proof('normalise', null, null)).blnVerified, 'false true');
	check('residues: modulus nonzero', objMachine.verify(new JMatrix([1, 2]).proof('residues', null, { m: 0 })).blnVerified + ' ' + objMachine.verify(new JMatrix([1, 2]).proof('residues', null, { m: 7 })).blnVerified, 'false true');
	check('a calculation without axioms is an assumption, not a claim', (function()
	{
		var arrRows = new JMatrix([1, 2]).proof('overlap', new JMatrix([2]), null);
		return arrRows[1][0] + ' ' + arrRows[1][3] + ' ' + objMachine.verify(arrRows).blnVerified;
	})(), 'assume the calculation overlap declares no axioms true');
	check('an unknown calculation throws', threw(function() { new JMatrix([1]).proof('nothing', null, null); }), 'true');
	check('the matrix\'s own proof checks the scale and every cell of the shape, holes by policy', (function()
	{
		var objHoles = new JMatrix().shape([2, 2]).set([0, 0], 1);
		var arrRows = objHoles.proof();
		return arrRows.length + ' ' + objMachine.verify(arrRows).blnVerified + ' ' + arrRows[0][3];
	})(), '19 true a JMatrix of 1 cells in shape 2x2');
	check('a map proves its own cells', String(objMachine.verify(new JMatrix([[1, 2], [3, 4]]).proof()).blnVerified), 'true');
	check('an edited program is caught where it runs', (function()
	{
		var arrRows = new JMatrix([[1, 2], [3, 4]]).proof();
		arrRows[1][2] = 0;
		return JSON.stringify(objMachine.verify(arrRows));
	})(), '{"blnVerified":false,"intEntry":2,"strReason":"check failed: 0 is not positive"}');
	check('the axioms are the matrix\'s own, extendable', String(typeof new JMatrix().axioms.step === 'function'), 'true');
	check('a machine given to the factory: verify() runs the proof on it, with or without a calculation', String(new JMatrix([[1, 2], [3, 4]], objMachine).verify().blnVerified) + ' ' + objMachine.verify(new JMatrix([1000, 0], objMachine).scale(1000).proof('step', new JMatrix([[900, 100], [500, 500]]).scale(1000), null)).blnVerified + ' ' + new JMatrix([1000, 0], objMachine).scale(1000).verify('step', new JMatrix([[900, 200], [500, 500]]).scale(1000), null).blnVerified, 'true true false');
	check('a matrix without a machine cannot verify', threw(function() { new JMatrix([1]).verify(); }), 'true');
	check('a derived matrix carries the machine', (function()
	{
		var objA = new JMatrix([[1, 2], [3, 4]], objMachine);
		return objA.walk('all').verify().blnVerified + ' ' + objA.copy().calculate('transpose', null, null).result().verify().blnVerified + ' ' + objA.sets.primes({ upTo: 3 }).verify().blnVerified + ' ' + objA.cell([0, 0]).verify().blnVerified;
	})(), 'true true true true');
	check('create: a set with a callback', new JMatrix().create('range', { from: 1, to: 3 }, function(objResult_a) { return objResult_a.calculate('shift', 10, null).result(); }).toString() + ' ' + threw(function() { new JMatrix().create('nothing', null); }), '["11","12","13"] true');

	// the calculations and sets added from the TODO
	check('determinant, trace, rank', new JMatrix([[2, 1], [7, 4]]).calculate('determinant', null, null).result().toString() + ' ' + new JMatrix([[1, 2, 3], [4, 5, 6], [7, 8, 10]]).calculate('determinant', null, null).result().toString() + ' ' + new JMatrix([[1, 2], [2, 4]]).calculate('determinant', null, null).result().toString() + ' ' + new JMatrix([[2, 1], [7, 4]]).calculate('trace', null, null).result().toString() + ' ' + new JMatrix([[2, 1], [7, 4]]).calculate('rank', null, null).result().toString() + ' ' + new JMatrix([[1, 2], [2, 4]]).calculate('rank', null, null).result().toString() + ' ' + new JMatrix([[1, 2, 3], [4, 5, 6]]).calculate('rank', null, null).result().toString(), '1 -3 0 6 2 1 2');
	check('determinant of a scaled matrix divides the scale out', new JMatrix([[20, 10], [70, 40]]).scale(10).calculate('determinant', null, null).result().toString(), '10');
	check('adjugate and inverse: B times adjugate is det times I', (function()
	{
		var objB = new JMatrix([[1, 2, 3], [4, 5, 6], [7, 8, 10]]);
		var objInverse = objB.copy().calculate('inverse', null, null).result();
		return objInverse.toString() + ' ' + objInverse.objDeterminant.toString() + ' ' + objB.calculate('multiply', objInverse, null).result().toString();
	})(), '[["2","4","-3"],["2","-11","6"],["-3","6","-3"]] -3 [["-3","0","0"],["0","-3","0"],["0","0","-3"]]');
	check('inverse of a singular matrix throws', threw(function() { new JMatrix([[1, 2], [2, 4]]).calculate('inverse', null, null).result(); }), 'true');
	check('power', new JMatrix([[1, 1], [1, 0]]).calculate('power', null, { n: 10 }).result().toString() + ' ' + new JMatrix([[2, 0], [0, 2]]).calculate('power', null, { n: 0 }).result().toString(), '[["89","55"],["55","34"]] [["1","0"],["0","1"]]');
	check('kronecker and outer', new JMatrix([[1, 2], [3, 4]]).calculate('kronecker', new JMatrix([[0, 1], [1, 0]]), null).result().toString() + ' ' + new JMatrix([1, 2, 3]).calculate('outer', new JMatrix([4, 5]), null).result().toString(), '[["0","1","0","2"],["1","0","2","0"],["0","3","0","4"],["3","0","4","0"]] [["4","5"],["8","10"],["12","15"]]');
	check('convolve is polynomial multiply', new JMatrix([1, 2, 3]).calculate('convolve', new JMatrix([1, 1]), null).result().toString() + ' ' + new JMatrix([1, 1]).calculate('convolve', new JMatrix([1, 1]), null).calculate('convolve', new JMatrix([1, 1]), null).result().toString(), '["1","3","5","3"] ["1","3","3","1"]');
	check('sort, distinct, reverse', new JMatrix([3, 1, 2, 1]).calculate('sort', null, null).result().toString() + ' ' + new JMatrix([3, 1, 2, 1]).calculate('distinct', null, null).result().toString() + ' ' + new JMatrix([[1, 2], [3, 4]]).calculate('reverse', null, null).result().toString(), '["1","1","2","3"] ["3","1","2"] [["4","3"],["2","1"]]');
	check('cumulative and differences', new JMatrix([1, 2, 3]).calculate('cumulative', null, null).result().toString() + ' ' + new JMatrix([1, 4, 9, 16]).calculate('differences', null, null).result().toString() + ' ' + new JMatrix().sets.primes({ count: 8 }).calculate('differences', null, null).result().toString(), '["1","3","6"] ["3","5","7"] ["1","2","2","4","2","4","2"]');
	check('differences needs 1-D', threw(function() { new JMatrix([[1, 2], [3, 4]]).calculate('differences', null, null).result(); }), 'true');
	check('product, count, mean, median', new JMatrix([2, 3, 4]).calculate('product', null, null).result().toString() + ' ' + new JMatrix([2, 3, 4]).calculate('count', null, null).result().toString() + ' ' + new JMatrix([1, 2, 4]).calculate('mean', null, null).result().toString() + ' ' + new JMatrix([5, 1, 3]).calculate('median', null, null).result().toString() + ' ' + new JMatrix([5, 1, 3, 4]).calculate('median', null, null).result().toString(), '24 3 2 3 3');
	check('gcd and lcm of all cells', new JMatrix([12, 18, 30]).calculate('gcd', null, null).result().toString() + ' ' + new JMatrix([4, 6, 10]).calculate('lcm', null, null).result().toString(), '6 60');
	check('contains, indexOf, isSubset', new JMatrix([1, 2]).calculate('contains', 2, null).result().toString() + new JMatrix([1, 2]).calculate('contains', 3, null).result().toString() + ' ' + new JMatrix([5, 6, 7]).calculate('indexOf', 7, null).result().toString() + ' ' + new JMatrix([5, 6, 7]).calculate('indexOf', 9, null).result().toString() + ' ' + new JMatrix([1, 2]).calculate('isSubset', new JMatrix([2, 1, 3]), null).result().toString() + new JMatrix([1, 4]).calculate('isSubset', new JMatrix([2, 1, 3]), null).result().toString(), '10 2 -1 10');
	check('histogram', new JMatrix([1, 2, 3, 4, 5, 6, 7]).calculate('histogram', null, { m: 3 }).result().toString(), '[["0","2"],["1","3"],["2","2"]]');
	check('apply and zip', new JMatrix([1, 2, 3]).calculate('apply', null, { fn: function(objX_a) { return objX_a.multiply(objX_a).result(); } }).result().toString() + ' ' + new JMatrix([1, 2]).calculate('zip', new JMatrix([10, 20]), { fn: function(objA_a, objB_a) { return objA_a.add(objB_a).result(); } }).result().toString(), '["1","4","9"] ["11","22"]');
	check('difference and symmetricDifference', new JMatrix([1, 2, 3, 4]).calculate('difference', new JMatrix([2, 4]), null).result().toString() + ' ' + new JMatrix([1, 2, 3]).calculate('symmetricDifference', new JMatrix([2, 3, 4]), null).result().toString(), '["1","3"] ["1","4"]');
	check('composites, semiprimes, squarefree', new JMatrix().sets.composites({ upTo: 20 }).toString() + ' ' + new JMatrix().sets.semiprimes({ upTo: 30 }).toString() + ' ' + new JMatrix().sets.squarefree({ upTo: 20 }).toString(), '["4","6","8","9","10","12","14","15","16","18","20"] ["4","6","9","10","14","15","21","22","25","26"] ["1","2","3","5","6","7","10","11","13","14","15","17","19"]');
	check('factors and divisors', new JMatrix().sets.factors({ n: 360 }).toString() + ' ' + new JMatrix().sets.divisors({ n: 28 }).toString() + ' ' + new JMatrix().sets.factors({ n: 1 }).toString() + ' ' + new JMatrix().sets.divisors({ n: 1 }).toString() + ' ' + new JMatrix().sets.factors({ n: '1000000007000000063' }).toString(), '[["2","3"],["3","2"],["5","1"]] ["1","2","4","7","14","28"] [] ["1"] [["19","1"],["14389","1"],["320389","1"],["11416637","1"]]');
	check('factors of a large prime', new JMatrix().sets.factors({ n: '2305843009213693951' }).toString(), '[["2305843009213693951","1"]]');
	check('a cofactor beyond trial division throws', threw(function() { new JMatrix().sets.factors({ n: new JNumber('1000000007').multiply('1000000009').multiply('1000000021').multiply('1000000033').result() }); }), 'true');
	check('totients, moebius, sigma', new JMatrix().sets.totients({ count: 10 }).toString() + ' ' + new JMatrix().sets.moebius({ count: 10 }).toString() + ' ' + new JMatrix().sets.sigma({ count: 10 }).toString(), '["1","1","2","2","4","2","6","4","6","4"] ["1","-1","-1","0","-1","1","-1","0","0","1"] ["1","3","4","7","6","12","8","15","13","18"]');
	check('geometric, lucas, pell, catalan, bell, partitions', new JMatrix().sets.geometric({ from: 3, ratio: 2, count: 5 }).toString() + ' ' + new JMatrix().sets.lucas({ count: 8 }).toString() + ' ' + new JMatrix().sets.pell({ count: 8 }).toString() + ' ' + new JMatrix().sets.catalan({ count: 8 }).toString() + ' ' + new JMatrix().sets.bell({ count: 8 }).toString() + ' ' + new JMatrix().sets.partitions({ count: 12 }).toString(), '["3","6","12","24","48"] ["2","1","3","4","7","11","18","29"] ["0","1","2","5","12","29","70","169"] ["1","1","2","5","14","42","132","429"] ["1","1","2","5","15","52","203","877"] ["1","1","2","3","5","7","11","15","22","30","42","56"]');
	check('partitions of 100', new JMatrix().sets.partitions({ count: 101 }).cell([100]).toString(), '190569292');
	check('harmonic numerators and denominators', new JMatrix().sets.harmonicNumerators({ count: 6 }).toString() + ' ' + new JMatrix().sets.harmonicDenominators({ count: 6 }).toString(), '["1","3","11","25","137","49"] ["1","2","6","12","60","20"]');
	check('pythagorean triples', new JMatrix().sets.pythagorean({ upTo: 30 }).toString(), '[["3","4","5"],["5","12","13"],["8","15","17"],["7","24","25"],["20","21","29"]]');
	check('random set is of the trits asked, shuffle is a permutation', (function()
	{
		var objRandom = new JMatrix().sets.random({ count: 3, trits: 5 });
		return objRandom.count() + ' ' + objRandom.cell([0]).tritLength() + ' ' + objRandom.cell([2]).tritLength() + ' ' + new JMatrix([1, 2, 3, 4, 5]).walk('shuffle', null).calculate('sort', null, null).result().toString();
	})(), '3 5 5 ["1","2","3","4","5"]');
	check('polynomial, digits, trits', new JMatrix().sets.polynomial({ coefficients: [1, 0, 1], count: 5 }).toString() + ' ' + new JMatrix().sets.digits({ n: 1234, radix: 10 }).toString() + ' ' + new JMatrix().sets.digits({ n: 255, radix: 16 }).toString() + ' ' + new JMatrix().sets.digits({ n: 0, radix: 2 }).toString() + ' ' + new JMatrix().sets.trits({ n: 13 }).toString() + ' ' + new JMatrix().sets.trits({ n: -5 }).toString(), '["1","2","5","10","17"] ["1","2","3","4"] ["15","15"] ["0"] ["1","1","1"] ["-1","1","1"]');
	check('continuedFraction', new JMatrix().sets.continuedFraction({ p: 415, q: 93, count: 10 }).toString() + ' ' + new JMatrix().sets.continuedFraction({ p: -7, q: 3, count: 5 }).toString() + ' ' + new JMatrix().sets.continuedFraction({ p: 1, q: 3, count: 1 }).toString(), '["4","2","6","7"] ["-3","1","2"] ["0"]');
	check('cartesian product', new JMatrix().sets.product({ a: new JMatrix([1, 2]), b: new JMatrix([10, 20]) }).toString() + ' ' + new JMatrix().sets.product({ a: new JMatrix([1, 2]), b: new JMatrix([10, 20]), fn: function(objA_a, objB_a) { return objA_a.multiply(objB_a).result(); } }).toString(), '[["1","10"],["1","20"],["2","10"],["2","20"]] ["10","20","20","40"]');
	check('scalar takes null parameters', new JMatrix([1, 2]).calculate('scalar', 3, null).result().toString(), '["3","6"]');

	check('custom set', objCustom.sets.evens({ to: 8 }).toString(), '["0","2","4","6","8"]');

	// output forms
	check('toArray number', JSON.stringify(new JMatrix([[1, 2]]).toArray(4)), '[[1,2]]');
	check('toArray scaled negative', new JMatrix([[-1500, 25]]).scale(1000).toString(), '[["-1.5","0.025"]]');
	check('bytes form round trip', new JMatrix([['123456789012345678901234567890']]).toArray(5)[0][0].length + ' bytes', '16 bytes');

	console.log('passed ' + g_intPassed + ', failed ' + g_intFailed);
}

loadLibrary(['jnumber.js', 'jmatrix.js', 'jcontrol.js']);
run();
