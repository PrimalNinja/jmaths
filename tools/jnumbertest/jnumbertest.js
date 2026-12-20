// JNumber regression test: every result is checked against BigInt.
// Copyright Cyborg Unicorn Pty Ltd

var g_intPassed = 0;
var g_intFailed = 0;

function bigGcd(bigA_a, bigB_a)
{
	var bigA = (bigA_a < 0n) ? -bigA_a : bigA_a;
	var bigB = (bigB_a < 0n) ? -bigB_a : bigB_a;
	var bigT = 0n;

	while (bigB !== 0n)
	{
		bigT = bigA % bigB;
		bigA = bigB;
		bigB = bigT;
	}

	return bigA;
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

function inf(varValue_a)
{
	return new JNumber(varValue_a).mode({ infinitesimal: true });
}

function np(varValue_a)
{
	return new JNumber(varValue_a).mode({ negativePrimes: true });
}

function randomDigits(intLen_a)
{
	var strResult = String(1 + Math.floor(Math.random() * 9));
	var intI = 0;

	for (intI = 1; intI < intLen_a; intI = intI + 1)
	{
		strResult = strResult + String(Math.floor(Math.random() * 10));
	}

	if (Math.random() < 0.5)
	{
		strResult = '-' + strResult;
	}

	return strResult;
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
	var objForm = g_objJNumberForm;
	var objMachine = new JControl();
	var arrOps = ['add', 'subtract', 'multiply', 'divide'];
	var arrSmall = [0, 1, -1, 2, -2, 3, -3, 4, 5, 7, -8, 9, 10, 26, 27, 28, 100, -100, 1000000, 9007199254740991, -9007199254740991];
	var objN = null;
	var objPlan = null;
	var intT = 0;
	var strA = '';
	var strB = '';
	var strOp = '';
	var strWant = '';
	var intI = 0;
	var intJ = 0;
	var intK = 0;
	var intLen = 0;
	var bigA = 0n;
	var bigB = 0n;
	var blnThrew = false;

	// round trips
	for (intI = 0; intI < arrSmall.length; intI = intI + 1)
	{
		objN = new JNumber().value(arrSmall[intI]);
		check('roundtrip number ' + arrSmall[intI], objN.toString(), String(arrSmall[intI]));
		check('toNumber ' + arrSmall[intI], String(objN.toNumber()), String(arrSmall[intI]));
	}

	// every pair of small values, every op
	for (intI = 0; intI < arrSmall.length; intI = intI + 1)
	{
		for (intJ = 0; intJ < arrSmall.length; intJ = intJ + 1)
		{
			for (intK = 0; intK < arrOps.length; intK = intK + 1)
			{
				strOp = arrOps[intK];
				bigA = BigInt(arrSmall[intI]);
				bigB = BigInt(arrSmall[intJ]);

				if (strOp === 'divide' && bigB === 0n)
				{
					blnThrew = false;

					try
					{
						new JNumber().value(arrSmall[intI]).divide(arrSmall[intJ]).result();
					}
					catch (objError)
					{
						blnThrew = true;
					}

					check('divide by zero throws', String(blnThrew), 'true');
				}
				else
				{
					strWant = String(expected(strOp, bigA, bigB));
					objN = new JNumber().value(arrSmall[intI])[strOp](arrSmall[intJ]).result();
					check(strOp + ' ' + arrSmall[intI] + ' ' + arrSmall[intJ], objN.toString(), strWant);
				}
			}
		}
	}

	// random big values, all trit engine
	for (intI = 0; intI < 200; intI = intI + 1)
	{
		intLen = 1 + Math.floor(Math.random() * 60);
		strA = randomDigits(intLen);
		strB = randomDigits(1 + Math.floor(Math.random() * intLen));
		strOp = arrOps[intI % 4];
		strWant = String(expected(strOp, BigInt(strA), BigInt(strB)));
		objN = new JNumber().value(strA)[strOp](strB).result();
		check(strOp + ' ' + strA + ' ' + strB, objN.toString(), strWant);
	}

	// chained plan, JNumber operand, 300 digit square
	strA = randomDigits(300);
	strB = randomDigits(300);
	objN = new JNumber().value(strA);
	objN = new JNumber().value(strA).multiply(objN).add(strB).subtract(7).divide(strB).result();
	strWant = String(((BigInt(strA) * BigInt(strA)) + BigInt(strB) - 7n) / BigInt(strB));
	check('chained 300 digit', objN.toString(), strWant);

	// plan and guard: a decimal literal is a step of its own, sized from its digits before any parse
	objPlan = new JNumber().value(strA).multiply(strA).plan();
	check('plan steps', String(objPlan.arrSteps.length), '3');
	check('plan literal steps first', objPlan.arrSteps[0].strOp + ' ' + objPlan.arrSteps[1].strOp + ' ' + objPlan.arrSteps[2].strOp, 'literal literal multiply');
	check('plan literal digits', String(objPlan.arrSteps[0].intTritsOperand), String(strA.length));
	check('plan literal trits', String(objPlan.arrSteps[0].intTritsOut), String(Math.ceil(strA.replace('-', '').length * 2.0959032742893846) + 1));
	check('plan literal sized without parse', String(objPlan.arrSteps[0].intTritsOut >= new JNumber().value(strA).result().tritLength()), 'true');
	check('plan multiply work bytes', String(objPlan.arrSteps[2].intWorkBytes > 0), 'true');
	check('plan add work bytes', String(new JNumber().value(5).add(6).plan().arrSteps[0].intWorkBytes), '0');
	objPlan = new JNumber().value(strA).multiply(strA).guard(1);
	check('guard 1 MB passes', String(objPlan.intStoppedAt), 'undefined');
	check('guard is plan', String(objPlan.arrSteps.length), '3');
	objPlan = new JNumber().value(strA).multiply(strA).add(1).guard(0);
	check('guard 0 MB stops at step 1', String(objPlan.intStoppedAt), '1');
	check('plan has no stop fields', String('intStoppedAt' in new JNumber().value(strA).multiply(strA).plan()), 'false');
	check('guard stopped plan has no steps', String(objPlan.arrSteps.length), '0');
	// a million-digit literal is refused by a guard in no time, and never parsed
	intT = Date.now();
	objPlan = new JNumber().value('1' + new Array(1000001).join('0')).multiply(3).guard(1);
	check('guard stops a million digit literal before parsing', String(objPlan.intStoppedAt), '1');
	check('guard on a literal is instant', String(Date.now() - intT < 1000), 'true');
	objPlan = new JNumber().value('1' + new Array(1000001).join('0')).multiply(3).guard(4);
	check('guard 4 MB admits the literal', String(objPlan.intStoppedAt), 'undefined');
	check('literal is forced by an immediate', new JNumber().value('12345').toString(), '12345');
	check('literal operand is forced by an immediate', new JNumber().value(5).compare('12345') < 0 ? 'less' : 'not', 'less');
	check('literal result', new JNumber().value('-98765432109876543210').result().toString(), '-98765432109876543210');
	check('literal in a chain', new JNumber().value('1000').add('234').result().toString(), '1234');

	// toNumber refuses what it cannot hold exactly
	blnThrew = false;

	try
	{
		new JNumber().value('123456789012345678901234567890').toNumber();
	}
	catch (objError)
	{
		blnThrew = true;
	}

	check('toNumber refuses 30 digits', String(blnThrew), 'true');

	// formulas as operands and result forms
	check('formula operand', new JNumber(100).divide(new JNumber(10).subtract(3)).result(1), '14');
	check('plan of a tree', String(new JNumber(100).divide(new JNumber(10).subtract(3)).plan().arrSteps.length), '2');
	check('form decimal', new JNumber(120000).result(objForm.decimal), '120000');
	check('form standard', new JNumber(120000).result(objForm.standard), '1.2 x 10^5');
	check('form standard negative', new JNumber(-123456).result(objForm.standard), '-1.23456 x 10^5');
	check('form standard zero', new JNumber(0).result(objForm.standard), '0 x 10^0');
	check('form trits', new JNumber(-7).result(objForm.trits), '-+-');
	check('form number', String(new JNumber(5).result(objForm.number)), '5');
	check('form bytes round trip', new JNumber(new JNumber('123456789012345678901234567890').result(objForm.bytes)).toString(), '123456789012345678901234567890');
	check('form bytes negative round trip', new JNumber(new JNumber('-98765432109876543210').result(objForm.bytes)).toString(), '-98765432109876543210');
	check('result() is the instance', String(new JNumber(3).add(4).result() instanceof JNumber), 'true');

	// remainder and modPow against BigInt
	for (intI = 0; intI < 100; intI = intI + 1)
	{
		strA = randomDigits(1 + Math.floor(Math.random() * 40));
		strB = randomDigits(1 + Math.floor(Math.random() * 20));
		check('remainder ' + strA + ' ' + strB, new JNumber(strA).remainder(strB).result(1), String(BigInt(strA) % BigInt(strB)));
	}

	for (intI = 0; intI < 30; intI = intI + 1)
	{
		strA = randomDigits(1 + Math.floor(Math.random() * 30)).replace('-', '');
		strB = randomDigits(1 + Math.floor(Math.random() * 30)).replace('-', '');
		bigA = BigInt(randomDigits(1 + Math.floor(Math.random() * 30)).replace('-', '')) * 3n + 1n;
		check('modPow ' + strA + '^' + strB + ' mod ' + bigA, new JNumber(strA).modPow(strB, String(bigA)).toString(), String(bigPow(BigInt(strA), BigInt(strB), bigA)));
	}

	// callbacks and the poison / ghost policies
	check('callback sees the node result and context', (function()
	{
		var strSeen = '';
		var objResult = new JNumber(2).add(3, function(objX_a, objContext_a)
		{
			strSeen = objX_a.toString() + ' ' + objContext_a.strOp + ' ' + objContext_a.intStep + ' ' + objContext_a.arrPath.join('.') + ' ' + objContext_a.arrOperands[0].toString() + ',' + objContext_a.arrOperands[1].toString();
			return undefined;
		}).multiply(4).result();
		return strSeen + ' -> ' + objResult.toString();
	})(), '5 add 1 0 2,3 -> 20');
	check('callback replaces with a formula', new JNumber(2).add(3, function(objX_a) { return objX_a.multiply(10); }).multiply(4).result().toString(), '200');
	check('callback replaces with a plain value', new JNumber(2).add(3, function(objX_a) { return 1; }).multiply(4).result().toString(), '4');
	check('callback on an immediate', new JNumber(-4).abs(function(objX_a) { return objX_a.add(1); }).toString(), '5');
	check('callback type checked', threw(function() { new JNumber(1).add(2, 5); }), 'true');
	check('carry: poison flows, nothing stopped', (function() { var objX = new JNumber(5).mode({ divideByZero: true }).divide(0).add(7).result(); return objX.toString() + ' ' + String(objX.stoppedAt()); })(), '# null');
	check('stop: the tree ends at the node', JSON.stringify(new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' }).divide(0).add(7).result().stoppedAt()), '{"strOp":"divide","intStep":1,"arrPath":[0],"strMark":"#","strPolicy":"stop"}');
	check('abort: throws with the record', (function()
	{
		var strResult = 'no throw';
		try
		{
			new JNumber(5).mode({ divideByZero: true, onPoison: 'abort' }).divide(0).add(7).result();
		}
		catch (objError)
		{
			strResult = objError.objJNumberAbort.strOp + ' ' + objError.objJNumberAbort.strPolicy;
		}
		return strResult;
	})(), 'divide abort');
	check('stop intercepted: callback replaces the poison and the evaluation continues', (function() { var objX = new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' }).divide(0, function(objX_a) { return objX_a.isUndefined() ? 1 : undefined; }).add(7).result(); return objX.toString() + ' ' + String(objX.stoppedAt()); })(), '8 null');
	check('callback as a separate evaluation on the operands', new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' }).divide(0, function(objX_a, objContext_a) { return new JNumber(objContext_a.arrOperands[0]).multiply(1000).add(1); }).add(7).result().toString(), '5008');
	check('ghost carries by default', new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' }).divide(new JNumber(0).upTack()).add(7).result().toString(), '7');
	check('ghost stops under onGhost', new JNumber(5).mode({ divideByZero: true, onGhost: 'stop' }).divide(new JNumber(0).upTack()).add(7).result().stoppedAt().strMark, "#'");
	check('a callback on the right of a poison still fires', (function() { var intCount = 0; new JNumber(1).mode({ divideByZero: true }).divide(0).add(new JNumber(2).add(3, function() { intCount = intCount + 1; })).result(); return String(intCount); })(), '1');
	check('a callback above a poison still fires', (function() { var intCount = 0; new JNumber(1).mode({ divideByZero: true }).divide(0).multiply(4, function() { intCount = intCount + 1; }).result(); return String(intCount); })(), '1');
	check('plan sizes a poisoned tree as the best outcome and counts callbacks', (function() { var objPlan = new JNumber(5).mode({ divideByZero: true }).divide('#').add(7, function(objX_a) { return objX_a; }).plan(); return objPlan.arrSteps.length + ' ' + objPlan.arrSteps[0].intTritsOut + ' ' + objPlan.intUnknownSteps + ' ' + objPlan.arrSteps[1].strNote; })(), '2 4 1 callback: cost unknown');
	check('policy mode validated', threw(function() { new JNumber(1).mode({ onPoison: 'maybe' }); }), 'true');
	check('policies do not make operands mismatch', new JNumber(1).mode({ onPoison: 'stop' }).add(new JNumber(2).mode({ onPoison: 'abort', divideByZero: true })).result().toString(), '3');
	check('stoppedAt copies with the value', new JNumber(new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' }).divide(0).result()).stoppedAt().strOp, 'divide');

	check('a real over a pure infinitesimal throws (no infinite tier)', threw(function() { new JNumber(5).mode({ infinitesimal: true }).divide('0...1').result(); }), 'true');

	// proof(): a control vector a JControl runs; verify() on the machine; an edit to the program is caught where it runs
	check('a proof program lists every step with its claims, discharges and grants', (function()
	{
		var arrRows = new JNumber(5).add(3).divide(2).multiply(new JNumber(7).subtract(1)).proof();
		var strText = objMachine.proofText(arrRows);
		return arrRows.length + ' ' + String(strText.indexOf('step 2: divide of step 1 and literal 2') > 0) + ' ' + String(strText.indexOf('needs divisor nonzero: literal 2 is nonzero') > 0) + ' ' + String(strText.indexOf('grant') < 0);
	})(), '28 true true true');
	check('guarantees flow: a quotient of nonnegatives is nonnegative', (function()
	{
		var arrRows = new JNumber(5).add(3).divide(2).proof();
		return arrRows[arrRows.length - 1][3];
	})(), 'step 2 gives real, nonnegative');
	check('a divisor not known nonzero is granted, and the grant says so', (function()
	{
		var arrRows = new JNumber(5).divide(new JNumber(3).subtract(3)).proof();
		var strGrant = '';
		var intI = 0;
		for (intI = 0; intI < arrRows.length; intI = intI + 1)
		{
			if (arrRows[intI][0] === 'grant')
			{
				strGrant = arrRows[intI][2] + ' ' + arrRows[intI][3].substring(0, 24);
			}
		}
		return strGrant;
	})(), '2 assumed: divisor nonzero');
	check('divideByZero discharges the divisor by the mode', (function()
	{
		var arrRows = new JNumber(5).mode({ divideByZero: true }).divide(0).proof();
		var intGrants = 0;
		var intI = 0;
		for (intI = 0; intI < arrRows.length; intI = intI + 1)
		{
			intGrants = intGrants + ((arrRows[intI][0] === 'grant') ? 1 : 0);
		}
		return arrRows[0][2] + ' ' + intGrants + ' ' + objMachine.verify(arrRows).blnVerified;
	})(), '1 0 true');
	check('a callback leaves nothing guaranteed past it; the next step rests on a grant', (function()
	{
		var arrRows = new JNumber(5).add(3, function(objX_a) { return objX_a; }).divide(2).proof();
		var strAssume = '';
		var intI = 0;
		for (intI = 0; intI < arrRows.length; intI = intI + 1)
		{
			if (arrRows[intI][0] === 'assume')
			{
				strAssume = 'assume ' + arrRows[intI][2];
			}
		}
		return strAssume + ' | ' + arrRows[arrRows.length - 1][3] + ' | ' + arrRows[arrRows.length - 4][0] + ' ' + arrRows[arrRows.length - 4][2];
	})(), 'assume 0 | step 2 gives real | grant 1');
	check('the machine verifies the programs the number writes', [objMachine.verify(new JNumber(5).add(3).divide(2).multiply(new JNumber(7).subtract(1)).proof()).blnVerified, objMachine.verify(new JNumber(5).mode({ divideByZero: true }).divide(0).add(7).proof()).blnVerified, objMachine.verify(new JNumber(5).divide(new JNumber(3).subtract(3)).proof()).blnVerified].join(','), 'true,true,true');
	check('a value has a program of a claim and a store', new JNumber(9).proof().length + ' ' + new JNumber(9).proof()[1][3], '3 literal 9 is real, nonzero, nonnegative');
	check('the program reads as text', objMachine.proofText(new JNumber(5).add(3).proof()).split('\n')[7], '7: axiomAdd direct 1');
	check('a removed grant is caught at the step that needed it', (function()
	{
		var arrRows = new JNumber(5).divide(new JNumber(3).subtract(3)).proof();
		var arrEdited = [];
		var intI = 0;
		for (intI = 0; intI < arrRows.length; intI = intI + 1)
		{
			if (arrRows[intI][0] !== 'grant')
			{
				arrEdited.push(arrRows[intI]);
			}
		}
		return JSON.stringify(objMachine.verify(arrEdited));
	})(), '{"blnVerified":false,"intEntry":13,"strReason":"divide: divisor nonzero is not discharged"}');
	check('a literal edited to zero is caught where it is divided by', (function()
	{
		var arrRows = new JNumber(10).divide(2).proof();
		arrRows[3][2] = 0;
		return JSON.stringify(objMachine.verify(arrRows));
	})(), '{"blnVerified":false,"intEntry":8,"strReason":"divide: divisor nonzero is not discharged"}');
	check('a mode claimed by the program that the writer did not set is a different program', (function()
	{
		var arrRows = new JNumber(5).divide(new JNumber(3).subtract(3)).proof();
		var arrEdited = [];
		var intI = 0;
		arrRows[0][2] = 1;
		for (intI = 0; intI < arrRows.length; intI = intI + 1)
		{
			if (arrRows[intI][0] !== 'grant')
			{
				arrEdited.push(arrRows[intI]);
			}
		}
		return objMachine.verify(arrEdited).blnVerified + ' ' + objMachine.verify(new JNumber(5).divide(new JNumber(3).subtract(3)).proof()).blnVerified;
	})(), 'true true');
	check('the axioms are the number\'s own, extendable', String(typeof new JNumber(0).axioms.divide.fnGives === 'function' && new JNumber(0).axioms.divide.arrNeeds.length === 2), 'true');
	check('a machine given to the factory: verify() runs the proof on it', String(new JNumber(5, objMachine).add(3).divide(2).verify().blnVerified), 'true');
	check('a number without a machine cannot verify', threw(function() { new JNumber(5).add(3).verify(); }), 'true');
	check('a derived number carries the machine', String(new JNumber(5, objMachine).add(1).result().verify().blnVerified) + ' ' + new JNumber(5, objMachine).divmod(2).objQuotient.verify().blnVerified + ' ' + new JNumber(0, objMachine).functions.random(3).verify().blnVerified, 'true true true');

	// the base operations added from the TODO
	check('lcm', new JNumber(4).lcm(6).toString() + ' ' + new JNumber(0).lcm(5).toString() + ' ' + new JNumber(-4).lcm(6).toString(), '12 0 12');
	check('pow', new JNumber(3).pow(10).toString() + ' ' + new JNumber(2).pow(0).toString() + ' ' + new JNumber(-2).pow(3).toString() + ' ' + new JNumber(2).pow(100).toString(), '59049 1 -8 1267650600228229401496703205376');
	check('pow rejects a fraction or a negative', threw(function() { new JNumber(2).pow(-1); }) + threw(function() { new JNumber(2).pow(1.5); }), 'truetrue');
	check('root', [new JNumber(1000).root(3), new JNumber(1001).root(3), new JNumber(999).root(3), new JNumber(-27).root(3), new JNumber(-28).root(3), new JNumber(0).root(5), new JNumber(2).pow(200).root(4)].join(','), '10,10,9,-3,-4,0,' + String(BigInt(2) ** BigInt(50)));
	check('an even root of a negative throws', threw(function() { new JNumber(-4).root(2); }), 'true');
	check('log', new JNumber(1000).log(10).toString() + ' ' + new JNumber(999).log(10).toString() + ' ' + new JNumber(1).log(2).toString() + ' ' + new JNumber(1024).log(2).toString() + ' ' + new JNumber(1023).log(2).toString(), '3 2 0 10 9');
	check('log of zero throws', threw(function() { new JNumber(0).log(2); }), 'true');
	check('factorial', new JNumber(20).factorial().toString() + ' ' + new JNumber(0).factorial().toString() + ' ' + new JNumber(30).factorial().toString(), '2432902008176640000 1 265252859812191058636308480000000');
	check('binomial', [new JNumber(10).binomial(3), new JNumber(5).binomial(7), new JNumber(50).binomial(25), new JNumber(7).binomial(0)].join(','), '120,0,126410606437752,1');
	check('primorial', new JNumber(13).primorial().toString() + ' ' + new JNumber(1).primorial().toString(), '30030 1');
	check('modInverse', new JNumber(3).modInverse(11).toString() + ' ' + new JNumber(-3).modInverse(11).toString() + ' ' + new JNumber(17).modInverse(3120).toString(), '4 7 2753');
	check('modInverse with a shared factor throws', threw(function() { new JNumber(5).modInverse(10); }), 'true');
	check('isSquare', [new JNumber(49).isSquare(), new JNumber(50).isSquare(), new JNumber(0).isSquare(), new JNumber(-4).isSquare(), new JNumber('152415787532388367501905199875019052100').isSquare()].join(','), 'true,false,true,false,true');
	check('isPowerOf', [new JNumber(81).isPowerOf(3), new JNumber(80).isPowerOf(3), new JNumber(1).isPowerOf(7), new JNumber(0).isPowerOf(2), new JNumber(1024).isPowerOf(2)].join(','), 'true,false,true,false,true');
	check('digitSum and digitCount', new JNumber(-1234).digitSum(10).toString() + ' ' + new JNumber(1234).digitCount(10) + ' ' + new JNumber(255).digitSum(16).toString() + ' ' + new JNumber(0).digitCount(10) + ' ' + new JNumber(255).digitCount(2), '10 4 30 1 8');
	check('tritCount, tritSum, tritLength', new JNumber(13).tritCount() + ' ' + new JNumber(13).tritSum() + ' ' + new JNumber(13).tritLength() + ' ' + new JNumber(0).tritLength() + ' ' + new JNumber(-13).tritSum() + ' ' + new JNumber(8).tritSum(), '3 3 3 0 -3 0');
	check('divmod', (function() { var objD = new JNumber(-17).divmod(5); return objD.objQuotient.toString() + ' ' + objD.objRemainder.toString(); })() + ' ' + (function() { var objD = new JNumber(17).divmod(5); return objD.objQuotient.toString() + ' ' + objD.objRemainder.toString(); })(), '-3 -2 3 2');
	check('divmod by zero throws', threw(function() { new JNumber(1).divmod(0); }), 'true');
	check('jacobi', [new JNumber(1001).jacobi(9907), new JNumber(2).jacobi(15), new JNumber(3).jacobi(9), new JNumber(1).jacobi(1)].join(','), '-1,1,0,1');
	check('jacobi needs an odd positive n', threw(function() { new JNumber(3).jacobi(8); }), 'true');
	check('isProbablePrime with chosen witnesses', [new JNumber(561).isProbablePrime([2]), new JNumber(2047).isProbablePrime([2]), new JNumber(2047).isProbablePrime([2, 3]), new JNumber(97).isProbablePrime([2]), new JNumber('2305843009213693951').isProbablePrime([2, 3, 5, 7, 11, 13]), new JNumber(1).isProbablePrime([2]), new JNumber(2).isProbablePrime([2])].join(','), 'false,true,false,true,true,false,true');
	check('functions.random gives the trits asked, the top trit nonzero', (function()
	{
		var objR = new JNumber(0).functions.random(20);
		return objR.tritLength() + ' ' + new JNumber(0).functions.random(1).tritLength() + ' ' + new JNumber(0).functions.random(300).tritLength() + ' ' + String(objR.isZero());
	})(), '20 1 300 false');

	check('gcd', new JNumber(462).gcd(1071).toString() + ' ' + new JNumber(-12).gcd(18).toString() + ' ' + new JNumber(0).gcd(7).toString(), '21 6 7');

	for (intI = 0; intI < 50; intI = intI + 1)
	{
		strA = randomDigits(1 + Math.floor(Math.random() * 40));
		strB = randomDigits(1 + Math.floor(Math.random() * 40));
		check('gcd ' + strA + ' ' + strB, new JNumber(strA).gcd(strB).toString(), String(bigGcd(BigInt(strA), BigInt(strB))));
	}

	// divideByZero: the tables of the paper's section 3 and its examples
	blnThrew = false;

	try
	{
		new JNumber(1).divide(0).result();
	}
	catch (objError)
	{
		blnThrew = true;
	}

	check('divideByZero off throws', String(blnThrew), 'true');
	check('x/0 poison', dz(1).divide(0).result(1), '#');
	check("(x/0)' ghost", dz(1).divide(new JNumber(0).upTack()).result(1), "#'");
	check('r + poison', dz(5).add('#').result(1), '#');
	check('r x poison', dz(5).multiply('#').result(1), '#');
	check('r - poison', dz(5).subtract('#').result(1), '#');
	check('r / poison', dz(5).divide('#').result(1), '#');
	check('poison / r', dz('#').divide(5).result(1), '#');
	check('poison / 0', dz('#').divide(0).result(1), '#');
	check('poison + poison', dz('#').add('#').result(1), '#');
	check('poison + ghost', dz('#').add("#'").result(1), '#');
	check('r + ghost', dz(5).add("#'").result(1), '5');
	check('r - ghost', dz(5).subtract("#'").result(1), '5');
	check('ghost + ghost', dz("#'").add("#'").result(1), "#'");
	check('r x ghost', dz(5).multiply("#'").result(1), "#'");
	check('0 + ghost', dz(0).add("#'").result(1), '0');
	check('r / ghost is poison', dz(5).divide("#'").result(1), '#');
	check('ghost / r', dz("#'").divide(5).result(1), "#'");
	check('ghost / 0 stays ghost', dz("#'").divide(0).result(1), "#'");
	check('isUndefined ghost', String(dz("#'").isUndefined()), 'true');
	check('isUndefined 0', String(dz(0).isUndefined()), 'false');
	check('fallback (x/y)\' + c', dz(10).divide(new JNumber(0).upTack()).add(42).result(1), '42');
	check('gate c=0', dz(7).multiply(dz(new JNumber(0).upTack()).divide(new JNumber(0).upTack())).result(1), "#'");
	check('gate c=3', dz(7).multiply(dz(new JNumber(3).upTack()).divide(new JNumber(3).upTack())).result(1), '7');
	check('deferred trigger', dz(100).divide(new JNumber(new JNumber(7).subtract(7).result()).upTack()).result(1), "#'");
	check('downTack overrides', dz(1).divide(new JNumber(0).upTack().downTack()).result(1), '#');
	check('plan sizes a poisoned tree as the best outcome', String(dz(5).add(dz('#')).multiply(99).plan().arrSteps[1].intBytes > 0), 'true');

	// infinitesimal: the paper's Appendix D and E
	check('D.1 1 + 1', inf(1).add(1).result(1), '2');
	check('D.1 1 + 1...1', inf(1).add('1...1').result(1), '2...1');
	check('D.1 1...1 + 1...1', inf('1...1').add('1...1').result(1), '2...2');
	check('D.1 1...1 + 1...2', inf('1...1').add('1...2').result(1), '2...3');
	check('D.2 2 - 1', inf(2).subtract(1).result(1), '1');
	check('D.2 2 - 1...1', inf(2).subtract('1...1').result(1), '1.-.1');
	check('D.2 1...2 - 1...1', inf('1...2').subtract('1...1').result(1), '0...1');
	check('D.3 1...1 x 1...1', inf('1...1').multiply('1...1').result(1), '1...1');
	check('D.3 1...1 x 1...2', inf('1...1').multiply('1...2').result(1), '1...2');
	check('5.3 ...3 x ...3', inf('0...3').multiply('0...3').result(1), '0...9');
	check('5.3 ...9 x ...9', inf('0...9').multiply('0...9').result(1), '8...1');
	check('D.4 1 / 1...1', inf(1).divide('1...1').result(1), '1.-.1');
	check('D.4 1...2 / 1...1', inf('1...2').divide('1...1').result(1), '1...2');
	check('5.1 1...9 ++...1 carries', inf('1...9').add('0...1').result(1), '2');
	check('5.2 1.-.9 --...1 carries', inf('1.-.9').subtract('0...1').result(1), '0');
	check('promotion keeps nudges', inf('1...1[2]').subtract('0...1').result(1), '1...1[2]');
	check('nudgePositive from exact', inf(1).nudgePositive().toString(), '1...1');
	check('nudgePositive again', inf(1).nudgePositive().nudgePositive().toString(), '1...1[1]');
	check('nudgeBack', inf('1...1[2]').nudgeBack().toString(), '1...1[1]');
	check('elevateUp', inf('1...1').elevateUp().toString(), '1...2');
	check('C.4 1...9 elevateUp', inf('1...9').elevateUp().toString(), '2');
	check('C.4 1...1[3] elevateDown', inf('1...1[3]').elevateDown().toString(), '1...1');
	check('C.4 1...1 elevateDown', inf('1...1').elevateDown().toString(), '1');
	check('E.1 1 < 1...1', String(inf(1).lessThan('1...1')), 'true');
	check('E.1 1...1 < 1...2', String(inf('1...1').lessThan('1...2')), 'true');
	check('E.1 1...1[2] > 1...1[1]', String(inf('1...1[2]').greaterThan('1...1[1]')), 'true');
	check('E.1 1.-.1 < 1', String(inf('1.-.1').lessThan(1)), 'true');
	check('E.2 equal', String(inf('1...2[3]').equal('1...2[3]')), 'true');
	check('standardPart', inf('6...3[2]').standardPart().toString(), '6');
	check('0/0 seam', new JNumber('0...1').mode({ infinitesimal: true, divideByZero: true }).divide(new JNumber('0...9').upTack()).result(1), "#'");
	check('nudges are unbounded', inf('1...1[99999999999999999999]').add('0...1[1]').result(1), '1...2[100000000000000000000]');
	check('radix 3', inf('1...2').radix(3).add('0...1').result(1), '2');

	// negativePrimes and the prime functions
	check('37 prime', String(new JNumber(37).isPrime()), 'true');
	check('-37 not prime off', String(new JNumber(-37).isPrime()), 'false');
	check('-37 prime on', String(np(-37).isPrime()), 'true');
	check('1 not prime', String(new JNumber(1).isPrime()), 'false');
	check('2 prime', String(new JNumber(2).isPrime()), 'true');
	check('561 Carmichael', String(new JNumber(561).isPrime()), 'false');
	check('factorCount 7', String(new JNumber(7).factorCount()), '2');
	check('factorCount 7 on', String(np(7).factorCount()), '4');
	check('factorCount 12', String(new JNumber(12).factorCount()), '6');
	check('primeSet', np(37).primeSet() + ' ' + np(-37).primeSet() + ' ' + np(36).primeSet() + ' ' + new JNumber(-37).primeSet(), 'P negP none none');
	check('primeIndex 37', String(new JNumber(37).primeIndex()), '12');
	check('primeIndex -37', String(np(-37).primeIndex()), '12');
	check('nthPrime 12', new JNumber(0).nthPrime(12).toString(), '37');
	check('nthPrime -12', np(0).nthPrime(-12).toString(), '-37');
	check('2^89-1 prime', String(new JNumber('618970019642690137449562111').isPrime()), 'true');
	check('2^127-1 prime', String(new JNumber('170141183460469231731687303715884105727').isPrime()), 'true');
	check('2^67-1 composite', String(new JNumber('147573952589676412927').isPrime()), 'false');
	check('3825123056546413051 strong pseudoprime', String(new JNumber('3825123056546413051').isPrime()), 'false');

	console.log('passed ' + g_intPassed + ', failed ' + g_intFailed);
}

function bigPow(bigBase_a, bigExponent_a, bigModulus_a)
{
	var bigResult = 1n;
	var bigBase = bigBase_a % bigModulus_a;
	var bigExponent = bigExponent_a;

	while (bigExponent > 0n)
	{
		if (bigExponent % 2n === 1n)
		{
			bigResult = (bigResult * bigBase) % bigModulus_a;
		}

		bigBase = (bigBase * bigBase) % bigModulus_a;
		bigExponent = bigExponent / 2n;
	}

	return bigResult;
}

function dz(varValue_a)
{
	return new JNumber(varValue_a).mode({ divideByZero: true });
}

function expected(strOp_a, bigA_a, bigB_a)
{
	var bigResult = 0n;

	if (strOp_a === 'add')
	{
		bigResult = bigA_a + bigB_a;
	}
	else if (strOp_a === 'subtract')
	{
		bigResult = bigA_a - bigB_a;
	}
	else if (strOp_a === 'multiply')
	{
		bigResult = bigA_a * bigB_a;
	}
	else
	{
		bigResult = bigA_a / bigB_a;
	}

	return bigResult;
}

loadLibrary(['jnumber.js', 'jmatrix.js', 'jcontrol.js']);
run();
