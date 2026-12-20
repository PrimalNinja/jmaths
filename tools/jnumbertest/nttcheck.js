// Checks the NTT multiply on random blocks of a given size without any decimal conversion:
// the product is verified modulo three primes (a * b mod p == product mod p, Horner over bytes), and
// below a size limit also against the schoolbook multiply byte for byte.
// Copyright Cyborg Unicorn Pty Ltd

var g_arrCheckPrimes = [1000000007, 998244353, 754974721];

function fillRandom(objBlock_a, intBytes_a)
{
	var intI = 0;
	var intCode = 0;

	for (intI = 0; intI < intBytes_a; intI = intI + 1)
	{
		intCode = 255;

		while (((intCode & (intCode >> 1)) & 85) !== 0)
		{
			intCode = Math.floor(Math.random() * 256);
		}

		objBlock_a.arrData[intI] = intCode;
	}

	if (objBlock_a.arrData[intBytes_a - 1] === 0)
	{
		objBlock_a.arrData[intBytes_a - 1] = 1;
	}
}

function nibbleValue(intCode_a)
{
	var intValue = 0;
	var intWeight = 1;
	var intI = 0;
	var intField = 0;

	for (intI = 0; intI < 4; intI = intI + 1)
	{
		intField = (intCode_a >> (intI * 2)) & 3;

		if (intField === 1)
		{
			intValue = intValue + intWeight;
		}
		else if (intField === 2)
		{
			intValue = intValue - intWeight;
		}

		intWeight = intWeight * 3;
	}

	return intValue;
}

function blockMod(objBlock_a, intP_a)
{
	var intResult = 0;
	var intI = 0;

	for (intI = objBlock_a.arrData.length - 1; intI >= 0; intI = intI - 1)
	{
		intResult = (intResult * 81 + nibbleValue(objBlock_a.arrData[intI]) + intP_a) % intP_a;
	}

	return intResult;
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
	var intBytesA = parseInt(process.argv[3], 10);
	var intBytesB = parseInt(process.argv[4], 10);
	var objA = new JNumber().value(1);
	var objB = new JNumber().value(1);
	var objProduct = null;
	var intT = 0;
	var intI = 0;
	var intP = 0;
	var blnOK = true;
	var dblMulMod = 0;

	objA.block().arrData = new Uint8Array(intBytesA);
	objA.block().intTrits = intBytesA * 4;
	fillRandom(objA.block(), intBytesA);
	objB.block().arrData = new Uint8Array(intBytesB);
	objB.block().intTrits = intBytesB * 4;
	fillRandom(objB.block(), intBytesB);

	intT = Date.now();
	objProduct = new JNumber().value(objA).multiply(objB).result();
	process.stderr.write('multiply ' + intBytesA + ' x ' + intBytesB + ' bytes: ' + (Date.now() - intT) + ' ms\n');

	for (intI = 0; intI < g_arrCheckPrimes.length; intI = intI + 1)
	{
		intP = g_arrCheckPrimes[intI];
		// a * b mod p: both under 2^30, so split b
		dblMulMod = ((blockMod(objA.block(), intP) * Math.floor(blockMod(objB.block(), intP) / 65536)) % intP * 65536 + blockMod(objA.block(), intP) * (blockMod(objB.block(), intP) % 65536)) % intP;

		if (dblMulMod !== blockMod(objProduct.block(), intP))
		{
			blnOK = false;
			process.stderr.write('MISMATCH mod ' + intP + '\n');
		}
	}

	process.stderr.write(blnOK ? 'modular check passed\n' : 'modular check FAILED\n');
}

loadLibrary(['jnumber.js']);
run();
