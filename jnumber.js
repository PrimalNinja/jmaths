// JNumber: fluent arbitrary-size integer. Balanced ternary, 4 trits per byte.
// Copyright Cyborg Unicorn Pty Ltd

// The value is a packed trit block. All arithmetic is done on the FPU: a window of the block (12 trits, 3 bytes:
// a limb) is read out as a double, worked on exactly, and packed back. 12 trits because every intermediate the
// code forms (limb sums with carry, limb products, column sums of up to 100000 products) stays under 2^53.
// Large multiplies go through a number-theoretic transform (see README.md).
//
// Nothing is calculated until result(): the operations build a plan, a tree whose operands may themselves be
// plans. plan() sizes the tree, guard() sizes it against a limit, result() evaluates it. result(form) returns
// a view of the value: g_objJNumberForm. functions (sin, cos, tan, exp, log, sqrt, pi, random) and axioms are
// objects on each instance, extended by assignment; proof() writes the plan's axioms as a program for JControl
// to run. A number stands alone: it never knows what matrix or tree it is in, and this file needs nothing else.
//
// Three optional extensions, each off by default and switched on per instance with mode():
//   divideByZero   - x / 0 is a value: poison (#) consumes everything it touches, ghost (#') steps aside.
//                    The policy is a mark on the denominator: upTack(x) / .upTack() for the ghost,
//                    downTack(x) / .downTack() for the poison, unmarked is poison.
//   infinitesimal  - a value carries an offset, an elevation and a nudge count: 1...2[3] notation.
//   negativePrimes - -7 is a prime (of negP), a prime has four factors, primeIndex counts outward from -2.

var g_objJNumberForm = { raw: 0, decimal: 1, standard: 2, trits: 3, number: 4, bytes: 5 };
var g_arrJNumberPack = null;		// the shared pack table, built by the first instance
var g_arrJNumberUnpack = null;
var g_intJNumberSieveLimit = 10000000;
var g_arrJNumberSieve = null;	// 1 where the index is prime, built once, shared by every instance

// JNumber(value, machine): the value is a JS number, a decimal string, a Uint8Array of packed trits or another
// JNumber; the machine is the JControl its proofs run on (verify()), carried to the numbers it makes. Either may
// be left out: new JNumber(), new JNumber(5), new JNumber(5, objMachine), new JNumber(objMachine) - a value is
// told from a machine by what it is
/** @constructor */
function JNumber(varValue_a, objMachine_a)
{
	var m_objThis = this;
	var m_objMachine = null;	// the JControl this number's proofs run on, or null
	var m_varInitial;	// the value given to the constructor, if one was

	var m_objValue = null;		// { objBlock, strState, blnGhost, intOffset, intElevation, objNudges }
	var m_objPlan = null;		// root node of the pending plan, or null when the value is current
	var m_objMode = { divideByZero: false, infinitesimal: false, negativePrimes: false, onPoison: 'carry', onGhost: 'carry' };
	var m_objStoppedAt = null;	// where the last result() stopped or aborted: { strOp, intStep, arrPath, strMark, strPolicy }, or null
	var m_intRadix = 10;		// infinitesimal elevations per unit of the base

	var m_intLimb = 531441;		// 3^12: one limb is 12 trits, 3 bytes
	var m_intHalfLimb = 265720;	// largest balanced limb value, (3^12 - 1) / 2
	var m_intNibble = 81;		// 3^4: one byte is 4 trits
	var m_intChunk = 1000000000;	// decimal digits are moved 9 at a time
	var m_intMaxRows = 100000;	// multiply rows accumulated before a carry pass
	var m_intMaxNumber = 9007199254740991;
	var m_intNTTMinBytes = 32768;		// operands below this many bytes multiply schoolbook (crossover measured on Node 22)
	var m_intNTTMaxLength = 16777216;	// 2^24 coefficients per transform; longer operands are multiplied in pieces
	var m_intNTTPiece = 8388608;		// 2^23 bytes per piece when split

	// NTT primes p = k * 2^26 + 1 with a primitive root each; products of two residues are done in halves so
	// nothing passes 2^48. Coefficients (one per byte, -40..40 convolved) are reconstructed symmetrically.
	var m_arrPrimes = [2013265921, 1811939329];
	var m_arrRoots = [31, 13];

	// Miller-Rabin witnesses: the first set is deterministic below 3.3e24, the full set is 26 rounds beyond
	var m_arrWitnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101];

	var m_arrPack = null;	// balanced nibble value + 40 -> byte code (shared by every instance, built once)
	var m_arrUnpack = null;	// byte code -> balanced nibble value

	// private

	// fires a callback after an operation done at once: it gets this JNumber and a context, and may return a
	// replacement (a JNumber, evaluated here if it carries a plan, or anything number() takes)
	function afterImmediate(strOp_a, fnAfter_a)
	{
		var varReturned = null;

		if (fnAfter_a !== undefined)
		{
			if (typeof fnAfter_a !== 'function')
			{
				throw new Error('JNumber: ' + strOp_a + ' callback must be a function');
			}

			varReturned = fnAfter_a(m_objThis, { strOp: strOp_a, intStep: 0, arrPath: [], arrOperands: [] });

			if (varReturned !== undefined)
			{
				m_objValue = valueFromReturned(varReturned);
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

	function blockAbs(objBlock_a)
	{
		var objResult = null;

		if (blockSign(objBlock_a) < 0)
		{
			objResult = blockNegate(objBlock_a);
		}
		else
		{
			objResult = blockCopy(objBlock_a);
		}

		return objResult;
	}

	function blockAdd(objA_a, objB_a, intSign_a)
	{
		var intLimbs = Math.max(limbCount(objA_a), limbCount(objB_a)) + 1;
		var objResult = blockNew(intLimbs * 12);
		var intI = 0;
		var intSum = 0;
		var intCarry = 0;

		for (intI = 0; intI < intLimbs; intI = intI + 1)
		{
			intSum = limbGet(objA_a, intI) + limbGet(objB_a, intI) * intSign_a + intCarry;
			intCarry = Math.round(intSum / m_intLimb);
			limbSet(objResult, intI, intSum - intCarry * m_intLimb);
		}

		if (intCarry !== 0)
		{
			throw new Error('JNumber: add overflow');
		}

		return blockNormalise(objResult);
	}

	function blockCompare(objA_a, objB_a)
	{
		return blockSign(blockAdd(objA_a, objB_a, -1));
	}

	function blockCopy(objBlock_a)
	{
		var objResult = { arrData: new Uint8Array(objBlock_a.arrData), intTrits: objBlock_a.intTrits };

		return objResult;
	}

	function blockDivide(objA_a, objB_a)
	{
		var intSignA = blockSign(objA_a);
		var intSignB = blockSign(objB_a);
		var arrDiv = blockToLimbs(blockAbs(objB_a));
		var arrRem = null;
		var arrQuot = null;
		var objAbsA = blockAbs(objA_a);
		var objAbsB = null;
		var objRem = null;
		var objQuot = null;
		var intA = limbCount(objAbsA);
		var intB = arrDiv.length;
		var dblDivWindow = 0;
		var dblRemWindow = 0;
		var intQ = 0;
		var intP = 0;
		var intJ = 0;

		if (intSignB === 0)
		{
			throw new Error('JNumber: division by zero');
		}

		if (intB === 0 || intA < intB)
		{
			objQuot = blockNew(0);
			objRem = blockCopy(objA_a);
		}
		else
		{
			arrRem = new Float64Array(intA + 2);
			arrRem.set(blockToLimbs(objAbsA));
			arrQuot = new Float64Array(intA - intB + 2);
			dblDivWindow = arrDiv[intB - 1] * m_intLimb + limbAt(arrDiv, intB - 2) + limbAt(arrDiv, intB - 3) / m_intLimb;

			for (intP = intA - intB + 1; intP >= 0; intP = intP - 1)
			{
				dblRemWindow = arrRem[intP + intB] * m_intLimb * m_intLimb + arrRem[intP + intB - 1] * m_intLimb + limbAt(arrRem, intP + intB - 2);
				intQ = Math.round(dblRemWindow / dblDivWindow);

				if (intQ !== 0)
				{
					for (intJ = 0; intJ < intB; intJ = intJ + 1)
					{
						arrRem[intP + intJ] = arrRem[intP + intJ] - intQ * arrDiv[intJ];
					}

					// the window's top limb is one past the operand on the first position: normalise within the array
					limbsNormalise(arrRem, intP, Math.min(intP + intB + 1, arrRem.length - 1));
					arrQuot[intP] = intQ;
				}
				else
				{
					doNothing();
				}
			}

			limbsNormalise(arrRem, 0, arrRem.length - 1);
			objRem = blockFromLimbs(arrRem);
			objQuot = blockFromLimbs(arrQuot);
			objAbsB = blockFromLimbs(arrDiv);

			// the estimates leave |rem| within a limb or so of |b|: settle to 0 <= rem < |b|
			while (blockSign(objRem) < 0)
			{
				objRem = blockAdd(objRem, objAbsB, 1);
				objQuot = blockAdd(objQuot, blockFromNumber(1), -1);
			}

			while (blockCompare(objRem, objAbsB) >= 0)
			{
				objRem = blockAdd(objRem, objAbsB, -1);
				objQuot = blockAdd(objQuot, blockFromNumber(1), 1);
			}

			if (intSignA * intSignB < 0)
			{
				objQuot = blockNegate(objQuot);
			}
			else
			{
				doNothing();
			}

			if (intSignA < 0)
			{
				objRem = blockNegate(objRem);
			}
			else
			{
				doNothing();
			}
		}

		return { objQuotient: objQuot, objRemainder: objRem };
	}

	// a block from packed trit bytes (the bytes form of result()), least significant byte first
	function blockFromBytes(arrBytes_a)
	{
		var objResult = { arrData: new Uint8Array(arrBytes_a.length + 1), intTrits: arrBytes_a.length * 4 };
		var intI = 0;

		for (intI = 0; intI < arrBytes_a.length; intI = intI + 1)
		{
			if (((arrBytes_a[intI] & (arrBytes_a[intI] >> 1)) & 85) !== 0)
			{
				throw new Error('JNumber: not a packed trit byte: ' + arrBytes_a[intI]);
			}

			objResult.arrData[intI] = arrBytes_a[intI];
		}

		return blockNormalise(objResult);
	}

	function blockFromLimbs(arrLimbs_a)
	{
		var objResult = blockNew(arrLimbs_a.length * 12 + 12);
		var intI = 0;
		var intSum = 0;
		var intCarry = 0;

		for (intI = 0; intI < arrLimbs_a.length; intI = intI + 1)
		{
			intSum = arrLimbs_a[intI] + intCarry;
			intCarry = Math.round(intSum / m_intLimb);
			limbSet(objResult, intI, intSum - intCarry * m_intLimb);
		}

		limbSet(objResult, arrLimbs_a.length, intCarry);

		if (Math.abs(intCarry) > m_intHalfLimb)
		{
			throw new Error('JNumber: limb overflow');
		}

		return blockNormalise(objResult);
	}

	function blockFromNumber(varNumber_a)
	{
		var arrLimbs = [];
		var intN = varNumber_a;
		var intCarry = 0;

		if (typeof varNumber_a !== 'number' || !isFinite(varNumber_a) || varNumber_a % 1 !== 0)
		{
			throw new Error('JNumber: not an integer: ' + varNumber_a);
		}

		if (Math.abs(varNumber_a) > m_intMaxNumber)
		{
			throw new Error('JNumber: number is not exact; pass it as a string');
		}

		while (intN !== 0)
		{
			intCarry = Math.round(intN / m_intLimb);
			arrLimbs.push(intN - intCarry * m_intLimb);
			intN = intCarry;
		}

		return blockFromLimbs(arrLimbs);
	}

	function blockFromString(strNumber_a)
	{
		var objResult = null;
		var strDigits = strNumber_a;
		var blnNegative = false;
		var intI = 0;
		var intFirst = 0;

		if (!isDecimalText(strNumber_a))
		{
			throw new Error('JNumber: not a decimal integer string: ' + strNumber_a);
		}

		if (strDigits.charAt(0) === '-')
		{
			blnNegative = true;
			strDigits = strDigits.substring(1);
		}

		// first chunk takes the odd leading digits so the rest are whole chunks of 9
		intFirst = strDigits.length % 9;

		if (intFirst === 0)
		{
			intFirst = 9;
		}

		objResult = blockFromNumber(parseInt(strDigits.substring(0, intFirst), 10));

		for (intI = intFirst; intI < strDigits.length; intI = intI + 9)
		{
			objResult = blockScale(objResult, m_intChunk, parseInt(strDigits.substring(intI, intI + 9), 10));
		}

		if (blnNegative)
		{
			objResult = blockNegate(objResult);
		}

		return objResult;
	}

	// a block from an array of balanced trits, least significant first
	function blockFromTrits(arrTrits_a)
	{
		var objResult = blockNew(arrTrits_a.length);
		var intI = 0;
		var intNibble = 0;
		var intJ = 0;

		for (intI = 0; intI < arrTrits_a.length; intI = intI + 4)
		{
			intNibble = 0;

			for (intJ = 3; intJ >= 0; intJ = intJ - 1)
			{
				intNibble = intNibble * 3 + ((intI + intJ < arrTrits_a.length) ? arrTrits_a[intI + intJ] : 0);
			}

			objResult.arrData[intI >> 2] = m_arrPack[intNibble + 40];
		}

		return blockNormalise(objResult);
	}

	function blockIsZero(objBlock_a)
	{
		return objBlock_a.intTrits === 0;
	}

	function blockMultiply(objA_a, objB_a)
	{
		var objResult = null;
		var intBytesA = bytesFor(objA_a.intTrits);
		var intBytesB = bytesFor(objB_a.intTrits);

		if (objA_a.intTrits === 0 || objB_a.intTrits === 0)
		{
			objResult = blockNew(0);
		}
		else if (Math.min(intBytesA, intBytesB) < m_intNTTMinBytes)
		{
			objResult = blockMultiplySchoolbook(objA_a, objB_a);
		}
		else
		{
			objResult = blockMultiplyNTT(objA_a, objB_a);
		}

		return objResult;
	}

	function blockMultiplyNTT(objA_a, objB_a)
	{
		var intBytesA = bytesFor(objA_a.intTrits);
		var intBytesB = bytesFor(objB_a.intTrits);
		var intPiecesA = Math.ceil(intBytesA / m_intNTTPiece);
		var intPiecesB = Math.ceil(intBytesB / m_intNTTPiece);
		var arrCoef = new Float64Array(intBytesA + intBytesB);
		var arrConv = null;
		var objResult = blockNew((intBytesA + intBytesB + 1) * 4);
		var intI = 0;
		var intJ = 0;
		var intK = 0;
		var intOffset = 0;
		var intLenA = 0;
		var intLenB = 0;
		var dblSum = 0;
		var dblCarry = 0;

		for (intI = 0; intI < intPiecesA; intI = intI + 1)
		{
			intLenA = Math.min(m_intNTTPiece, intBytesA - intI * m_intNTTPiece);

			for (intJ = 0; intJ < intPiecesB; intJ = intJ + 1)
			{
				intLenB = Math.min(m_intNTTPiece, intBytesB - intJ * m_intNTTPiece);
				arrConv = nttConvolve(objA_a.arrData, intI * m_intNTTPiece, intLenA, objB_a.arrData, intJ * m_intNTTPiece, intLenB);
				intOffset = (intI + intJ) * m_intNTTPiece;

				for (intK = 0; intK < intLenA + intLenB - 1; intK = intK + 1)
				{
					arrCoef[intOffset + intK] = arrCoef[intOffset + intK] + arrConv[intK];
				}
			}
		}

		for (intK = 0; intK < arrCoef.length; intK = intK + 1)
		{
			dblSum = arrCoef[intK] + dblCarry;
			dblCarry = Math.round(dblSum / m_intNibble);
			objResult.arrData[intK] = m_arrPack[dblSum - dblCarry * m_intNibble + 40];
		}

		if (Math.abs(dblCarry) > 40)
		{
			throw new Error('JNumber: NTT carry out of range');
		}

		objResult.arrData[arrCoef.length] = m_arrPack[dblCarry + 40];

		return blockNormalise(objResult);
	}

	function blockMultiplySchoolbook(objA_a, objB_a)
	{
		var arrA = blockToLimbs(objA_a);
		var arrB = blockToLimbs(objB_a);
		var arrAcc = new Float64Array(arrA.length + arrB.length + 1);
		var intI = 0;
		var intJ = 0;
		var intRows = 0;
		var dblB = 0;

		for (intI = 0; intI < arrB.length; intI = intI + 1)
		{
			dblB = arrB[intI];

			if (dblB !== 0)
			{
				for (intJ = 0; intJ < arrA.length; intJ = intJ + 1)
				{
					arrAcc[intI + intJ] = arrAcc[intI + intJ] + arrA[intJ] * dblB;
				}

				intRows = intRows + 1;

				if (intRows === m_intMaxRows)
				{
					limbsNormalise(arrAcc, 0, arrAcc.length - 1);
					intRows = 0;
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

		return blockFromLimbs(arrAcc);
	}

	function blockNegate(objBlock_a)
	{
		var objResult = blockNew(objBlock_a.intTrits);
		var intI = 0;

		for (intI = 0; intI < objBlock_a.arrData.length; intI = intI + 1)
		{
			objResult.arrData[intI] = m_arrPack[40 - m_arrUnpack[objBlock_a.arrData[intI]]];
		}

		return objResult;
	}

	function blockNew(intTrits_a)
	{
		return { arrData: new Uint8Array(bytesFor(intTrits_a)), intTrits: intTrits_a };
	}

	function blockNormalise(objBlock_a)
	{
		var intByte = objBlock_a.arrData.length - 1;
		var intNibble = 0;

		while (intByte >= 0 && objBlock_a.arrData[intByte] === 0)
		{
			intByte = intByte - 1;
		}

		if (intByte < 0)
		{
			objBlock_a.intTrits = 0;
		}
		else
		{
			intNibble = Math.abs(m_arrUnpack[objBlock_a.arrData[intByte]]);
			objBlock_a.intTrits = intByte * 4 + 1;

			while (intNibble > 1)
			{
				intNibble = Math.round(intNibble / 3);
				objBlock_a.intTrits = objBlock_a.intTrits + 1;
			}
		}

		return objBlock_a;
	}

	// objBlock_a mod intDivisor_a for a small positive divisor, as a non-negative integer; the block is not changed
	function blockRemainderSmall(objBlock_a, intDivisor_a)
	{
		var intRemainder = 0;
		var intI = 0;

		for (intI = limbCount(objBlock_a) - 1; intI >= 0; intI = intI - 1)
		{
			intRemainder = ((intRemainder * m_intLimb + limbGet(objBlock_a, intI)) % intDivisor_a + intDivisor_a) % intDivisor_a;
		}

		return intRemainder;
	}

	function blockScale(objBlock_a, intFactor_a, intAdd_a)
	{
		var intLimbs = limbCount(objBlock_a) + 2;
		var objResult = blockNew(intLimbs * 12);
		var intI = 0;
		var intSum = 0;
		var intCarry = intAdd_a;

		for (intI = 0; intI < intLimbs; intI = intI + 1)
		{
			intSum = limbGet(objBlock_a, intI) * intFactor_a + intCarry;
			intCarry = Math.round(intSum / m_intLimb);
			limbSet(objResult, intI, intSum - intCarry * m_intLimb);
		}

		if (intCarry !== 0)
		{
			throw new Error('JNumber: scale overflow');
		}

		return blockNormalise(objResult);
	}

	function blockSign(objBlock_a)
	{
		var intSign = 0;

		if (objBlock_a.intTrits > 0)
		{
			intSign = m_arrUnpack[objBlock_a.arrData[(objBlock_a.intTrits - 1) >> 2]];

			if (intSign < 0)
			{
				intSign = -1;
			}
			else
			{
				intSign = 1;
			}
		}

		return intSign;
	}

	function blockToLimbs(objBlock_a)
	{
		var arrResult = new Float64Array(limbCount(objBlock_a));
		var intI = 0;

		for (intI = 0; intI < arrResult.length; intI = intI + 1)
		{
			arrResult[intI] = limbGet(objBlock_a, intI);
		}

		return arrResult;
	}

	function blockToNumber(objBlock_a)
	{
		var intResult = 0;
		var intI = 0;

		for (intI = limbCount(objBlock_a) - 1; intI >= 0; intI = intI - 1)
		{
			intResult = intResult * m_intLimb + limbGet(objBlock_a, intI);
		}

		return intResult;
	}

	// x times 10^n, exact: the full mantissa with trailing zeros dropped
	function blockToStandard(objBlock_a)
	{
		var strDigits = blockToString(blockAbs(objBlock_a));
		var strMantissa = '';
		var strResult = '';
		var intExponent = strDigits.length - 1;
		var intEnd = strDigits.length;

		while (intEnd > 1 && strDigits.charAt(intEnd - 1) === '0')
		{
			intEnd = intEnd - 1;
		}

		strMantissa = strDigits.charAt(0);

		if (intEnd > 1)
		{
			strMantissa = strMantissa + '.' + strDigits.substring(1, intEnd);
		}
		else
		{
			doNothing();
		}

		if (blockSign(objBlock_a) < 0)
		{
			strMantissa = '-' + strMantissa;
		}
		else
		{
			doNothing();
		}

		strResult = strMantissa + ' x 10^' + intExponent;

		return strResult;
	}

	function blockToString(objBlock_a)
	{
		var arrChunks = [];
		var arrWork = blockToLimbs(blockAbs(objBlock_a));
		var strResult = '';
		var strChunk = '';
		var intTop = arrWork.length;
		var intI = 0;
		var intRemainder = 0;
		var intCurrent = 0;
		var intDigit = 0;

		if (blockSign(objBlock_a) === 0)
		{
			strResult = '0';
		}
		else
		{
			while (intTop > 0)
			{
				intRemainder = 0;

				for (intI = intTop - 1; intI >= 0; intI = intI - 1)
				{
					intCurrent = intRemainder * m_intLimb + arrWork[intI];
					intDigit = Math.floor(intCurrent / m_intChunk);
					intRemainder = intCurrent - intDigit * m_intChunk;
					arrWork[intI] = intDigit;
				}

				// the quotient limbs are now unbalanced (0 .. limb-1 after a floor); rebalance for the next pass
				limbsNormalise(arrWork, 0, intTop - 1);
				arrChunks.push(intRemainder);

				while (intTop > 0 && arrWork[intTop - 1] === 0)
				{
					intTop = intTop - 1;
				}
			}

			strResult = String(arrChunks[arrChunks.length - 1]);

			for (intI = arrChunks.length - 2; intI >= 0; intI = intI - 1)
			{
				strChunk = String(arrChunks[intI]);

				while (strChunk.length < 9)
				{
					strChunk = '0' + strChunk;
				}

				strResult = strResult + strChunk;
			}

			if (blockSign(objBlock_a) < 0)
			{
				strResult = '-' + strResult;
			}
		}

		return strResult;
	}

	// the balanced digits as text, most significant first: + 0 -
	function blockToTrits(objBlock_a)
	{
		var strResult = '';
		var intI = 0;
		var intTrit = 0;
		var intCode = 0;

		for (intI = objBlock_a.intTrits - 1; intI >= 0; intI = intI - 1)
		{
			intCode = (objBlock_a.arrData[intI >> 2] >> ((intI & 3) * 2)) & 3;

			if (intCode === 1)
			{
				intTrit = 1;
			}
			else if (intCode === 2)
			{
				intTrit = -1;
			}
			else
			{
				intTrit = 0;
			}

			strResult = strResult + ((intTrit > 0) ? '+' : ((intTrit < 0) ? '-' : '0'));
		}

		if (strResult === '')
		{
			strResult = '0';
		}
		else
		{
			doNothing();
		}

		return strResult;
	}

	// the digits of a non-negative block in plain base 3 (0, 1, 2), least significant first
	function blockToTritsUnsigned(objBlock_a)
	{
		var arrResult = [];
		var intI = 0;
		var intCode = 0;
		var intDigit = 0;
		var intBorrow = 0;

		if (blockSign(objBlock_a) < 0)
		{
			throw new Error('JNumber: unsigned trits of a negative value');
		}

		for (intI = 0; intI < objBlock_a.intTrits; intI = intI + 1)
		{
			intCode = (objBlock_a.arrData[intI >> 2] >> ((intI & 3) * 2)) & 3;
			intDigit = ((intCode === 2) ? -1 : intCode) + intBorrow;

			if (intDigit < 0)
			{
				intDigit = intDigit + 3;
				intBorrow = -1;
			}
			else
			{
				intBorrow = 0;
			}

			arrResult.push(intDigit);
		}

		while (arrResult.length > 0 && arrResult[arrResult.length - 1] === 0)
		{
			arrResult.pop();
		}

		return arrResult;
	}

	// one balanced trit of a block, zero beyond its length
	function blockTritAt(objBlock_a, intIndex_a)
	{
		var intCode = 0;
		var intResult = 0;

		if (intIndex_a < objBlock_a.intTrits)
		{
			intCode = (objBlock_a.arrData[intIndex_a >> 2] >> ((intIndex_a & 3) * 2)) & 3;
			intResult = (intCode === 2) ? -1 : intCode;
		}
		else
		{
			doNothing();
		}

		return intResult;
	}

	// a trit-by-trit operation of two blocks: fnTrit_a(intA, intB) -> -1, 0 or 1
	function blockTritwise(objA_a, objB_a, fnTrit_a)
	{
		var intTrits = Math.max(objA_a.intTrits, objB_a.intTrits);
		var arrTrits = [];
		var intI = 0;

		for (intI = 0; intI < intTrits; intI = intI + 1)
		{
			arrTrits.push(fnTrit_a(blockTritAt(objA_a, intI), blockTritAt(objB_a, intI)));
		}

		return blockFromTrits(arrTrits);
	}

	// the pack and unpack tables, built once for all instances: an instance is made per operation and the
	// tables are the same for every one
	function buildTables()
	{
		var intCode = 0;
		var intField = 0;
		var intValue = 0;
		var intWeight = 0;
		var intI = 0;
		var intStart = 0;

		if (g_arrJNumberPack !== null)
		{
			m_arrPack = g_arrJNumberPack;
			m_arrUnpack = g_arrJNumberUnpack;
			intStart = 256;
		}
		else
		{
			m_arrPack = new Uint8Array(m_intNibble);
			m_arrUnpack = new Int32Array(256);
			g_arrJNumberPack = m_arrPack;
			g_arrJNumberUnpack = m_arrUnpack;
		}

		for (intCode = intStart; intCode < 256; intCode = intCode + 1)
		{
			intValue = 0;
			intWeight = 1;

			for (intI = 0; intI < 4; intI = intI + 1)
			{
				intField = (intCode >> (intI * 2)) & 3;

				if (intField === 1)
				{
					intValue = intValue + intWeight;
				}
				else if (intField === 2)
				{
					intValue = intValue - intWeight;
				}
				else
				{
					doNothing();
				}

				intWeight = intWeight * 3;
			}

			m_arrUnpack[intCode] = intValue;

			// only codes with no 11 field are real; those cover every value -40..40 exactly once
			if (((intCode & (intCode >> 1)) & 85) === 0)
			{
				m_arrPack[intValue + 40] = intCode;
			}
			else
			{
				doNothing();
			}
		}
	}

	function bytesFor(intTrits_a)
	{
		return Math.max(1, (intTrits_a + 3) >> 2);
	}

	// the digits of a value in a radix (2..36), most significant first, as numbers; the sign dropped
	function digitsOf(objValue_a, intRadix_a)
	{
		var arrResult = [];
		var objN = number(fresh().valueLoad(valueCopy(objValue_a))).abs();
		var objRadix = number(intRadix_a);
		var objDivision = null;

		if (intRadix_a % 1 !== 0 || intRadix_a < 2)
		{
			throw new Error('JNumber: a radix of at least 2');
		}

		if (objN.isZero())
		{
			arrResult.push(0);
		}
		else
		{
			while (!objN.isZero())
			{
				objDivision = objN.divmod(objRadix);
				arrResult.push(objDivision.objRemainder.toNumber());
				objN = objDivision.objQuotient;
			}

			arrResult.reverse();
		}

		return arrResult;
	}

	function doNothing()
	{
	}

	// output size and workspace of one step, from the operand sizes alone; nothing is calculated
	function estimate(strOp_a, intTritsA_a, intTritsB_a)
	{
		var objResult = { intTritsOut: 0, intWorkBytes: 0 };
		var intLimbsA = Math.ceil(intTritsA_a / 12);
		var intLimbsB = Math.ceil(intTritsB_a / 12);
		var intBytesA = bytesFor(intTritsA_a);
		var intBytesB = bytesFor(intTritsB_a);
		var intLength = 0;

		if (strOp_a === 'add' || strOp_a === 'subtract')
		{
			objResult.intTritsOut = Math.max(intTritsA_a, intTritsB_a) + 1;
		}
		else if (strOp_a === 'multiply')
		{
			objResult.intTritsOut = intTritsA_a + intTritsB_a;

			if (Math.min(intBytesA, intBytesB) < m_intNTTMinBytes)
			{
				objResult.intWorkBytes = 8 * (intLimbsA + intLimbsB + (intLimbsA + intLimbsB + 1));
			}
			else
			{
				// coefficient accumulator plus two transform arrays (three while both primes are live)
				intLength = 1;

				while (intLength < Math.min(intBytesA, m_intNTTPiece) + Math.min(intBytesB, m_intNTTPiece) - 1)
				{
					intLength = intLength * 2;
				}

				objResult.intWorkBytes = 8 * (intBytesA + intBytesB) + 8 * 3 * intLength;
			}
		}
		else if (strOp_a === 'divide' || strOp_a === 'remainder')
		{
			objResult.intTritsOut = (strOp_a === 'divide') ? Math.max(0, intTritsA_a - intTritsB_a + 1) : intTritsB_a;
			objResult.intWorkBytes = 8 * ((intLimbsA + 2) + intLimbsB + (intLimbsA + 2));
		}
		else
		{
			throw new Error('JNumber: unknown operation ' + strOp_a);
		}

		return objResult;
	}

	// evaluates a plan tree. objState_a: { intStep, blnStopped, objStoppedAt }. Every operation node is
	// evaluated and its callback fired (carry); a node whose result is poison or ghost ends the evaluation when
	// the mode says stop or abort, after its callback has had the chance to replace the result. The one skip
	// is an operand subtree with no callback in it on the right of a poison, whose result is poison regardless.
	function evaluate(objNode_a, objState_a, arrPath_a)
	{
		var objResult = null;
		var objA = null;
		var objB = null;
		var objReturned = null;
		var varReturned = null;
		var strPolicy = '';

		if (objNode_a.strOp === 'value')
		{
			objResult = valueCopy(objNode_a.objValue);
		}
		else if (objNode_a.strOp === 'literal')
		{
			objResult = valueNew(blockFromString(objNode_a.strText));
			objState_a.intStep = objState_a.intStep + 1;
		}
		else
		{
			objA = evaluate(objNode_a.arrOperands[0], objState_a, arrPath_a.concat([0]));

			if (objState_a.blnStopped)
			{
				objResult = objA;
			}
			else if (objA.strState === 'poison' && !nodeHasCallback(objNode_a.arrOperands[1]) && objNode_a.fnAfter === null)
			{
				objResult = objA;
			}
			else
			{
				objB = evaluate(objNode_a.arrOperands[1], objState_a, arrPath_a.concat([1]));

				if (objState_a.blnStopped)
				{
					objResult = objB;
				}
				else
				{
					objResult = valueOperate(objNode_a.strOp, objA, objB);
				}
			}

			if (!objState_a.blnStopped)
			{
				objState_a.intStep = objState_a.intStep + 1;

				if (objNode_a.fnAfter !== null)
				{
					objReturned = fresh().mode(m_objMode).valueLoad(objResult);
					varReturned = objNode_a.fnAfter(objReturned, { strOp: objNode_a.strOp, intStep: objState_a.intStep, arrPath: arrPath_a, arrOperands: [fresh().mode(m_objMode).valueLoad(objA), fresh().mode(m_objMode).valueLoad(objB)] });

					if (varReturned !== undefined)
					{
						objResult = valueFromReturned(varReturned);
					}
					else
					{
						objResult = objReturned.valueObject();
					}
				}
				else
				{
					doNothing();
				}

				strPolicy = (objResult.strState === 'poison') ? m_objMode.onPoison : ((objResult.strState === 'ghost') ? m_objMode.onGhost : 'carry');

				if (strPolicy !== 'carry')
				{
					objState_a.blnStopped = true;
					objState_a.objStoppedAt = { strOp: objNode_a.strOp, intStep: objState_a.intStep, arrPath: arrPath_a, strMark: valueToString(objResult), strPolicy: strPolicy };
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

		return objResult;
	}

	function fitsNumber(objBlock_a)
	{
		return blockCompare(blockAbs(objBlock_a), blockFromNumber(m_intMaxNumber)) <= 0;
	}

	// arctan(1 / n) at unit W: W/n - W/(3 n^3) + W/(5 n^5) ...
	function fixedArctanInverse(intN_a, objW_a)
	{
		var objPower = number(objW_a).divide(intN_a).result();
		var objSum = number(objPower);
		var objTerm = number(objPower);
		var intSquare = intN_a * intN_a;
		var intK = 1;
		var intSign = 1;

		while (!objTerm.isZero())
		{
			intK = intK + 2;
			intSign = -intSign;
			objPower = number(objPower).divide(intSquare).result();
			objTerm = number(objPower).divide(intK).result();
			objSum = number(objSum).add(number(objTerm).multiply(intSign)).result();
		}

		return objSum;
	}

	// x / d as a fixed-point value at unit W: round(x * W / d)
	function fixedArgument(objX_a, objDenominator_a, objW_a)
	{
		if (objDenominator_a.isZero())
		{
			throw new Error('JMatrix: a function of x / 0');
		}

		return fixedRound(number(objX_a).multiply(objW_a).result(), objDenominator_a);
	}

	// 2 artanh(t) summed as t + t^3/3 + t^5/5 ... for a fixed-point t at unit W with |t| < W
	function fixedArtanh(objT_a, objW_a)
	{
		var objSquare = number(objT_a).multiply(objT_a).result();
		var objWW = number(objW_a).multiply(objW_a).result();
		var objPower = number(objT_a);
		var objSum = number(objT_a);
		var objTerm = number(objT_a);
		var intN = 1;

		while (!objTerm.isZero())
		{
			intN = intN + 2;
			objPower = number(objPower).multiply(objSquare).divide(objWW).result();
			objTerm = number(objPower).divide(intN).result();
			objSum = number(objSum).add(objTerm).result();
		}

		return objSum;
	}

	// cos of a fixed-point argument at unit W, by the series after reduction into [-pi, pi]
	function fixedCos(objX_a, objW_a)
	{
		var objR = fixedReduce(objX_a, objW_a);
		var objSquare = number(objR).multiply(objR).result();
		var objWW = number(objW_a).multiply(objW_a).result();
		var objTerm = number(objW_a);
		var objSum = number(objW_a);
		var intK = 0;

		while (!objTerm.isZero())
		{
			intK = intK + 2;
			objTerm = number(objTerm).multiply(objSquare).divide(number(objWW).multiply((intK - 1) * intK)).result().negate();
			objSum = number(objSum).add(objTerm).result();
		}

		return objSum;
	}

	// exp of a fixed-point argument at unit W: the series on x / 2^k with |x / 2^k| < W / 2, squared k times at a
	// precision raised by k bits and two digits to cover the squarings
	function fixedExp(objX_a, objW_a)
	{
		var intK = 0;
		var objHalf = number(objW_a).divide(2).result();
		var objAbs = number(objX_a).abs();
		var objLift = null;
		var objWide = null;
		var objR = null;
		var objTerm = null;
		var objSum = null;
		var intN = 0;
		var intI = 0;

		while (objAbs.compare(objHalf) >= 0)
		{
			intK = intK + 1;
			objAbs = number(objAbs).divide(2).result();
		}

		objLift = number(fixedPower(2, intK)).multiply(100).result();
		objWide = number(objW_a).multiply(objLift).result();
		// x / 2^k at the wide unit: x * lift / 2^k = x * 100
		objR = number(objX_a).multiply(100).result();
		objTerm = number(objWide);
		objSum = number(objWide);

		while (!objTerm.isZero())
		{
			intN = intN + 1;
			objTerm = number(objTerm).multiply(objR).divide(number(objWide).multiply(intN)).result();
			objSum = number(objSum).add(objTerm).result();
		}

		for (intI = 0; intI < intK; intI = intI + 1)
		{
			objSum = number(objSum).multiply(objSum).divide(objWide).result();
		}

		return fixedRound(objSum, objLift);
	}

	// ln of a positive fixed-point argument at unit W: k ln 2 + 2 artanh((m - W) / (m + W)) with m = x / 2^k in [W, 2W)
	function fixedLog(objX_a, objW_a)
	{
		var intK = 0;
		var objM = number(objX_a);
		var objTwoW = number(objW_a).multiply(2).result();
		var objResult = null;

		if (objM.sign() <= 0)
		{
			throw new Error('JMatrix: log of a value that is not positive');
		}

		while (objM.compare(objTwoW) >= 0)
		{
			intK = intK + 1;
			objM = number(objM).divide(2).result();
		}

		while (objM.compare(objW_a) < 0)
		{
			intK = intK - 1;
			objM = number(objM).multiply(2).result();
		}

		objResult = fixedArtanh(fixedRound(number(objM).subtract(objW_a).multiply(objW_a).result(), number(objM).add(objW_a).result()), objW_a);
		objResult = number(objResult).multiply(2).result();

		if (intK !== 0)
		{
			objResult = number(objResult).add(number(fixedArtanh(fixedRound(objW_a, number(3)), objW_a)).multiply(2 * intK)).result();
		}
		else
		{
			doNothing();
		}

		return objResult;
	}

	// pi at unit W by Machin: 16 arctan(1/5) - 4 arctan(1/239)
	function fixedPi(objW_a)
	{
		return number(fixedArctanInverse(5, objW_a)).multiply(16).subtract(number(fixedArctanInverse(239, objW_a)).multiply(4)).result();
	}

	// base^n as a JNumber
	function fixedPower(intBase_a, intN_a)
	{
		var objResult = number(1);
		var intI = 0;

		for (intI = 0; intI < intN_a; intI = intI + 1)
		{
			objResult = number(objResult).multiply(intBase_a).result();
		}

		return objResult;
	}

	// a fixed-point angle reduced into [-pi W, pi W]
	function fixedReduce(objX_a, objW_a)
	{
		var objPi = fixedPi(objW_a);
		var objTwoPi = number(objPi).multiply(2).result();
		var objR = number(objX_a).remainder(objTwoPi).result();

		if (objR.compare(objPi) > 0)
		{
			objR = number(objR).subtract(objTwoPi).result();
		}
		else if (objR.compare(number(objPi).negate()) < 0)
		{
			objR = number(objR).add(objTwoPi).result();
		}
		else
		{
			doNothing();
		}

		return objR;
	}

	// round(a / b) for b > 0, halves away from zero
	function fixedRound(objA_a, objB_a)
	{
		var objAbs = number(objA_a).abs();
		var objResult = number(objAbs).multiply(2).add(objB_a).divide(number(objB_a).multiply(2)).result();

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

	// sin of a fixed-point argument at unit W, by the series after reduction into [-pi, pi]
	function fixedSin(objX_a, objW_a)
	{
		var objR = fixedReduce(objX_a, objW_a);
		var objSquare = number(objR).multiply(objR).result();
		var objWW = number(objW_a).multiply(objW_a).result();
		var objTerm = number(objR);
		var objSum = number(objR);
		var intK = 1;

		while (!objTerm.isZero())
		{
			intK = intK + 2;
			objTerm = number(objTerm).multiply(objSquare).divide(number(objWW).multiply((intK - 1) * intK)).result().negate();
			objSum = number(objSum).add(objTerm).result();
		}

		return objSum;
	}

	// the working unit: scale * 10^guard
	function fixedUnit(objScale_a, intGuard_a)
	{
		if (objScale_a.sign() <= 0 || intGuard_a % 1 !== 0 || intGuard_a < 0)
		{
			throw new Error('JMatrix: a function needs a positive scale and a whole number of guard digits');
		}

		return number(objScale_a).multiply(fixedPower(10, intGuard_a)).result();
	}

	// an empty JNumber carrying this number's machine
	function fresh()
	{
		return new JNumber(undefined, m_objMachine);
	}

	// whether the text is a decimal integer: an optional leading minus, then one or more digits and nothing else
	function isDecimalText(strText_a)
	{
		var strDigits = (strText_a.charAt(0) === '-') ? strText_a.substring(1) : strText_a;

		return isDigits(strDigits);
	}

	// whether the text is one or more digits 0-9 and nothing else
	function isDigits(strText_a)
	{
		var blnResult = strText_a.length > 0;
		var intI = 0;
		var strChar = '';

		for (intI = 0; intI < strText_a.length && blnResult; intI = intI + 1)
		{
			strChar = strText_a.charAt(intI);
			blnResult = strChar >= '0' && strChar <= '9';
		}

		return blnResult;
	}

	function limbAt(arrLimbs_a, intIndex_a)
	{
		var dblResult = 0;

		if (intIndex_a >= 0 && intIndex_a < arrLimbs_a.length)
		{
			dblResult = arrLimbs_a[intIndex_a];
		}

		return dblResult;
	}

	function limbCount(objBlock_a)
	{
		return Math.ceil(objBlock_a.intTrits / 12);
	}

	function limbGet(objBlock_a, intIndex_a)
	{
		var intByte = intIndex_a * 3;
		var arrData = objBlock_a.arrData;
		var dblResult = 0;

		if (intByte < arrData.length)
		{
			dblResult = m_arrUnpack[arrData[intByte]];

			if (intByte + 1 < arrData.length)
			{
				dblResult = dblResult + m_arrUnpack[arrData[intByte + 1]] * m_intNibble;

				if (intByte + 2 < arrData.length)
				{
					dblResult = dblResult + m_arrUnpack[arrData[intByte + 2]] * m_intNibble * m_intNibble;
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

		return dblResult;
	}

	function limbSet(objBlock_a, intIndex_a, intValue_a)
	{
		var intByte = intIndex_a * 3;
		var intRest = intValue_a;
		var intNibble = 0;
		var intI = 0;

		if (intValue_a > m_intHalfLimb || intValue_a < -m_intHalfLimb || intByte + 3 > objBlock_a.arrData.length)
		{
			throw new Error('JNumber: limb out of range');
		}

		for (intI = 0; intI < 3; intI = intI + 1)
		{
			intNibble = Math.round(intRest / m_intNibble);
			objBlock_a.arrData[intByte + intI] = m_arrPack[intRest - intNibble * m_intNibble + 40];
			intRest = intNibble;
		}
	}

	function limbsNormalise(arrLimbs_a, intFrom_a, intTo_a)
	{
		var intI = 0;
		var dblSum = 0;
		var dblCarry = 0;

		for (intI = intFrom_a; intI <= intTo_a; intI = intI + 1)
		{
			dblSum = arrLimbs_a[intI] + dblCarry;
			dblCarry = Math.round(dblSum / m_intLimb);
			arrLimbs_a[intI] = dblSum - dblCarry * m_intLimb;
		}

		if (dblCarry !== 0)
		{
			if (intTo_a + 1 < arrLimbs_a.length)
			{
				arrLimbs_a[intTo_a + 1] = arrLimbs_a[intTo_a + 1] + dblCarry;
			}
			else
			{
				throw new Error('JNumber: carry out of range');
			}
		}
		else
		{
			doNothing();
		}
	}

	// a pending literal node is parsed now, for an immediate that needs the value; any other plan is left alone
	function literalForce()
	{
		if (m_objPlan !== null && m_objPlan.strOp === 'literal')
		{
			m_objValue = valueNew(blockFromString(m_objPlan.strText));
			m_objPlan = null;
		}
		else
		{
			doNothing();
		}
	}

	// the trits a decimal literal of n digits takes: n * log(10) / log(3), rounded up, plus the sign
	function literalTrits(strText_a)
	{
		return Math.ceil(strText_a.replace('-', '').length * 2.0959032742893846) + 1;
	}

	// the extensions agree; the poison and ghost policies are the evaluating instance's own and need not
	function modeEquals(objMode_a)
	{
		return objMode_a.divideByZero === m_objMode.divideByZero && objMode_a.infinitesimal === m_objMode.infinitesimal && objMode_a.negativePrimes === m_objMode.negativePrimes;
	}

	function modeIsDefault(objMode_a)
	{
		return !objMode_a.divideByZero && !objMode_a.infinitesimal && !objMode_a.negativePrimes;
	}

	// the inverse of intA_a modulo intM_a (both small), by the extended Euclidean algorithm; throws when there is none
	function modInverseSmall(intA_a, intM_a)
	{
		var intOldR = ((intA_a % intM_a) + intM_a) % intM_a;
		var intR = intM_a;
		var intOldS = 1;
		var intS = 0;
		var intQ = 0;
		var intT = 0;

		while (intR !== 0)
		{
			intQ = Math.floor(intOldR / intR);
			intT = intOldR - intQ * intR;
			intOldR = intR;
			intR = intT;
			intT = intOldS - intQ * intS;
			intOldS = intS;
			intS = intT;
		}

		if (intOldR !== 1)
		{
			throw new Error('JNumber: no inverse modulo ' + intM_a);
		}

		return ((intOldS % intM_a) + intM_a) % intM_a;
	}

	function modMul(intA_a, intB_a, intP_a)
	{
		var intHigh = Math.floor(intB_a / 65536);
		var intLow = intB_a - intHigh * 65536;

		return (((intA_a * intHigh) % intP_a) * 65536 + intA_a * intLow) % intP_a;
	}

	function modPow(intBase_a, intExponent_a, intP_a)
	{
		var intResult = 1;
		var intBase = intBase_a;
		var intExponent = intExponent_a;

		while (intExponent > 0)
		{
			if (intExponent % 2 === 1)
			{
				intResult = modMul(intResult, intBase, intP_a);
				intExponent = intExponent - 1;
			}
			else
			{
				doNothing();
			}

			intBase = modMul(intBase, intBase, intP_a);
			intExponent = intExponent / 2;
		}

		return intResult;
	}

	// g ^ e mod m for blocks, e >= 0, m > 0 and not a multiple of 3. Montgomery form so the loop never divides:
	// the exponent is walked two trits (one base-9 digit) at a time from the top: two cubes, then one product
	// with the precomputed g^0..g^8.
	function modPowBlock(objG_a, objE_a, objM_a)
	{
		var objMont = montSetup(objM_a);
		var arrPowers = [];
		var arrResult = null;
		var arrTrits = blockToTritsUnsigned(objE_a);
		var intI = 0;
		var intDigit = 0;
		var blnStarted = false;

		arrPowers.push(montIn(blockFromNumber(1), objMont));
		arrPowers.push(montIn(blockDivide(objG_a, objM_a).objRemainder, objMont));

		for (intI = 2; intI < 9; intI = intI + 1)
		{
			arrPowers.push(montMul(arrPowers[intI - 1], arrPowers[1], objMont));
		}

		arrResult = arrPowers[0];

		if (arrTrits.length % 2 === 1)
		{
			arrTrits.push(0);
		}
		else
		{
			doNothing();
		}

		for (intI = arrTrits.length - 2; intI >= 0; intI = intI - 2)
		{
			intDigit = arrTrits[intI + 1] * 3 + arrTrits[intI];

			if (blnStarted)
			{
				arrResult = montMul(montMul(arrResult, arrResult, objMont), arrResult, objMont);
				arrResult = montMul(montMul(arrResult, arrResult, objMont), arrResult, objMont);
			}
			else
			{
				doNothing();
			}

			if (intDigit > 0)
			{
				arrResult = montMul(arrResult, arrPowers[intDigit], objMont);
				blnStarted = true;
			}
			else
			{
				doNothing();
			}
		}

		return montOut(arrResult, objMont);
	}

	// into Montgomery form: x * R mod m, as n limbs
	function montIn(objX_a, objMont_a)
	{
		return montMul(montLimbs(blockDivide(objX_a, objMont_a.objM).objRemainder, objMont_a), objMont_a.arrR2, objMont_a);
	}

	// a block as exactly n limbs for the Montgomery routines
	function montLimbs(objBlock_a, objMont_a)
	{
		var arrResult = new Float64Array(objMont_a.intN);
		var intI = 0;

		if (limbCount(objBlock_a) > objMont_a.intN)
		{
			throw new Error('JNumber: Montgomery operand wider than the modulus');
		}

		for (intI = 0; intI < objMont_a.intN; intI = intI + 1)
		{
			arrResult[intI] = limbGet(objBlock_a, intI);
		}

		return arrResult;
	}

	// a * b * R^-1 mod m on limb arrays of n limbs (balanced digits), the result reduced to 0 <= r < m.
	// Each row adds a[i] * b, then u * m with u chosen so the low limb cancels, then drops that limb. Every row is
	// carried immediately so no column passes 2^53.
	function montMul(arrA_a, arrB_a, objMont_a)
	{
		var intN = objMont_a.intN;
		var arrM = objMont_a.arrM;
		var arrT = new Float64Array(intN + 2);
		var objResult = null;
		var intI = 0;
		var intJ = 0;
		var dblA = 0;
		var dblU = 0;

		for (intI = 0; intI < intN; intI = intI + 1)
		{
			dblA = arrA_a[intI];

			if (dblA !== 0)
			{
				for (intJ = 0; intJ < intN; intJ = intJ + 1)
				{
					arrT[intJ] = arrT[intJ] + dblA * arrB_a[intJ];
				}

				limbsNormalise(arrT, 0, intN);
			}
			else
			{
				doNothing();
			}

			dblU = ((-arrT[0] * objMont_a.intMInverse) % m_intLimb + m_intLimb) % m_intLimb;

			if (dblU > m_intHalfLimb)
			{
				dblU = dblU - m_intLimb;
			}
			else
			{
				doNothing();
			}

			if (dblU !== 0)
			{
				for (intJ = 0; intJ < intN; intJ = intJ + 1)
				{
					arrT[intJ] = arrT[intJ] + dblU * arrM[intJ];
				}

				limbsNormalise(arrT, 0, intN);
			}
			else
			{
				doNothing();
			}

			if (arrT[0] !== 0)
			{
				throw new Error('JNumber: Montgomery reduction did not cancel');
			}
			else
			{
				doNothing();
			}

			for (intJ = 0; intJ <= intN; intJ = intJ + 1)
			{
				arrT[intJ] = arrT[intJ + 1];
			}

			arrT[intN + 1] = 0;
		}

		objResult = blockFromLimbs(arrT);

		while (blockSign(objResult) < 0)
		{
			objResult = blockAdd(objResult, objMont_a.objM, 1);
		}

		while (blockCompare(objResult, objMont_a.objM) >= 0)
		{
			objResult = blockAdd(objResult, objMont_a.objM, -1);
		}

		return montLimbs(objResult, objMont_a);
	}

	// out of Montgomery form: x * R^-1 mod m, as a block
	function montOut(arrX_a, objMont_a)
	{
		var arrOne = new Float64Array(objMont_a.intN);

		arrOne[0] = 1;

		return blockFromLimbs(montMul(arrX_a, arrOne, objMont_a));
	}

	// what a modulus needs once: its limbs, -m^-1 mod 3^12, and R^2 mod m with R = 3^(12 n)
	function montSetup(objM_a)
	{
		var objResult = { objM: objM_a, intN: limbCount(objM_a), arrM: null, intMInverse: 0, arrR2: null };
		var arrR2 = null;
		var intM0 = 0;

		if (blockSign(objM_a) <= 0)
		{
			throw new Error('JNumber: modulus must be positive');
		}

		if (blockRemainderSmall(objM_a, 3) === 0)
		{
			throw new Error('JNumber: modulus must not be a multiple of 3');
		}

		objResult.arrM = montLimbs(objM_a, objResult);
		intM0 = ((objResult.arrM[0] % m_intLimb) + m_intLimb) % m_intLimb;
		objResult.intMInverse = modInverseSmall(intM0, m_intLimb);
		arrR2 = new Float64Array(2 * objResult.intN + 1);
		arrR2[2 * objResult.intN] = 1;
		objResult.arrR2 = montLimbs(blockDivide(blockFromLimbs(arrR2), objM_a).objRemainder, objResult);

		return objResult;
	}

	// the instance as a plan node: its pending plan, or its value
	function nodeCurrent()
	{
		var objResult = m_objPlan;

		if (objResult === null)
		{
			objResult = { strOp: 'value', objValue: valueCopy(m_objValue) };
		}
		else
		{
			doNothing();
		}

		return objResult;
	}

	// an operand as a plan node: a JNumber with a pending plan contributes its tree, anything else a value
	function nodeFrom(varOperand_a)
	{
		var objResult = null;

		if (varOperand_a instanceof JNumber)
		{
			// an instance or operand in the default mode joins the other's; two with extensions on must agree
			if (!modeEquals(varOperand_a.modes()) && !modeIsDefault(varOperand_a.modes()) && !modeIsDefault(m_objMode))
			{
				throw new Error('JNumber: operands have different modes');
			}

			if (varOperand_a.planNode() !== null)
			{
				objResult = varOperand_a.planNode();
			}
			else
			{
				objResult = { strOp: 'value', objValue: valueCopy(varOperand_a.valueObject()) };
			}
		}
		else if (typeof varOperand_a === 'string' && isDecimalText(varOperand_a))
		{
			objResult = { strOp: 'literal', strText: varOperand_a, fnAfter: null };
		}
		else
		{
			objResult = { strOp: 'value', objValue: valueFrom(varOperand_a) };
		}

		return objResult;
	}

	// whether any node of the subtree carries a callback
	function nodeHasCallback(objNode_a)
	{
		var blnResult = false;

		if (!nodeIsLeaf(objNode_a))
		{
			blnResult = objNode_a.fnAfter !== null || nodeHasCallback(objNode_a.arrOperands[0]) || nodeHasCallback(objNode_a.arrOperands[1]);
		}
		else
		{
			doNothing();
		}

		return blnResult;
	}

	// whether a plan node is a leaf: a value, or a literal still to be parsed
	function nodeIsLeaf(objNode_a)
	{
		return objNode_a.strOp === 'value' || objNode_a.strOp === 'literal';
	}

	// a JNumber of the value, carrying this number's machine
	function number(varValue_a)
	{
		return new JNumber(varValue_a, m_objMachine);
	}

	function nttConvolve(arrA_a, intStartA_a, intLenA_a, arrB_a, intStartB_a, intLenB_a)
	{
		var intLength = 1;
		var intPrimes = 1;
		var dblBound = 1600 * Math.min(intLenA_a, intLenB_a);
		var arrResult = null;
		var arrX = null;
		var arrY = null;
		var arrFirst = null;
		var intP = 0;
		var intQ = 0;
		var intI = 0;
		var intK = 0;
		var intInverseP = 0;
		var intT = 0;
		var dblProduct = 0;

		while (intLength < intLenA_a + intLenB_a - 1)
		{
			intLength = intLength * 2;
		}

		if (intLength > m_intNTTMaxLength)
		{
			throw new Error('JNumber: NTT piece too long');
		}

		if (dblBound >= (m_arrPrimes[1] - 1) / 2)
		{
			intPrimes = 2;
		}

		for (intK = 0; intK < intPrimes; intK = intK + 1)
		{
			intP = m_arrPrimes[intK];
			arrX = new Float64Array(intLength);
			arrY = new Float64Array(intLength);

			for (intI = 0; intI < intLenA_a; intI = intI + 1)
			{
				arrX[intI] = (m_arrUnpack[arrA_a[intStartA_a + intI]] + intP) % intP;
			}

			for (intI = 0; intI < intLenB_a; intI = intI + 1)
			{
				arrY[intI] = (m_arrUnpack[arrB_a[intStartB_a + intI]] + intP) % intP;
			}

			nttTransform(arrX, intP, m_arrRoots[intK], false);
			nttTransform(arrY, intP, m_arrRoots[intK], false);

			for (intI = 0; intI < intLength; intI = intI + 1)
			{
				arrX[intI] = modMul(arrX[intI], arrY[intI], intP);
			}

			nttTransform(arrX, intP, m_arrRoots[intK], true);

			if (intK === 0)
			{
				arrFirst = arrX;
			}
			else
			{
				doNothing();
			}
		}

		arrResult = arrFirst;

		if (intPrimes === 1)
		{
			// symmetric residue is the coefficient
			for (intI = 0; intI < intLength; intI = intI + 1)
			{
				if (arrResult[intI] > (intP - 1) / 2)
				{
					arrResult[intI] = arrResult[intI] - intP;
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			// CRT: c = r1 + p1 * t with t = (r2 - r1) / p1 mod p2 taken symmetric; |c| is far below p1 * p2 so t is small
			intP = m_arrPrimes[0];
			intQ = m_arrPrimes[1];
			intInverseP = modPow(intP % intQ, intQ - 2, intQ);
			dblProduct = intP * intQ;

			for (intI = 0; intI < intLength; intI = intI + 1)
			{
				intT = modMul(((arrX[intI] - arrFirst[intI]) % intQ + intQ) % intQ, intInverseP, intQ);

				if (intT > (intQ - 1) / 2)
				{
					intT = intT - intQ;
				}
				else
				{
					doNothing();
				}

				arrResult[intI] = arrFirst[intI] + intP * intT;

				if (Math.abs(arrResult[intI]) > dblProduct / 2)
				{
					throw new Error('JNumber: CRT out of range');
				}
				else
				{
					doNothing();
				}
			}
		}

		return arrResult;
	}

	function nttTransform(arrData_a, intP_a, intRoot_a, blnInverse_a)
	{
		var intLength = arrData_a.length;
		var intI = 0;
		var intJ = 0;
		var intBit = 0;
		var intSize = 0;
		var intHalf = 0;
		var intStart = 0;
		var intW = 0;
		var intStep = 0;
		var intU = 0;
		var intV = 0;
		var dblSwap = 0;
		var intInverseLength = 0;

		for (intI = 1; intI < intLength; intI = intI + 1)
		{
			intBit = intLength >> 1;

			while ((intJ & intBit) !== 0)
			{
				intJ = intJ ^ intBit;
				intBit = intBit >> 1;
			}

			intJ = intJ | intBit;

			if (intI < intJ)
			{
				dblSwap = arrData_a[intI];
				arrData_a[intI] = arrData_a[intJ];
				arrData_a[intJ] = dblSwap;
			}
			else
			{
				doNothing();
			}
		}

		for (intSize = 2; intSize <= intLength; intSize = intSize * 2)
		{
			intHalf = intSize / 2;
			intStep = modPow(intRoot_a, (intP_a - 1) / intSize, intP_a);

			if (blnInverse_a)
			{
				intStep = modPow(intStep, intP_a - 2, intP_a);
			}
			else
			{
				doNothing();
			}

			for (intStart = 0; intStart < intLength; intStart = intStart + intSize)
			{
				intW = 1;

				for (intJ = 0; intJ < intHalf; intJ = intJ + 1)
				{
					intU = arrData_a[intStart + intJ];
					intV = modMul(arrData_a[intStart + intJ + intHalf], intW, intP_a);
					arrData_a[intStart + intJ] = (intU + intV) % intP_a;
					arrData_a[intStart + intJ + intHalf] = (intU - intV + intP_a) % intP_a;
					intW = modMul(intW, intStep, intP_a);
				}
			}
		}

		if (blnInverse_a)
		{
			intInverseLength = modPow(intLength, intP_a - 2, intP_a);

			for (intI = 0; intI < intLength; intI = intI + 1)
			{
				arrData_a[intI] = modMul(arrData_a[intI], intInverseLength, intP_a);
			}
		}
		else
		{
			doNothing();
		}
	}

	// a value in text: digits, or digits then a mark ('...' or '.-.'), one elevation digit and an optional [nudges];
	// returns { strDigits, strMark, strElevation, strNudges } (empty strings where absent), or null if not a value
	function parseValueText(strText_a)
	{
		var objResult = { strDigits: strText_a, strMark: '', strElevation: '', strNudges: '' };
		var intMark = strText_a.indexOf('...');
		var strRest = '';

		if (intMark < 0)
		{
			intMark = strText_a.indexOf('.-.');
		}
		else
		{
			doNothing();
		}

		if (intMark >= 0)
		{
			objResult.strDigits = strText_a.substring(0, intMark);
			objResult.strMark = strText_a.substring(intMark, intMark + 3);
			strRest = strText_a.substring(intMark + 3);
			objResult.strElevation = strRest.substring(0, 1);
			strRest = strRest.substring(1);

			if (strRest !== '')
			{
				if (strRest.charAt(0) === '[' && strRest.charAt(strRest.length - 1) === ']')
				{
					objResult.strNudges = strRest.substring(1, strRest.length - 1);

					if (!isDigits(objResult.strNudges))
					{
						objResult = null;
					}
					else
					{
						doNothing();
					}
				}
				else
				{
					objResult = null;
				}
			}
			else
			{
				doNothing();
			}

			if (objResult !== null && !isDigits(objResult.strElevation))
			{
				objResult = null;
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

		if (objResult !== null && !isDecimalText(objResult.strDigits))
		{
			objResult = null;
		}
		else
		{
			doNothing();
		}

		return objResult;
	}

	// the execution plan: sizes only, nothing is calculated. Walks the tree in evaluation order; with a limit
	// (guard) stops at the first step whose live bytes would exceed it and adds intStoppedAt. A step after a
	// known poison costs nothing, since it will not run.
	function planSteps(intLimitBytes_a)
	{
		var objPlan = { arrSteps: [], intPeakBytes: 0, intUnknownSteps: 0 };
		var objState = { blnStopped: false };
		var objRoot = null;

		function walk(objNode_a)
		{
			var objResult = null;
			var objA = null;
			var objB = null;
			var objEstimate = null;
			var objStep = null;
			var intBytes = 0;

			// the best outcome: every node sized as if it comes out real; plan knows nothing of poison
			if (objNode_a.strOp === 'value')
			{
				objResult = { intTrits: objNode_a.objValue.objBlock.intTrits };

				if (bytesFor(objResult.intTrits) > objPlan.intPeakBytes)
				{
					objPlan.intPeakBytes = bytesFor(objResult.intTrits);
				}
			}
			else if (objNode_a.strOp === 'literal')
			{
				// the parse: known from the digit count alone; the chunk scaling holds the old and new block at once
				objEstimate = { intTritsOut: literalTrits(objNode_a.strText), intWorkBytes: 0 };
				objEstimate.intWorkBytes = bytesFor(objEstimate.intTritsOut);
				intBytes = objNode_a.strText.length + bytesFor(objEstimate.intTritsOut) + objEstimate.intWorkBytes;

				if (objState.blnStopped)
				{
					objResult = { intTrits: 0 };
				}
				else if (intLimitBytes_a >= 0 && intBytes > intLimitBytes_a)
				{
					objState.blnStopped = true;
					objPlan.intStoppedAt = objPlan.arrSteps.length + 1;
					objResult = { intTrits: 0 };
				}
				else
				{
					objPlan.arrSteps.push({ intStep: objPlan.arrSteps.length + 1, strOp: 'literal', intTritsIn: 0, intTritsOperand: objNode_a.strText.length, intTritsOut: objEstimate.intTritsOut, intWorkBytes: objEstimate.intWorkBytes, intBytes: intBytes });

					if (intBytes > objPlan.intPeakBytes)
					{
						objPlan.intPeakBytes = intBytes;
					}

					objResult = { intTrits: objEstimate.intTritsOut };
				}
			}
			else
			{
				objA = walk(objNode_a.arrOperands[0]);
				objB = walk(objNode_a.arrOperands[1]);

				if (objState.blnStopped)
				{
					objResult = { intTrits: 0 };
				}
				else
				{
					objEstimate = estimate(objNode_a.strOp, objA.intTrits, objB.intTrits);
					// live at once: both operands, the result and the FPU workspace
					intBytes = bytesFor(objA.intTrits) + bytesFor(objB.intTrits) + bytesFor(objEstimate.intTritsOut) + objEstimate.intWorkBytes;

					if (intLimitBytes_a >= 0 && intBytes > intLimitBytes_a)
					{
						objState.blnStopped = true;
						objPlan.intStoppedAt = objPlan.arrSteps.length + 1;
						objResult = { intTrits: 0 };
					}
					else
					{
						objStep = { intStep: objPlan.arrSteps.length + 1, strOp: objNode_a.strOp, intTritsIn: objA.intTrits, intTritsOperand: objB.intTrits, intTritsOut: objEstimate.intTritsOut, intWorkBytes: objEstimate.intWorkBytes, intBytes: intBytes };

						if (objNode_a.fnAfter !== null)
						{
							// what the callback does cannot be seen from here: counted, not guessed
							objStep.strNote = 'callback: cost unknown';
							objPlan.intUnknownSteps = objPlan.intUnknownSteps + 1;
						}
						else
						{
							doNothing();
						}

						objPlan.arrSteps.push(objStep);

						if (intBytes > objPlan.intPeakBytes)
						{
							objPlan.intPeakBytes = intBytes;
						}

						objResult = { intTrits: objEstimate.intTritsOut };
					}
				}
			}

			return objResult;
		}

		objRoot = nodeCurrent();
		walk(objRoot);

		return objPlan;
	}

	// the number of positive divisors of a value under 10^12, by trial division
	function primeDivisorCount(objBlock_a)
	{
		var intN = blockToNumber(blockAbs(objBlock_a));
		var intCount = 0;
		var intI = 0;

		if (intN === 0 || intN > 1000000000000)
		{
			throw new Error('JNumber: divisor count only below 10^12 and above 0');
		}

		for (intI = 1; intI * intI <= intN; intI = intI + 1)
		{
			if (intN % intI === 0)
			{
				intCount = intCount + ((intI * intI === intN) ? 1 : 2);
			}
			else
			{
				doNothing();
			}
		}

		return intCount;
	}

	// the shared sieve up to g_intJNumberSieveLimit, built on first use
	function primeSieve()
	{
		var intI = 0;
		var intJ = 0;

		if (g_arrJNumberSieve === null)
		{
			g_arrJNumberSieve = new Uint8Array(g_intJNumberSieveLimit + 1);

			for (intI = 2; intI <= g_intJNumberSieveLimit; intI = intI + 1)
			{
				g_arrJNumberSieve[intI] = 1;
			}

			for (intI = 2; intI * intI <= g_intJNumberSieveLimit; intI = intI + 1)
			{
				if (g_arrJNumberSieve[intI] === 1)
				{
					for (intJ = intI * intI; intJ <= g_intJNumberSieveLimit; intJ = intJ + intI)
					{
						g_arrJNumberSieve[intJ] = 0;
					}
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			doNothing();
		}

		return g_arrJNumberSieve;
	}

	// is the positive block prime: trial division by the small primes, then Miller-Rabin
	function primeTest(objN_a)
	{
		var blnResult = true;
		var blnDecided = false;
		var arrSieve = primeSieve();
		var objOne = blockFromNumber(1);
		var objTwo = blockFromNumber(2);
		var objNMinusOne = blockAdd(objN_a, objOne, -1);
		var objD = null;
		var objX = null;
		var objDiv = null;
		var intS = 0;
		var intR = 0;
		var intI = 0;
		var intRounds = 0;
		var blnComposite = false;

		if (blockSign(objN_a) <= 0 || blockCompare(objN_a, objTwo) < 0)
		{
			blnResult = false;
			blnDecided = true;
		}
		else if (fitsNumber(objN_a) && blockToNumber(objN_a) <= g_intJNumberSieveLimit)
		{
			blnResult = arrSieve[blockToNumber(objN_a)] === 1;
			blnDecided = true;
		}
		else
		{
			doNothing();
		}

		for (intI = 2; intI < 1000 && !blnDecided; intI = intI + 1)
		{
			if (arrSieve[intI] === 1 && blockRemainderSmall(objN_a, intI) === 0)
			{
				blnResult = false;
				blnDecided = true;
			}
			else
			{
				doNothing();
			}
		}

		if (!blnDecided)
		{
			// n - 1 = d * 2^s
			objD = blockCopy(objNMinusOne);

			while (blockRemainderSmall(objD, 2) === 0)
			{
				objDiv = blockDivide(objD, objTwo);
				objD = objDiv.objQuotient;
				intS = intS + 1;
			}

			intRounds = (objN_a.intTrits <= 51) ? 13 : m_arrWitnesses.length;

			for (intI = 0; intI < intRounds && blnResult; intI = intI + 1)
			{
				objX = modPowBlock(blockFromNumber(m_arrWitnesses[intI]), objD, objN_a);
				blnComposite = !(blockCompare(objX, objOne) === 0 || blockCompare(objX, objNMinusOne) === 0);

				for (intR = 1; intR < intS && blnComposite; intR = intR + 1)
				{
					objX = blockDivide(blockMultiply(objX, objX), objN_a).objRemainder;

					if (blockCompare(objX, objNMinusOne) === 0)
					{
						blnComposite = false;
					}
					else
					{
						doNothing();
					}
				}

				if (blnComposite)
				{
					blnResult = false;
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			doNothing();
		}

		return blnResult;
	}

	function proofBothReal(objA_a, objB_a, objMode_a)
	{
		var strA = proofFrom(objA_a, 'real');
		var strB = proofFrom(objB_a, 'real');
		var strResult = null;

		if (strA !== null && strB !== null)
		{
			strResult = strA + '; ' + strB;
		}
		else if (objMode_a.divideByZero)
		{
			strResult = 'mode divideByZero: the tables define the operation on marks';
		}
		else
		{
			doNothing();
		}

		return strResult;
	}

	// where an operand's guarantee comes from, as a discharge string, or null
	function proofFrom(objOperand_a, strGuarantee_a)
	{
		var strResult = null;

		if (proofHas(objOperand_a, strGuarantee_a))
		{
			strResult = objOperand_a.blnLiteral ? ('literal ' + objOperand_a.strValue + ' is ' + strGuarantee_a) : ('step ' + objOperand_a.intStep + ' gives ' + strGuarantee_a);
		}
		else
		{
			doNothing();
		}

		return strResult;
	}

	function proofGivesReal(objA_a, objB_a, objMode_a)
	{
		var arrResult = [];

		if (proofHas(objA_a, 'real') && proofHas(objB_a, 'real'))
		{
			arrResult.push('real');
		}
		else
		{
			doNothing();
		}

		return arrResult;
	}

	function proofHas(objOperand_a, strGuarantee_a)
	{
		var intI = 0;
		var blnResult = false;

		for (intI = 0; intI < objOperand_a.arrGuarantees.length && !blnResult; intI = intI + 1)
		{
			blnResult = objOperand_a.arrGuarantees[intI] === strGuarantee_a;
		}

		return blnResult;
	}

	// what a literal value guarantees
	function proofLiteral(objValue_a)
	{
		var arrResult = [];

		if (!objValue_a.isUndefined())
		{
			arrResult.push('real');

			if (!objValue_a.isZero())
			{
				arrResult.push('nonzero');
			}
			else
			{
				doNothing();
			}

			if (objValue_a.sign() >= 0)
			{
				arrResult.push('nonnegative');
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

		return arrResult;
	}

	// the modes in force, as text
	function proofModes(objMode_a)
	{
		var arrOn = [];
		var strKey = '';

		for (strKey in objMode_a)
		{
			if (objMode_a.hasOwnProperty(strKey) && objMode_a[strKey] === true)
			{
				arrOn.push(strKey);
			}
			else
			{
				doNothing();
			}
		}

		return (arrOn.length === 0) ? 'none' : arrOn.join(', ');
	}

	// how an operand is named in a proof line
	function proofRef(objOperand_a)
	{
		return objOperand_a.blnLiteral ? ('literal ' + objOperand_a.strValue) : ('step ' + objOperand_a.intStep);
	}

	// the proof program of a plan tree: each leaf is claimed and stored in a memory slot, each step loads its first
	// operand's slot, grants what is assumed, applies the axiom operation to the second operand's slot and stores the
	// guarantees it gives; a callback step assumes nothing past it. The axioms table here is the writer's reading of
	// what each operation needs and gives; JControl's axiom operations are the machine's own, so a run checks the
	// one against the other
	function proofWrite(objTree_a, objMode_a)
	{
		var arrRows = [];
		var intSlots = 0;
		var intSteps = 0;
		var intModeMask = (objMode_a.divideByZero ? 1 : 0) + (objMode_a.infinitesimal ? 2 : 0) + (objMode_a.negativePrimes ? 4 : 0);

		function leaf(objNode_a)
		{
			var objValue = (objNode_a.strOp === 'literal') ? fresh().value(objNode_a.strText).valueObject() : objNode_a.objValue;
			var objNumber = fresh().valueLoad(objValue);
			var objOperand = { blnLiteral: true, strValue: objNumber.toString(), arrGuarantees: proofLiteral(objNumber), intStep: 0, intSlot: intSlots };

			arrRows.push(['claim', 'immediate', objOperand.strValue, 'literal ' + objOperand.strValue + ' is ' + objOperand.arrGuarantees.join(', ')]);
			arrRows.push(['store', 'immediate', intSlots, '']);
			intSlots = intSlots + 1;

			return objOperand;
		}

		function visit(objNode_a)
		{
			var objResult = null;
			var objAxioms = null;
			var objA = null;
			var objB = null;
			var strDischarge = null;
			var intI = 0;
			var intGrant = 0;

			if (objNode_a.strOp === 'value' || objNode_a.strOp === 'literal')
			{
				objResult = leaf(objNode_a);
			}
			else
			{
				if (!m_objThis.axioms.hasOwnProperty(objNode_a.strOp))
				{
					throw new Error('JNumber: no axioms for ' + objNode_a.strOp);
				}

				objA = visit(objNode_a.arrOperands[0]);
				objB = visit(objNode_a.arrOperands[1]);
				objAxioms = m_objThis.axioms[objNode_a.strOp];
				intSteps = intSteps + 1;
				arrRows.push(['load', 'direct', objA.intSlot, 'step ' + intSteps + ': ' + objNode_a.strOp + ' of ' + proofRef(objA) + ' and ' + proofRef(objB)]);

				for (intI = 0; intI < objAxioms.arrNeeds.length; intI = intI + 1)
				{
					strDischarge = objAxioms.arrNeeds[intI].fnDischarge(objA, objB, objMode_a);

					if (strDischarge === null)
					{
						// granted: the reader is asked to accept it, and what the axiom gives is read as if it held
						intGrant = intI + 1;
						arrRows.push(['grant', 'immediate', intGrant, 'assumed: ' + objAxioms.arrNeeds[intI].strName + ' (' + objAxioms.arrNeeds[intI].strStatement + ')']);
						objA = { blnLiteral: objA.blnLiteral, strValue: objA.strValue, arrGuarantees: objA.arrGuarantees.concat((intI === 0) ? ['real'] : []), intStep: objA.intStep, intSlot: objA.intSlot };
						objB = { blnLiteral: objB.blnLiteral, strValue: objB.strValue, arrGuarantees: objB.arrGuarantees.concat((intI === 0) ? ['real'] : ['nonzero']), intStep: objB.intStep, intSlot: objB.intSlot };
					}
					else
					{
						arrRows.push(['note', 'immediate', 0, 'needs ' + objAxioms.arrNeeds[intI].strName + ': ' + strDischarge]);
					}
				}

				arrRows.push(['axiom' + objNode_a.strOp.charAt(0).toUpperCase() + objNode_a.strOp.substring(1), 'direct', objB.intSlot, '']);
				objResult = { blnLiteral: false, strValue: '', arrGuarantees: objAxioms.fnGives(objA, objB, objMode_a), intStep: intSteps, intSlot: intSlots };

				if (objNode_a.fnAfter !== null)
				{
					objResult.arrGuarantees = [];
					arrRows.push(['assume', 'immediate', 0, 'callback: a callback may replace this result with anything; nothing is guaranteed past it']);
				}
				else
				{
					doNothing();
				}

				arrRows.push(['store', 'immediate', intSlots, 'step ' + intSteps + ' gives ' + ((objResult.arrGuarantees.length === 0) ? 'nothing' : objResult.arrGuarantees.join(', '))]);
				intSlots = intSlots + 1;
			}

			return objResult;
		}

		arrRows.push(['proofMode', 'immediate', intModeMask, 'modes: ' + proofModes(objMode_a)]);
		visit(objTree_a);

		return arrRows;
	}

	// adds an operation to the plan: the instance so far on the left, the operand on the right
	function queue(strOp_a, varOperand_a, fnAfter_a)
	{
		if (fnAfter_a !== undefined && typeof fnAfter_a !== 'function')
		{
			throw new Error('JNumber: ' + strOp_a + ' callback must be a function');
		}

		m_objPlan = { strOp: strOp_a, arrOperands: [nodeCurrent(), nodeFrom(varOperand_a)], fnAfter: (fnAfter_a === undefined) ? null : fnAfter_a };
	}

	function requireInfinitesimal(strWhat_a)
	{
		if (!m_objMode.infinitesimal)
		{
			throw new Error('JNumber: ' + strWhat_a + ' needs infinitesimal mode on');
		}

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: ' + strWhat_a + ' needs an evaluated value; call result() first');
		}

		if (m_objValue.strState !== 'real')
		{
			throw new Error('JNumber: ' + strWhat_a + ' of an undefined value');
		}
	}

	// the current value, which must be evaluated, real and (with infinitesimals on) exact, for the functions that need a plain integer
	function requireReal(strWhat_a)
	{
		literalForce();

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: ' + strWhat_a + ' needs an evaluated value; call result() first');
		}

		if (m_objValue.strState !== 'real')
		{
			throw new Error('JNumber: ' + strWhat_a + ' of an undefined value');
		}

		if (m_objValue.intOffset !== 0)
		{
			throw new Error('JNumber: ' + strWhat_a + ' of an infinitesimal; take standardPart() first');
		}

		return m_objValue;
	}

	// cos(x / d) at the scale
	function scaledCos(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);

		return fixedRound(fixedCos(fixedArgument(objX_a, objDenominator_a, objW), objW), fixedPower(10, intGuard_a));
	}

	// exp(x / d) at the scale
	function scaledExp(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);

		return fixedRound(fixedExp(fixedArgument(objX_a, objDenominator_a, objW), objW), fixedPower(10, intGuard_a));
	}

	// ln(x / d) at the scale; x / d > 0
	function scaledLog(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);

		return fixedRound(fixedLog(fixedArgument(objX_a, objDenominator_a, objW), objW), fixedPower(10, intGuard_a));
	}

	// pi x / d at the scale; x and d are ignored
	function scaledPi(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);

		return fixedRound(fixedPi(objW).multiply(objX_a).divide(objDenominator_a).result(), fixedPower(10, intGuard_a));
	}

	// sin(x / d) at the scale
	function scaledSin(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);

		return fixedRound(fixedSin(fixedArgument(objX_a, objDenominator_a, objW), objW), fixedPower(10, intGuard_a));
	}

	// sqrt(x / d) at the scale; x / d >= 0
	function scaledSqrt(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objG = fixedPower(10, intGuard_a);
		var objRadicand = null;

		if (objX_a.sign() * objDenominator_a.sign() < 0)
		{
			throw new Error('JMatrix: sqrt of a negative');
		}

		// floor(sqrt(x * scale^2 * G^2 / d)), then rounded down by G
		objRadicand = number(objX_a).abs().multiply(objScale_a).multiply(objScale_a).multiply(objG).multiply(objG).divide(number(objDenominator_a).abs()).result().sqrt();

		return fixedRound(objRadicand, objG);
	}

	// tan(x / d) at the scale: sin over cos at the guarded precision, one rounding; a pole throws
	function scaledTan(objX_a, objDenominator_a, objScale_a, intGuard_a)
	{
		var objW = fixedUnit(objScale_a, intGuard_a);
		var objArgument = fixedArgument(objX_a, objDenominator_a, objW);
		var objCos = fixedCos(objArgument, objW);

		if (objCos.isZero())
		{
			throw new Error('JMatrix: tan at a pole');
		}

		return fixedRound(number(fixedSin(objArgument, objW)).multiply(objScale_a).result(), objCos);
	}

	// infinitesimal tier of a + b (b already negated for subtraction): elevations add with sign, nudges add or
	// cancel by count, ten elevations carry one unit into the base, surviving nudges are promoted to elevation 1
	function tierAdd(objResult_a, objA_a, objB_a)
	{
		var intElevation = objA_a.intOffset * objA_a.intElevation + objB_a.intOffset * objB_a.intElevation;
		var intCompare = blockCompare(objA_a.objNudges, objB_a.objNudges);
		var objNudges = null;
		var intNudgeDirection = 0;
		var intCarry = 0;

		if (objA_a.intOffset === objB_a.intOffset || objA_a.intOffset === 0 || objB_a.intOffset === 0)
		{
			objNudges = blockAdd(objA_a.objNudges, objB_a.objNudges, 1);
			intNudgeDirection = (objA_a.intOffset !== 0) ? objA_a.intOffset : objB_a.intOffset;
		}
		else if (intCompare >= 0)
		{
			objNudges = blockAdd(objA_a.objNudges, objB_a.objNudges, -1);
			intNudgeDirection = objA_a.intOffset;
		}
		else
		{
			objNudges = blockAdd(objB_a.objNudges, objA_a.objNudges, -1);
			intNudgeDirection = objB_a.intOffset;
		}

		if (Math.abs(intElevation) >= m_intRadix)
		{
			intCarry = (intElevation > 0) ? Math.floor(intElevation / m_intRadix) : -Math.floor(-intElevation / m_intRadix);
			intElevation = intElevation - intCarry * m_intRadix;
			objResult_a.objBlock = blockAdd(objResult_a.objBlock, blockFromNumber(intCarry), 1);
		}
		else
		{
			doNothing();
		}

		if (intElevation === 0)
		{
			if (blockIsZero(objNudges))
			{
				objResult_a.intOffset = 0;
				objResult_a.intElevation = 0;
				objResult_a.objNudges = blockNew(0);
			}
			else
			{
				objResult_a.intOffset = intNudgeDirection;
				objResult_a.intElevation = 1;
				objResult_a.objNudges = objNudges;
			}
		}
		else
		{
			objResult_a.intOffset = (intElevation > 0) ? 1 : -1;
			objResult_a.intElevation = Math.abs(intElevation);
			objResult_a.objNudges = objNudges;
		}
	}

	// infinitesimal tier of a / b: elevations floor-divide, nudge counts subtract (the offset flips when the
	// divisor carries more), an exact dividend over an offset divisor takes the opposite offset
	function tierDivide(objResult_a, objA_a, objB_a)
	{
		var objNudges = blockAdd(objA_a.objNudges, objB_a.objNudges, -1);
		var intOffset = 0;
		var intElevation = 0;

		if (objA_a.intOffset === 0 && objB_a.intOffset !== 0)
		{
			intOffset = -objB_a.intOffset;
			intElevation = objB_a.intElevation;
		}
		else if (objB_a.intOffset === 0)
		{
			intOffset = objA_a.intOffset;
			intElevation = objA_a.intElevation;
		}
		else
		{
			intOffset = objA_a.intOffset * objB_a.intOffset;
			intElevation = Math.floor(objA_a.intElevation / objB_a.intElevation);
		}

		if (blockSign(objNudges) < 0)
		{
			intOffset = -intOffset;
			objNudges = blockNegate(objNudges);
		}
		else
		{
			doNothing();
		}

		if (intElevation === 0 && intOffset !== 0)
		{
			intElevation = 1;
		}
		else
		{
			doNothing();
		}

		objResult_a.intOffset = intOffset;
		objResult_a.intElevation = (intOffset === 0) ? 0 : intElevation;
		objResult_a.objNudges = (intOffset === 0) ? blockNew(0) : objNudges;
	}

	// infinitesimal tier of a * b (tally rule): elevations multiply, nudge counts add, offsets follow the sign rule,
	// products past the radix carry whole units into the base
	function tierMultiply(objResult_a, objA_a, objB_a)
	{
		var intOffset = objA_a.intOffset * objB_a.intOffset;
		var intElevation = objA_a.intElevation * objB_a.intElevation;
		var intCarry = 0;

		if (intOffset === 0)
		{
			objResult_a.intOffset = 0;
			objResult_a.intElevation = 0;
			objResult_a.objNudges = blockNew(0);
		}
		else
		{
			intCarry = Math.floor(intElevation / m_intRadix);
			intElevation = intElevation - intCarry * m_intRadix;

			if (intCarry > 0)
			{
				objResult_a.objBlock = blockAdd(objResult_a.objBlock, blockFromNumber(intCarry * intOffset), 1);
			}
			else
			{
				doNothing();
			}

			objResult_a.intOffset = (intElevation === 0) ? 0 : intOffset;
			objResult_a.intElevation = intElevation;
			objResult_a.objNudges = (intElevation === 0) ? blockNew(0) : blockAdd(objA_a.objNudges, objB_a.objNudges, 1);
		}
	}

	// the infinitesimal suffix: ...e[n] or .-.e[n], nothing for an exact value
	function tierToString(objValue_a)
	{
		var strResult = '';

		if (objValue_a.intOffset !== 0)
		{
			strResult = ((objValue_a.intOffset > 0) ? '...' : '.-.') + objValue_a.intElevation;

			if (!blockIsZero(objValue_a.objNudges))
			{
				strResult = strResult + '[' + blockToString(objValue_a.objNudges) + ']';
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

		return strResult;
	}

	function valueCopy(objValue_a)
	{
		return { objBlock: blockCopy(objValue_a.objBlock), strState: objValue_a.strState, blnGhost: objValue_a.blnGhost, intOffset: objValue_a.intOffset, intElevation: objValue_a.intElevation, objNudges: blockCopy(objValue_a.objNudges) };
	}

	// a value from a number, a decimal string (with an optional infinitesimal suffix), # or #', or packed bytes
	function valueFrom(varOperand_a)
	{
		var objResult = valueNew(blockNew(0));
		var objParsed = null;

		if (typeof varOperand_a === 'number')
		{
			objResult.objBlock = blockFromNumber(varOperand_a);
		}
		else if (typeof varOperand_a === 'string')
		{
			if (varOperand_a === '#')
			{
				objResult.strState = 'poison';
			}
			else if (varOperand_a === "#'")
			{
				objResult.strState = 'ghost';
			}
			else
			{
				objParsed = parseValueText(varOperand_a);

				if (objParsed === null)
				{
					throw new Error('JNumber: not a value: ' + varOperand_a);
				}

				objResult.objBlock = blockFromString(objParsed.strDigits);

				if (objParsed.strMark !== '')
				{
					objResult.intOffset = (objParsed.strMark === '...') ? 1 : -1;
					objResult.intElevation = parseInt(objParsed.strElevation, 10);

					if (objParsed.strNudges !== '')
					{
						objResult.objNudges = blockFromString(objParsed.strNudges);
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
		}
		else if (varOperand_a instanceof Uint8Array)
		{
			objResult.objBlock = blockFromBytes(varOperand_a);
		}
		else if (varOperand_a instanceof JNumber)
		{
			if (varOperand_a.planNode() !== null && varOperand_a.planNode().strOp !== 'literal')
			{
				throw new Error('JNumber: operand has a pending plan; call result() first');
			}

			objResult = valueCopy(varOperand_a.valueObject());
		}
		else
		{
			throw new Error('JNumber: operand must be a number, a decimal string, a Uint8Array or a JNumber');
		}

		return objResult;
	}

	// what a callback returned, as a value record: a JNumber is evaluated first when it carries a plan (its own
	// stop or abort then applies), anything else goes through valueFrom
	function valueFromReturned(varReturned_a)
	{
		if (varReturned_a instanceof JNumber && varReturned_a.planNode() !== null)
		{
			varReturned_a.result();
		}
		else
		{
			doNothing();
		}

		return valueFrom(varReturned_a);
	}

	function valueNew(objBlock_a)
	{
		return { objBlock: objBlock_a, strState: 'real', blnGhost: false, intOffset: 0, intElevation: 0, objNudges: blockNew(0) };
	}

	// one operation on two evaluated values: the poison and ghost tables first, then the block, then the
	// infinitesimal tier when that mode is on
	function valueOperate(strOp_a, objA_a, objB_a)
	{
		var objResult = null;
		var objDiv = null;
		var blnDone = false;

		if ((objA_a.strState !== 'real' || objB_a.strState !== 'real') && !m_objMode.divideByZero)
		{
			throw new Error('JNumber: undefined value with divideByZero off');
		}

		if (objA_a.strState === 'poison' || objB_a.strState === 'poison')
		{
			objResult = valueUndefined('poison');
			blnDone = true;
		}
		else if (objA_a.strState === 'ghost' || objB_a.strState === 'ghost')
		{
			if (strOp_a === 'add' || strOp_a === 'subtract')
			{
				if (objA_a.strState === 'ghost' && objB_a.strState === 'ghost')
				{
					objResult = valueUndefined('ghost');
				}
				else if (objA_a.strState === 'ghost')
				{
					objResult = valueCopy(objB_a);

					if (strOp_a === 'subtract')
					{
						objResult.objBlock = blockNegate(objResult.objBlock);
						objResult.intOffset = -objResult.intOffset;
					}
					else
					{
						doNothing();
					}
				}
				else
				{
					objResult = valueCopy(objA_a);
				}
			}
			else if (strOp_a === 'multiply')
			{
				objResult = valueUndefined('ghost');
			}
			else
			{
				// a ghost denominator is a hard error; a ghost numerator behaves as the zero it acts like
				objResult = valueUndefined((objB_a.strState === 'ghost') ? 'poison' : 'ghost');
			}

			blnDone = true;
		}
		else
		{
			doNothing();
		}

		if (!blnDone)
		{
			if (strOp_a === 'add' || strOp_a === 'subtract')
			{
				objResult = valueNew(blockAdd(objA_a.objBlock, objB_a.objBlock, (strOp_a === 'add') ? 1 : -1));

				if (m_objMode.infinitesimal)
				{
					tierAdd(objResult, objA_a, (strOp_a === 'add') ? objB_a : { intOffset: -objB_a.intOffset, intElevation: objB_a.intElevation, objNudges: objB_a.objNudges });
				}
				else
				{
					doNothing();
				}
			}
			else if (strOp_a === 'multiply')
			{
				objResult = valueNew(blockMultiply(objA_a.objBlock, objB_a.objBlock));

				if (m_objMode.infinitesimal)
				{
					tierMultiply(objResult, objA_a, objB_a);
				}
				else
				{
					doNothing();
				}
			}
			else if (blockIsZero(objB_a.objBlock) && (!m_objMode.infinitesimal || objB_a.intOffset === 0))
			{
				if (!m_objMode.divideByZero)
				{
					throw new Error('JNumber: division by zero');
				}

				objResult = valueUndefined(objB_a.blnGhost ? 'ghost' : 'poison');
			}
			else if (blockIsZero(objB_a.objBlock) && !blockIsZero(objA_a.objBlock))
			{
				// a real over a pure infinitesimal is an infinite, and no infinite tier exists: fail, not poison
				throw new Error('JNumber: a real divided by a pure infinitesimal is an infinite; no infinite tier exists');
			}
			else if (blockIsZero(objB_a.objBlock))
			{
				// a pure infinitesimal denominator under a zero base: 0 / 0, which takes the denominator's policy
				objResult = valueUndefined(objB_a.blnGhost ? 'ghost' : 'poison');
			}
			else if (strOp_a === 'remainder')
			{
				if (objA_a.intOffset !== 0 || objB_a.intOffset !== 0)
				{
					throw new Error('JNumber: remainder of infinitesimals is not defined');
				}

				objResult = valueNew(blockDivide(objA_a.objBlock, objB_a.objBlock).objRemainder);
			}
			else
			{
				objDiv = blockDivide(objA_a.objBlock, objB_a.objBlock);
				objResult = valueNew(objDiv.objQuotient);

				if (m_objMode.infinitesimal)
				{
					tierDivide(objResult, objA_a, objB_a);
				}
				else
				{
					doNothing();
				}
			}
		}
		else
		{
			doNothing();
		}

		return objResult;
	}

	function valueToString(objValue_a)
	{
		var strResult = '';

		if (objValue_a.strState === 'poison')
		{
			strResult = '#';
		}
		else if (objValue_a.strState === 'ghost')
		{
			strResult = "#'";
		}
		else
		{
			strResult = blockToString(objValue_a.objBlock) + tierToString(objValue_a);
		}

		return strResult;
	}

	function valueUndefined(strState_a)
	{
		var objResult = valueNew(blockNew(0));

		objResult.strState = strState_a;

		return objResult;
	}
	this.abs = function(fnAfter_a)
	{
		var objValue = requireReal('abs');

		m_objValue = valueNew(blockAbs(objValue.objBlock));
		afterImmediate('abs', fnAfter_a);

		return m_objThis;
	};

	this.add = function(varOperand_a, fnAfter_a)
	{
		queue('add', varOperand_a, fnAfter_a);

		return m_objThis;
	};

	// public
	// the axioms of the operations, for proof(): what each assumes and what it guarantees, under the modes in
	// force; extend by assignment. Each entry:
	//   arrNeeds: obligations { strName, fnDischarge(objA, objB, objMode) -> discharge string or null }, where objA
	//             and objB describe the operands: { blnLiteral, strValue, arrGuarantees, intStep }
	//   fnGives(objA, objB, objMode) -> the guarantees the result carries ('real', 'nonzero', 'nonnegative')
	this.axioms = {};

	this.axioms.add = {
		arrNeeds: [{ strName: 'operands defined', strStatement: 'a + b is defined for real a and b; on a mark the divideByZero tables apply', fnDischarge: proofBothReal }],
		fnGives: function(objA_a, objB_a, objMode_a)
		{
			var arrResult = proofGivesReal(objA_a, objB_a, objMode_a);

			if (proofHas(objA_a, 'nonnegative') && proofHas(objB_a, 'nonnegative'))
			{
				arrResult.push('nonnegative');
			}
			else
			{
				doNothing();
			}

			return arrResult;
		}
	};

	this.axioms.divide = {
		arrNeeds: [
			{ strName: 'operands defined', strStatement: 'a / b is defined for real a and b; on a mark the divideByZero tables apply', fnDischarge: proofBothReal },
			{ strName: 'divisor nonzero', strStatement: 'b is not 0, or divideByZero is on and a / 0 is the mark # (#\' under an upTack)', fnDischarge: function(objA_a, objB_a, objMode_a)
			{
				var strResult = proofFrom(objB_a, 'nonzero');

				if (strResult === null && objMode_a.divideByZero)
				{
					strResult = 'mode divideByZero: a zero divisor gives a mark, not an error';
				}
				else
				{
					doNothing();
				}

				return strResult;
			} }
		],
		fnGives: function(objA_a, objB_a, objMode_a)
		{
			var arrResult = [];

			if (proofHas(objA_a, 'real') && proofHas(objB_a, 'real') && proofHas(objB_a, 'nonzero'))
			{
				arrResult.push('real');

				if (proofHas(objA_a, 'nonnegative') && proofHas(objB_a, 'nonnegative'))
				{
					arrResult.push('nonnegative');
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

			return arrResult;
		}
	};

	this.axioms.multiply = {
		arrNeeds: [{ strName: 'operands defined', strStatement: 'a * b is defined for real a and b; on a mark the divideByZero tables apply', fnDischarge: proofBothReal }],
		fnGives: function(objA_a, objB_a, objMode_a)
		{
			var arrResult = proofGivesReal(objA_a, objB_a, objMode_a);

			if (proofHas(objA_a, 'nonzero') && proofHas(objB_a, 'nonzero'))
			{
				arrResult.push('nonzero');
			}
			else
			{
				doNothing();
			}

			if (proofHas(objA_a, 'nonnegative') && proofHas(objB_a, 'nonnegative'))
			{
				arrResult.push('nonnegative');
			}
			else
			{
				doNothing();
			}

			return arrResult;
		}
	};

	this.axioms.remainder = {
		arrNeeds: [
			{ strName: 'operands defined', strStatement: 'a mod b is defined for real a and b; on a mark the divideByZero tables apply', fnDischarge: proofBothReal },
			{ strName: 'divisor nonzero', strStatement: 'b is not 0, or divideByZero is on and the result is a mark', fnDischarge: function(objA_a, objB_a, objMode_a)
			{
				var strResult = proofFrom(objB_a, 'nonzero');

				if (strResult === null && objMode_a.divideByZero)
				{
					strResult = 'mode divideByZero: a zero divisor gives a mark, not an error';
				}
				else
				{
					doNothing();
				}

				return strResult;
			} }
		],
		fnGives: function(objA_a, objB_a, objMode_a)
		{
			var arrResult = [];

			if (proofHas(objA_a, 'real') && proofHas(objB_a, 'real') && proofHas(objB_a, 'nonzero'))
			{
				arrResult.push('real');
			}
			else
			{
				doNothing();
			}

			return arrResult;
		}
	};

	this.axioms.subtract = {
		arrNeeds: [{ strName: 'operands defined', strStatement: 'a - b is defined for real a and b; on a mark the divideByZero tables apply', fnDischarge: proofBothReal }],
		fnGives: proofGivesReal
	};

	// C(n, k) with this value as n, done at once: the product n (n - 1) ... (n - k + 1) over k!, exact at each step
	this.binomial = function(intK_a, fnAfter_a)
	{
		var objValue = requireReal('binomial');
		var objResult = number(1);
		var objN = fresh().valueLoad(valueCopy(objValue));
		var intI = 0;

		if (intK_a % 1 !== 0)
		{
			throw new Error('JNumber: binomial needs a whole k');
		}

		if (intK_a < 0 || (objN.sign() >= 0 && objN.compare(intK_a) < 0))
		{
			objResult = number(0);
		}
		else
		{
			for (intI = 0; intI < intK_a; intI = intI + 1)
			{
				objResult = number(objResult).multiply(number(objN).subtract(intI)).divide(intI + 1).result();
			}
		}

		m_objValue = valueFrom(objResult);
		afterImmediate('binomial', fnAfter_a);

		return m_objThis;
	};

	// the memory block itself: { arrData: Uint8Array, intTrits }. For JNumber's own use.
	this.block = function()
	{
		return requireReal('block').objBlock;
	};

	// -1, 0 or 1: this value against the operand, base first, then offset, elevation and nudges
	this.compare = function(varOperand_a)
	{
		var objOther = valueFrom(varOperand_a);
		var intResult = 0;

		literalForce();

		if (m_objPlan !== null || m_objValue.strState !== 'real' || objOther.strState !== 'real')
		{
			throw new Error('JNumber: compare needs two evaluated real values');
		}

		intResult = blockCompare(m_objValue.objBlock, objOther.objBlock);

		if (intResult === 0 && m_objMode.infinitesimal)
		{
			if (m_objValue.intOffset !== objOther.intOffset)
			{
				intResult = (m_objValue.intOffset > objOther.intOffset) ? 1 : -1;
			}
			else if (m_objValue.intOffset !== 0)
			{
				if (m_objValue.intElevation !== objOther.intElevation)
				{
					intResult = ((m_objValue.intElevation > objOther.intElevation) ? 1 : -1) * m_objValue.intOffset;
				}
				else
				{
					intResult = blockCompare(m_objValue.objNudges, objOther.objNudges) * m_objValue.intOffset;
				}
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

		return intResult;
	};

	// how many digits this value has in a radix (the sign not counted; 0 has one digit)
	this.digitCount = function(intRadix_a)
	{
		return digitsOf(requireReal('digitCount'), intRadix_a).length;
	};

	// the sum of this value's digits in a radix, as a JNumber (the sign not counted)
	this.digitSum = function(intRadix_a)
	{
		var arrDigits = digitsOf(requireReal('digitSum'), intRadix_a);
		var objSum = number(0);
		var intI = 0;

		for (intI = 0; intI < arrDigits.length; intI = intI + 1)
		{
			objSum = number(objSum).add(arrDigits[intI]).result();
		}

		return objSum;
	};

	this.divide = function(varOperand_a, fnAfter_a)
	{
		queue('divide', varOperand_a, fnAfter_a);

		return m_objThis;
	};

	// the quotient and remainder by the operand in one go, done at once: { objQuotient, objRemainder } as new
	// JNumbers (truncated, the remainder taking the sign of this value); this value is unchanged
	this.divmod = function(varOperand_a)
	{
		var objValue = requireReal('divmod');
		var objOther = valueFrom(varOperand_a);
		var objDivision = null;

		if (objOther.strState !== 'real' || blockIsZero(objOther.objBlock))
		{
			throw new Error('JNumber: divmod needs a real, nonzero operand');
		}

		objDivision = blockDivide(objValue.objBlock, objOther.objBlock);

		return { objQuotient: fresh().valueLoad(valueNew(objDivision.objQuotient)).mode(m_objMode), objRemainder: fresh().valueLoad(valueNew(objDivision.objRemainder)).mode(m_objMode) };
	};

	// marks the value: a division by it, were it zero, gives the poison (the default, made explicit)
	this.downTack = function()
	{
		literalForce();

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: downTack needs an evaluated value; call result() first');
		}

		if (m_objValue.strState !== 'real')
		{
			throw new Error('JNumber: cannot mark an undefined value');
		}

		m_objValue.blnGhost = false;

		return m_objThis;
	};

	this.elevateDown = function()
	{
		literalForce();

		requireInfinitesimal('elevateDown');

		if (m_objValue.intOffset === 0)
		{
			throw new Error('JNumber: elevateDown of an exact value');
		}

		m_objValue.intElevation = m_objValue.intElevation - 1;

		if (m_objValue.intElevation === 0)
		{
			if (blockIsZero(m_objValue.objNudges))
			{
				m_objValue.intOffset = 0;
			}
			else
			{
				m_objValue.intElevation = 1;
				m_objValue.objNudges = blockNew(0);
			}
		}
		else
		{
			doNothing();
		}

		return m_objThis;
	};

	this.elevateUp = function()
	{
		literalForce();

		requireInfinitesimal('elevateUp');

		if (m_objValue.intOffset === 0)
		{
			throw new Error('JNumber: elevateUp of an exact value');
		}

		m_objValue.intElevation = m_objValue.intElevation + 1;

		if (m_objValue.intElevation >= m_intRadix)
		{
			m_objValue.objBlock = blockAdd(m_objValue.objBlock, blockFromNumber(m_objValue.intOffset), 1);
			m_objValue.intOffset = 0;
			m_objValue.intElevation = 0;
			m_objValue.objNudges = blockNew(0);
		}
		else
		{
			doNothing();
		}

		return m_objThis;
	};

	this.equal = function(varOperand_a)
	{
		return m_objThis.compare(varOperand_a) === 0;
	};

	// the number of factors: for a prime 2, or 4 with negativePrimes on (+-1 and +-p); otherwise the count of
	// positive divisors (doubled with negativePrimes on), by trial division, for values under 10^12
	this.factorCount = function()
	{
		var objValue = requireReal('factorCount');
		var intCount = 0;

		if (m_objThis.isPrime())
		{
			intCount = 2;
		}
		else
		{
			intCount = primeDivisorCount(objValue.objBlock);
		}

		if (m_objMode.negativePrimes)
		{
			intCount = intCount * 2;
		}
		else
		{
			doNothing();
		}

		return intCount;
	};

	// n! with this value as n, done at once
	this.factorial = function(fnAfter_a)
	{
		var objValue = requireReal('factorial');
		var objResult = number(1);
		var objI = number(2);
		var objN = fresh().valueLoad(valueCopy(objValue));

		if (objN.sign() < 0)
		{
			throw new Error('JNumber: factorial of a negative');
		}

		while (objI.compare(objN) <= 0)
		{
			objResult = number(objResult).multiply(objI).result();
			objI = number(objI).add(1).result();
		}

		m_objValue = valueFrom(objResult);
		afterImmediate('factorial', fnAfter_a);

		return m_objThis;
	};

	// the exact functions of this value, each an entry you can call or replace; extend by assignment
	this.functions = {};
	// cos of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.cos = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledCos(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// exp of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.exp = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledExp(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// log of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.log = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledLog(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// pi x this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.pi = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledPi(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// a value of exactly the trits given (the top trit nonzero), each trit from Math.random()
	this.functions.random = function(intTrits_a)
	{
		var arrTrits = [];
		var intI = 0;
		var intTrit = 0;

		if (intTrits_a % 1 !== 0 || intTrits_a < 1)
		{
			throw new Error('JNumber: random needs a whole number of trits of at least 1');
		}

		for (intI = 0; intI < intTrits_a; intI = intI + 1)
		{
			intTrit = Math.floor(Math.random() * 3) - 1;

			if (intI === intTrits_a - 1 && intTrit === 0)
			{
				intTrit = (Math.random() < 0.5) ? 1 : -1;
			}
			else
			{
				doNothing();
			}

			arrTrits.push(intTrit);
		}

		return fresh().valueLoad(valueNew(blockFromTrits(arrTrits)));
	};

	// sin of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.sin = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledSin(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// sqrt of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.sqrt = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledSqrt(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// tan of this value over the denominator, at the scale: round(f(x / d) x scale), exact; guard digits default 15
	this.functions.tan = function(varDenominator_a, varScale_a, intGuard_a)
	{
		return scaledTan(m_objThis, number(varDenominator_a), number(varScale_a), (intGuard_a === undefined) ? 15 : intGuard_a);
	};

	// this value becomes its greatest common divisor with the operand, non-negative. Euclid on the blocks.
	this.gcd = function(varOperand_a, fnAfter_a)
	{
		var objValue = requireReal('gcd');
		var objOther = valueFrom(varOperand_a);
		var objA = null;
		var objB = null;
		var objT = null;

		if (objOther.strState !== 'real')
		{
			throw new Error('JNumber: gcd needs a real operand');
		}

		objA = blockAbs(objValue.objBlock);
		objB = blockAbs(objOther.objBlock);

		while (!blockIsZero(objB))
		{
			objT = blockDivide(objA, objB).objRemainder;
			objA = objB;
			objB = objT;
		}

		m_objValue = valueNew(objA);
		afterImmediate('gcd', fnAfter_a);

		return m_objThis;
	};

	this.greaterThan = function(varOperand_a)
	{
		return m_objThis.compare(varOperand_a) > 0;
	};

	// as plan(), but stops at the first step that would exceed the limit; intStoppedAt is then the step number
	this.guard = function(intMegabytes_a)
	{
		return planSteps(intMegabytes_a * 1048576);
	};

	// whether this value is a whole power of a base b >= 2 (b^0 = 1 counts)
	this.isPowerOf = function(varBase_a)
	{
		var objValue = requireReal('isPowerOf');
		var objBase = number(varBase_a);
		var objN = fresh().valueLoad(valueCopy(objValue));
		var blnResult = false;

		if (objBase.compare(2) < 0)
		{
			throw new Error('JNumber: isPowerOf needs a base of at least 2');
		}

		if (objN.sign() > 0)
		{
			while (number(objN).remainder(objBase).result().isZero())
			{
				objN = number(objN).divide(objBase).result();
			}

			blnResult = objN.equal(1);
		}
		else
		{
			doNothing();
		}

		return blnResult;
	};

	// a prime: with negativePrimes off, a positive integer with exactly two positive factors; on, a member of P or negP
	this.isPrime = function()
	{
		var objValue = requireReal('isPrime');
		var blnResult = false;

		if (blockSign(objValue.objBlock) > 0)
		{
			blnResult = primeTest(objValue.objBlock);
		}
		else if (blockSign(objValue.objBlock) < 0 && m_objMode.negativePrimes)
		{
			blnResult = primeTest(blockAbs(objValue.objBlock));
		}
		else
		{
			doNothing();
		}

		return blnResult;
	};

	// Miller-Rabin with the witnesses given (an array of small numbers): true when no witness shows the value
	// composite. Deterministic only within the range the witnesses cover; isPrime chooses them for that.
	this.isProbablePrime = function(arrWitnesses_a)
	{
		var objValue = requireReal('isProbablePrime');
		var objN = fresh().valueLoad(valueCopy(objValue)).abs();
		var objD = null;
		var objX = null;
		var objNMinusOne = null;
		var intS = 0;
		var intI = 0;
		var intR = 0;
		var blnResult = true;
		var blnComposite = false;

		if (objN.compare(2) < 0)
		{
			blnResult = false;
		}
		else if (objN.compare(4) < 0)
		{
			blnResult = true;
		}
		else if (number(objN).remainder(2).result().isZero() || number(objN).remainder(3).result().isZero())
		{
			// an even n, or a multiple of 3 (which the Montgomery form cannot take, and which is composite past 3)
			blnResult = false;
		}
		else
		{
			objNMinusOne = number(objN).subtract(1).result();
			objD = number(objNMinusOne);

			while (number(objD).remainder(2).result().isZero())
			{
				objD = number(objD).divide(2).result();
				intS = intS + 1;
			}

			for (intI = 0; intI < arrWitnesses_a.length && blnResult; intI = intI + 1)
			{
				objX = number(arrWitnesses_a[intI]).remainder(objN).result();

				if (!objX.isZero() && !objX.equal(1) && !objX.equal(objNMinusOne))
				{
					objX = number(objX).modPow(objD, objN);

					if (!objX.equal(1) && !objX.equal(objNMinusOne))
					{
						blnComposite = true;

						for (intR = 1; intR < intS && blnComposite; intR = intR + 1)
						{
							objX = number(objX).multiply(objX).remainder(objN).result();

							if (objX.equal(objNMinusOne))
							{
								blnComposite = false;
							}
							else
							{
								doNothing();
							}
						}

						blnResult = !blnComposite;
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
		}

		return blnResult;
	};

	// whether this value is a perfect square
	this.isSquare = function()
	{
		var objValue = requireReal('isSquare');
		var objN = fresh().valueLoad(valueCopy(objValue));
		var objRoot = null;
		var blnResult = false;

		if (objN.sign() >= 0)
		{
			objRoot = number(objN).sqrt();
			blnResult = number(objRoot).multiply(objRoot).result().equal(objN);
		}
		else
		{
			doNothing();
		}

		return blnResult;
	};

	this.isUndefined = function()
	{
		literalForce();

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: isUndefined needs an evaluated value; call result() first');
		}

		return m_objValue.strState !== 'real';
	};

	this.isZero = function()
	{
		return requireReal('isZero').objBlock.intTrits === 0;
	};

	// the Jacobi symbol (this / n) for an odd positive n: 1, -1 or 0
	this.jacobi = function(varN_a)
	{
		var objValue = requireReal('jacobi');
		var objA = number(fresh().valueLoad(valueCopy(objValue)));
		var objN = number(varN_a);
		var objT = null;
		var objNMod8 = null;
		var intResult = 1;

		if (objN.sign() <= 0 || number(objN).remainder(2).result().isZero())
		{
			throw new Error('JNumber: jacobi needs an odd positive n');
		}

		objA = number(objA).remainder(objN).result();

		if (objA.sign() < 0)
		{
			objA = number(objA).add(objN).result();
		}
		else
		{
			doNothing();
		}

		while (!objA.isZero())
		{
			while (number(objA).remainder(2).result().isZero())
			{
				objA = number(objA).divide(2).result();
				objNMod8 = number(objN).remainder(8).result();

				if (objNMod8.equal(3) || objNMod8.equal(5))
				{
					intResult = -intResult;
				}
				else
				{
					doNothing();
				}
			}

			objT = objA;
			objA = objN;
			objN = objT;

			if (number(objA).remainder(4).result().equal(3) && number(objN).remainder(4).result().equal(3))
			{
				intResult = -intResult;
			}
			else
			{
				doNothing();
			}

			objA = number(objA).remainder(objN).result();
		}

		return objN.equal(1) ? intResult : 0;
	};

	// this value becomes its least common multiple with the operand, non-negative
	this.lcm = function(varOperand_a, fnAfter_a)
	{
		var objValue = requireReal('lcm');
		var objOther = number(varOperand_a);
		var objA = number(fresh().valueLoad(valueCopy(objValue))).abs();
		var objG = null;
		var objResult = null;

		objG = number(objA).gcd(objOther);

		if (objG.isZero())
		{
			objResult = number(0);
		}
		else
		{
			objResult = number(objA).divide(objG).multiply(number(objOther).abs()).result();
		}

		m_objValue = valueFrom(objResult);
		afterImmediate('lcm', fnAfter_a);

		return m_objThis;
	};

	this.lessThan = function(varOperand_a)
	{
		return m_objThis.compare(varOperand_a) < 0;
	};

	// this value becomes floor(log_base(this)), the largest e with base^e <= this; this must be positive
	this.log = function(varBase_a, fnAfter_a)
	{
		var objValue = requireReal('log');
		var objBase = number(varBase_a);
		var objN = fresh().valueLoad(valueCopy(objValue));
		var objPower = number(objBase);
		var intE = 0;

		if (objBase.compare(2) < 0 || objN.sign() <= 0)
		{
			throw new Error('JNumber: log needs a base of at least 2 and a positive value');
		}

		while (objPower.compare(objN) <= 0)
		{
			objPower = number(objPower).multiply(objBase).result();
			intE = intE + 1;
		}

		m_objValue = valueFrom(intE);
		afterImmediate('log', fnAfter_a);

		return m_objThis;
	};

	// switches the extensions on or off for this instance: { divideByZero, infinitesimal, negativePrimes }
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
						throw new Error('JNumber: ' + strKey + ' must be carry, stop or abort');
					}
				}
				else if (!m_objMode.hasOwnProperty(strKey) || typeof objMode_a[strKey] !== 'boolean')
				{
					throw new Error('JNumber: unknown mode ' + strKey);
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

		return m_objThis;
	};

	// the extensions and policies as they stand: { divideByZero, infinitesimal, negativePrimes, onPoison, onGhost }
	this.modes = function()
	{
		return { divideByZero: m_objMode.divideByZero, infinitesimal: m_objMode.infinitesimal, negativePrimes: m_objMode.negativePrimes, onPoison: m_objMode.onPoison, onGhost: m_objMode.onGhost };
	};

	// this value becomes its inverse modulo m (0 < result < m), done at once; throws when there is none
	this.modInverse = function(varModulus_a, fnAfter_a)
	{
		var objValue = requireReal('modInverse');
		var objM = number(varModulus_a);
		var objA = number(fresh().valueLoad(valueCopy(objValue))).remainder(objM).result();
		var objOldR = null;
		var objR = null;
		var objOldS = number(1);
		var objS = number(0);
		var objQ = null;
		var objT = null;

		if (objM.compare(2) < 0)
		{
			throw new Error('JNumber: modInverse needs a modulus of at least 2');
		}

		if (objA.sign() < 0)
		{
			objA = number(objA).add(objM).result();
		}
		else
		{
			doNothing();
		}

		objOldR = number(objA);
		objR = number(objM);

		while (!objR.isZero())
		{
			objQ = number(objOldR).divide(objR).result();
			objT = number(objOldR).subtract(number(objQ).multiply(objR)).result();
			objOldR = objR;
			objR = objT;
			objT = number(objOldS).subtract(number(objQ).multiply(objS)).result();
			objOldS = objS;
			objS = objT;
		}

		if (!objOldR.equal(1))
		{
			throw new Error('JNumber: no inverse, the value and the modulus share a factor');
		}

		objOldS = number(objOldS).remainder(objM).result();

		if (objOldS.sign() < 0)
		{
			objOldS = number(objOldS).add(objM).result();
		}
		else
		{
			doNothing();
		}

		m_objValue = valueFrom(objOldS);
		afterImmediate('modInverse', fnAfter_a);

		return m_objThis;
	};

	// this ^ exponent mod modulus, done at once (not planned): exponent >= 0, modulus > 0 and not a multiple of 3
	this.modPow = function(varExponent_a, varModulus_a, fnAfter_a)
	{
		var objValue = requireReal('modPow');
		var objExponent = valueFrom(varExponent_a);
		var objModulus = valueFrom(varModulus_a);

		if (objExponent.strState !== 'real' || objModulus.strState !== 'real' || objExponent.intOffset !== 0 || objModulus.intOffset !== 0)
		{
			throw new Error('JNumber: modPow needs real exact operands');
		}

		m_objValue = valueNew(modPowBlock(objValue.objBlock, objExponent.objBlock, objModulus.objBlock));
		afterImmediate('modPow', fnAfter_a);

		return m_objThis;
	};

	this.multiply = function(varOperand_a, fnAfter_a)
	{
		queue('multiply', varOperand_a, fnAfter_a);

		return m_objThis;
	};

	// the additive inverse, done at once
	this.negate = function(fnAfter_a)
	{
		var objValue = requireReal('negate');

		m_objValue = valueNew(blockNegate(objValue.objBlock));
		afterImmediate('negate', fnAfter_a);

		return m_objThis;
	};

	// the nth prime: n > 0 counts P from 2, n < 0 counts negP outward from -2 (negativePrimes on); within the sieve
	this.nthPrime = function(intN_a, fnAfter_a)
	{
		var arrSieve = primeSieve();
		var intCount = 0;
		var intI = 0;
		var intFound = 0;

		if (intN_a === 0 || intN_a % 1 !== 0)
		{
			throw new Error('JNumber: nthPrime needs a non-zero integer');
		}

		if (intN_a < 0 && !m_objMode.negativePrimes)
		{
			throw new Error('JNumber: nthPrime of negP needs negativePrimes on');
		}

		for (intI = 2; intI <= g_intJNumberSieveLimit && intFound === 0; intI = intI + 1)
		{
			if (arrSieve[intI] === 1)
			{
				intCount = intCount + 1;

				if (intCount === Math.abs(intN_a))
				{
					intFound = intI;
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

		if (intFound === 0)
		{
			throw new Error('JNumber: nthPrime beyond the sieve');
		}

		m_objValue = valueNew(blockFromNumber((intN_a < 0) ? -intFound : intFound));
		m_objPlan = null;

		afterImmediate('nthPrime', fnAfter_a);

		return m_objThis;
	};

	this.nudgeBack = function()
	{
		literalForce();

		requireInfinitesimal('nudgeBack');

		if (blockIsZero(m_objValue.objNudges))
		{
			throw new Error('JNumber: nudgeBack with no nudges');
		}

		m_objValue.objNudges = blockAdd(m_objValue.objNudges, blockFromNumber(1), -1);

		return m_objThis;
	};

	this.nudgeNegative = function()
	{
		literalForce();

		requireInfinitesimal('nudgeNegative');

		if (m_objValue.intOffset === 0)
		{
			m_objValue.intOffset = -1;
			m_objValue.intElevation = 1;
		}
		else
		{
			m_objValue.objNudges = blockAdd(m_objValue.objNudges, blockFromNumber(1), 1);
		}

		return m_objThis;
	};

	this.nudgePositive = function()
	{
		literalForce();

		requireInfinitesimal('nudgePositive');

		if (m_objValue.intOffset === 0)
		{
			m_objValue.intOffset = 1;
			m_objValue.intElevation = 1;
		}
		else
		{
			m_objValue.objNudges = blockAdd(m_objValue.objNudges, blockFromNumber(1), 1);
		}

		return m_objThis;
	};

	this.plan = function()
	{
		return planSteps(-1);
	};

	// the pending plan's root node, or null. For JNumber's own use.
	this.planNode = function()
	{
		return m_objPlan;
	};

	// this value becomes this^n for a whole n >= 0, by squaring, done at once
	this.pow = function(intN_a, fnAfter_a)
	{
		var objValue = requireReal('pow');
		var objBase = number(fresh().valueLoad(valueCopy(objValue)));
		var objResult = number(1);
		var intN = intN_a;

		if (intN_a % 1 !== 0 || intN_a < 0)
		{
			throw new Error('JNumber: pow needs a whole n of at least 0');
		}

		while (intN > 0)
		{
			if (intN % 2 === 1)
			{
				objResult = number(objResult).multiply(objBase).result();
			}
			else
			{
				doNothing();
			}

			intN = Math.floor(intN / 2);

			if (intN > 0)
			{
				objBase = number(objBase).multiply(objBase).result();
			}
			else
			{
				doNothing();
			}
		}

		m_objValue = valueFrom(objResult);
		afterImmediate('pow', fnAfter_a);

		return m_objThis;
	};

	// the ordinal of the value in its prime set: pi(x) on P, pi-(x) on negP (count of primes up to |x|); within the sieve
	this.primeIndex = function()
	{
		var objValue = requireReal('primeIndex');
		var arrSieve = primeSieve();
		var intN = 0;
		var intCount = 0;
		var intI = 0;

		if (!fitsNumber(objValue.objBlock) || Math.abs(blockToNumber(objValue.objBlock)) > g_intJNumberSieveLimit)
		{
			throw new Error('JNumber: primeIndex beyond the sieve');
		}

		intN = blockToNumber(objValue.objBlock);

		if (intN < 0 && !m_objMode.negativePrimes)
		{
			throw new Error('JNumber: primeIndex of a negative needs negativePrimes on');
		}

		for (intI = 2; intI <= Math.abs(intN); intI = intI + 1)
		{
			intCount = intCount + arrSieve[intI];
		}

		return intCount;
	};

	// 'P', 'negP' or 'none'
	this.primeSet = function()
	{
		var objValue = requireReal('primeSet');
		var strResult = 'none';

		if (m_objThis.isPrime())
		{
			strResult = (blockSign(objValue.objBlock) > 0) ? 'P' : 'negP';
		}
		else
		{
			doNothing();
		}

		return strResult;
	};

	// this value becomes the product of the primes up to it (the primorial), done at once, within the sieve
	this.primorial = function(fnAfter_a)
	{
		var objValue = requireReal('primorial');
		var objN = fresh().valueLoad(valueCopy(objValue));
		var objResult = number(1);
		var intI = 0;
		var intLimit = 0;

		if (objN.compare(g_intJNumberSieveLimit) > 0)
		{
			throw new Error('JNumber: primorial beyond the sieve limit');
		}

		intLimit = objN.toNumber();

		for (intI = 2; intI <= intLimit; intI = intI + 1)
		{
			if (number(intI).isPrime())
			{
				objResult = number(objResult).multiply(intI).result();
			}
			else
			{
				doNothing();
			}
		}

		m_objValue = valueFrom(objResult);
		afterImmediate('primorial', fnAfter_a);

		return m_objThis;
	};

	// the proof of the plan (or of the value) as a control vector: rows of [operation, mode, operand, comment] that a
	// JControl runs - claim for each literal, an axiom operation per step (which halts the machine at the first need
	// that is not discharged), grant for each assumption the reader is asked to accept, store/load to carry each
	// step's guarantees in memory. Run it with new JControl().verify(rows); read it with proofText(rows).
	this.proof = function()
	{
		literalForce();

		return proofWrite((m_objPlan !== null) ? m_objPlan : { strOp: 'value', objValue: m_objValue }, m_objThis.modes());
	};

	this.radix = function(intRadix_a)
	{
		if (intRadix_a % 1 !== 0 || intRadix_a < 2)
		{
			throw new Error('JNumber: radix must be an integer of 2 or more');
		}

		m_intRadix = intRadix_a;

		return m_objThis;
	};

	// the remainder of a truncated division: it has the sign of the dividend
	this.remainder = function(varOperand_a, fnAfter_a)
	{
		queue('remainder', varOperand_a, fnAfter_a);

		return m_objThis;
	};

	// runs the plan; the value becomes the result. With no form, returns the instance (the raw value);
	// with a form from g_objJNumberForm, returns that view of it.
	/** @param {number=} intForm_a */
	this.result = function(intForm_a)
	{
		var varResult = m_objThis;
		var objValue = null;
		var objState = null;
		var objError = null;

		if (m_objPlan !== null)
		{
			objState = { intStep: 0, blnStopped: false, objStoppedAt: null };
			m_objValue = evaluate(m_objPlan, objState, []);
			m_objPlan = null;
			m_objStoppedAt = objState.objStoppedAt;

			if (m_objStoppedAt !== null && m_objStoppedAt.strPolicy === 'abort')
			{
				objError = new Error('JNumber: aborted on ' + m_objStoppedAt.strMark + ' at step ' + m_objStoppedAt.intStep + ' (' + m_objStoppedAt.strOp + ')');
				objError.objJNumberAbort = m_objStoppedAt;
				throw objError;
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

		if (intForm_a === undefined || intForm_a === g_objJNumberForm.raw)
		{
			doNothing();
		}
		else if (intForm_a === g_objJNumberForm.decimal)
		{
			varResult = valueToString(m_objValue);
		}
		else if (intForm_a === g_objJNumberForm.standard)
		{
			varResult = (m_objValue.strState === 'real') ? blockToStandard(m_objValue.objBlock) + tierToString(m_objValue) : valueToString(m_objValue);
		}
		else if (intForm_a === g_objJNumberForm.trits)
		{
			varResult = (m_objValue.strState === 'real') ? blockToTrits(m_objValue.objBlock) + tierToString(m_objValue) : valueToString(m_objValue);
		}
		else if (intForm_a === g_objJNumberForm.number)
		{
			varResult = m_objThis.toNumber();
		}
		else if (intForm_a === g_objJNumberForm.bytes)
		{
			objValue = requireReal('bytes');
			varResult = new Uint8Array(objValue.objBlock.arrData.subarray(0, bytesFor(objValue.objBlock.intTrits)));
		}
		else
		{
			throw new Error('JNumber: unknown form ' + intForm_a);
		}

		return varResult;
	};

	// this value becomes floor of its nth root for a whole n >= 1 (odd n allows a negative), by bisection
	this.root = function(intN_a, fnAfter_a)
	{
		var objValue = requireReal('root');
		var objN = fresh().valueLoad(valueCopy(objValue));
		var blnNegative = objN.sign() < 0;
		var objAbs = number(objN).abs();
		var objLow = number(0);
		var objHigh = number(1);
		var objMid = null;

		if (intN_a % 1 !== 0 || intN_a < 1)
		{
			throw new Error('JNumber: root needs a whole n of at least 1');
		}

		if (blnNegative && intN_a % 2 === 0)
		{
			throw new Error('JNumber: an even root of a negative');
		}

		while (number(objHigh).pow(intN_a).compare(objAbs) <= 0)
		{
			objHigh = number(objHigh).multiply(2).result();
		}

		// low^n <= |x| < high^n throughout
		while (number(objHigh).subtract(objLow).result().compare(1) > 0)
		{
			objMid = number(objLow).add(objHigh).divide(2).result();

			if (number(objMid).pow(intN_a).compare(objAbs) <= 0)
			{
				objLow = objMid;
			}
			else
			{
				objHigh = objMid;
			}
		}

		if (blnNegative)
		{
			// floor for a negative: -(ceil of the root of |x|)
			objLow = number(objLow).pow(intN_a).equal(objAbs) ? number(objLow).negate() : number(objLow).add(1).result().negate();
		}
		else
		{
			doNothing();
		}

		m_objValue = valueFrom(objLow);
		afterImmediate('root', fnAfter_a);

		return m_objThis;
	};

	// times 3^k (k > 0) or divided by 3^k toward zero (k < 0): the trits shifted, done at once
	this.shiftTrits = function(intCount_a, fnAfter_a)
	{
		var objValue = requireReal('shiftTrits');
		var objBlock = objValue.objBlock;
		var objPower = blockFromNumber(1);
		var intI = 0;

		if (intCount_a % 1 !== 0)
		{
			throw new Error('JNumber: shiftTrits needs an integer');
		}

		for (intI = 0; intI < Math.abs(intCount_a); intI = intI + 1)
		{
			objPower = blockScale(objPower, 3, 0);
		}

		if (intCount_a > 0)
		{
			objBlock = blockMultiply(objBlock, objPower);
		}
		else if (intCount_a < 0)
		{
			objBlock = blockDivide(objBlock, objPower).objQuotient;
		}
		else
		{
			doNothing();
		}

		m_objValue = valueNew(objBlock);

		afterImmediate('shiftTrits', fnAfter_a);

		return m_objThis;
	};

	// -1, 0 or 1
	this.sign = function()
	{
		return blockSign(requireReal('sign').objBlock);
	};

	// the integer square root (floor), done at once by Newton's method from above; negative throws
	this.sqrt = function(fnAfter_a)
	{
		var objValue = requireReal('sqrt');
		var objN = objValue.objBlock;
		var objX = null;
		var objY = null;
		var objTwo = blockFromNumber(2);
		var strStart = '1';
		var intI = 0;
		var blnDone = false;

		if (blockSign(objN) < 0)
		{
			throw new Error('JNumber: sqrt of a negative');
		}

		if (blockIsZero(objN))
		{
			m_objValue = valueNew(blockNew(0));
		}
		else
		{
			// 10^k with k just above half the decimal length is at or above the root
			for (intI = 0; intI < Math.ceil(objN.intTrits * 0.2386) + 1; intI = intI + 1)
			{
				strStart = strStart + '0';
			}

			objX = blockFromString(strStart);

			while (!blnDone)
			{
				objY = blockDivide(blockAdd(objX, blockDivide(objN, objX).objQuotient, 1), objTwo).objQuotient;

				if (blockCompare(objY, objX) < 0)
				{
					objX = objY;
				}
				else
				{
					blnDone = true;
				}
			}

			m_objValue = valueNew(objX);
		}

		afterImmediate('sqrt', fnAfter_a);

		return m_objThis;
	};

	// the base alone: the infinitesimal tier is dropped
	this.standardPart = function()
	{
		literalForce();

		requireInfinitesimal('standardPart');
		m_objValue.intOffset = 0;
		m_objValue.intElevation = 0;
		m_objValue.objNudges = blockNew(0);

		return m_objThis;
	};

	// where the last result() stopped or aborted on a poison or ghost under the mode's policy, or null:
	// { strOp, intStep, arrPath, strMark, strPolicy }
	this.stoppedAt = function()
	{
		return m_objStoppedAt;
	};

	this.subtract = function(varOperand_a, fnAfter_a)
	{
		queue('subtract', varOperand_a, fnAfter_a);

		return m_objThis;
	};

	// the value as a JS number; fails rather than round
	this.toNumber = function()
	{
		var objValue = requireReal('toNumber');

		if (!fitsNumber(objValue.objBlock))
		{
			throw new Error('JNumber: value does not fit a JS number exactly; use toString()');
		}

		return blockToNumber(objValue.objBlock);
	};

	this.toString = function()
	{
		literalForce();

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: toString needs an evaluated value; call result() first');
		}

		return valueToString(m_objValue);
	};

	// trit by trit minimum: the ternary AND, done at once
	this.tritAnd = function(varOperand_a, fnAfter_a)
	{
		var objValue = requireReal('tritAnd');
		var objOther = valueFrom(varOperand_a);

		m_objValue = valueNew(blockTritwise(objValue.objBlock, objOther.objBlock, function(intA_a, intB_a)
		{
			return Math.min(intA_a, intB_a);
		}));

		afterImmediate('tritAnd', fnAfter_a);

		return m_objThis;
	};

	// how many nonzero trits this value has
	this.tritCount = function()
	{
		var strTrits = blockToTrits(requireReal('tritCount').objBlock);
		var intResult = 0;
		var intI = 0;

		for (intI = 0; intI < strTrits.length; intI = intI + 1)
		{
			if (strTrits.charAt(intI) !== '0')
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

	// how many trits this value takes (0 takes none)
	this.tritLength = function()
	{
		return requireReal('tritLength').objBlock.intTrits;
	};

	// trit by trit negation: the ternary NOT, which is also the negative of the number
	this.tritNot = function(fnAfter_a)
	{
		return m_objThis.negate(fnAfter_a);
	};

	// trit by trit maximum: the ternary OR, done at once
	this.tritOr = function(varOperand_a, fnAfter_a)
	{
		var objValue = requireReal('tritOr');
		var objOther = valueFrom(varOperand_a);

		m_objValue = valueNew(blockTritwise(objValue.objBlock, objOther.objBlock, function(intA_a, intB_a)
		{
			return Math.max(intA_a, intB_a);
		}));

		afterImmediate('tritOr', fnAfter_a);

		return m_objThis;
	};

	// the sum of this value's trits (+1, 0, -1 each): the balanced-ternary weight, as a number
	this.tritSum = function()
	{
		var strTrits = blockToTrits(requireReal('tritSum').objBlock);
		var intResult = 0;
		var intI = 0;

		for (intI = 0; intI < strTrits.length; intI = intI + 1)
		{
			intResult = intResult + ((strTrits.charAt(intI) === '+') ? 1 : ((strTrits.charAt(intI) === '-') ? -1 : 0));
		}

		return intResult;
	};

	// trit by trit sum without carry (balanced, mod 3): the ternary XOR, done at once
	this.tritXor = function(varOperand_a, fnAfter_a)
	{
		var objValue = requireReal('tritXor');
		var objOther = valueFrom(varOperand_a);

		m_objValue = valueNew(blockTritwise(objValue.objBlock, objOther.objBlock, function(intA_a, intB_a)
		{
			var intSum = intA_a + intB_a;

			return (intSum > 1) ? intSum - 3 : ((intSum < -1) ? intSum + 3 : intSum);
		}));

		afterImmediate('tritXor', fnAfter_a);

		return m_objThis;
	};

	// marks the value: a division by it, were it zero, gives the ghost
	this.upTack = function()
	{
		literalForce();

		if (m_objPlan !== null)
		{
			throw new Error('JNumber: upTack needs an evaluated value; call result() first');
		}

		if (m_objValue.strState !== 'real')
		{
			throw new Error('JNumber: cannot mark an undefined value');
		}

		m_objValue.blnGhost = true;

		return m_objThis;
	};

	this.value = function(varOperand_a)
	{
		if (typeof varOperand_a === 'string' && isDecimalText(varOperand_a))
		{
			// a decimal literal is a step of the plan: sized from its length, parsed only when result() runs
			m_objValue = valueNew(blockNew(0));
			m_objPlan = { strOp: 'literal', strText: varOperand_a, fnAfter: null };
			m_objStoppedAt = null;
		}
		else
		{
			m_objValue = valueFrom(varOperand_a);
			m_objPlan = null;
			m_objStoppedAt = (varOperand_a instanceof JNumber) ? varOperand_a.stoppedAt() : null;
		}

		return m_objThis;
	};

	// takes a value record as this value, without copying it. For JNumber's own use.
	this.valueLoad = function(objValue_a)
	{
		m_objValue = objValue_a;
		m_objPlan = null;

		return m_objThis;
	};

	// the value record. For JNumber's own use.
	this.valueObject = function()
	{
		literalForce();

		return m_objValue;
	};

	// runs this number's proof program on the machine it was made with: { blnVerified, intEntry, strReason }
	this.verify = function()
	{
		if (m_objMachine === null)
		{
			throw new Error('JNumber: verify needs a machine; give one to the constructor or the factory');
		}

		return m_objMachine.verify(m_objThis.proof());
	};

	buildTables();
	m_objValue = valueNew(blockNew(0));

	if (typeof varValue_a === 'number' || typeof varValue_a === 'string' || varValue_a instanceof Uint8Array || varValue_a instanceof JNumber)
	{
		m_varInitial = varValue_a;
		m_objMachine = (objMachine_a === undefined || objMachine_a === null) ? null : objMachine_a;
	}
	else if (varValue_a !== undefined && varValue_a !== null)
	{
		m_objMachine = varValue_a;
	}
	else
	{
		m_objMachine = (objMachine_a === undefined || objMachine_a === null) ? null : objMachine_a;
	}

	if (m_varInitial !== undefined)
	{
		m_objThis.value(m_varInitial);
	}
	else
	{
		doNothing();
	}
}
