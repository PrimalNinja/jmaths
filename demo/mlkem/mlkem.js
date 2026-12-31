// JMaths ML-KEM demo: the ring arithmetic of ML-KEM (polynomials modulo x^256 + 1 and 3329, in vectors and
// matrices) done as integer multiplication. Every polynomial, vector and matrix is packed into one JNumber, so
// a matrix times a vector is one multiply and adding noise is one add: key generation, encryption and
// decryption are nine arithmetic operations. Packing and unpacking are reads and writes of trits and are
// counted separately. A schoolbook run alongside checks every coefficient. The page binds only to ge- classes.
// Copyright Cyborg Unicorn Pty Ltd

var g_objAPI = {
	element: function(strScope_a, strClass_a)
	{
		var objResult = (strClass_a === undefined) ? $(strScope_a) : $(strClass_a, strScope_a);

		return objResult;
	}
};

var g_strPageScope = '.ge-page';
var g_intQ = 3329;					// the modulus of ML-KEM
var g_intHalfQ = 1665;				// round(q / 2): a message bit is 0 or this
var g_intN = 256;					// coefficients per polynomial
var g_intW = 22;					// trits per slot: a 22-trit balanced slot holds +-1.57e10, above 4 x 256 x 3328^2
var g_intSlots = 511;				// slots per polynomial block: room for a product of degree 510
var g_arrPow3 = [];					// 3^0 .. 3^21
var g_arrLedger = [];				// one row per JNumber arithmetic operation of the last run
var g_objWork = null;				// the representation work of the last run: packs, slot reads, schoolbook multiply-adds

// the coefficients of a polynomial as 256 bits packed into text: 32 bytes, least significant bit first
function bitsOfText(strText_a)
{
	var arrBits = [];
	var intByte = 0;
	var intCode = 0;
	var intBit = 0;

	for (intByte = 0; intByte < 32; intByte = intByte + 1)
	{
		intCode = (intByte < strText_a.length) ? strText_a.charCodeAt(intByte) : 0;
		if (intCode > 255)
		{
			intCode = 63;		// '?': the message is 32 bytes, and a wider character does not fit one
		}
		for (intBit = 0; intBit < 8; intBit = intBit + 1)
		{
			arrBits.push((intCode >> intBit) & 1);
		}
	}

	return arrBits;
}

// the centred binomial distribution of ML-KEM: the sum of eta random bits less the sum of eta more
function cbd(intEta_a)
{
	var intResult = 0;
	var intI = 0;

	for (intI = 0; intI < intEta_a; intI = intI + 1)
	{
		intResult = intResult + randomBit() - randomBit();
	}

	return intResult;
}

function doNothingMlkem()
{
}

// draws a packed number one pixel per trit, 1024 a row: green +, red -, dark 0
function drawTrits(strClass_a, arrBytes_a, intTrits_a)
{
	var objCanvas = g_objAPI.element(g_strPageScope, strClass_a).get(0);
	var intWidth = 1024;
	var intHeight = Math.max(1, Math.ceil(intTrits_a / intWidth));
	var objContext = null;
	var objImage = null;
	var arrData = null;
	var intTrit = 0;
	var intValue = 0;
	var intOffset = 0;

	objCanvas.width = intWidth;
	objCanvas.height = intHeight;
	objContext = objCanvas.getContext('2d');
	objImage = objContext.createImageData(intWidth, intHeight);
	arrData = objImage.data;

	for (intTrit = 0; intTrit < intWidth * intHeight; intTrit = intTrit + 1)
	{
		intValue = (intTrit < intTrits_a) ? tritAt(arrBytes_a, intTrit) : 0;
		intOffset = intTrit * 4;
		if (intValue > 0)
		{
			arrData[intOffset] = 60;
			arrData[intOffset + 1] = 200;
			arrData[intOffset + 2] = 90;
		}
		else if (intValue < 0)
		{
			arrData[intOffset] = 220;
			arrData[intOffset + 1] = 70;
			arrData[intOffset + 2] = 50;
		}
		else
		{
			arrData[intOffset] = 14;
			arrData[intOffset + 1] = 22;
			arrData[intOffset + 2] = 18;
		}
		arrData[intOffset + 3] = 255;
	}

	objContext.putImageData(objImage, 0, 0);
}

// the strides of the packing for a parameter set: a slot is a coefficient, a block of 511 slots is a
// polynomial with room for its product, y strides across the vector, z across the rows of the matrix
function layout(intK_a)
{
	var intS = g_intW * g_intSlots;

	return {
		intK: intK_a,
		intEta1: (intK_a === 2) ? 3 : 2,
		intEta2: 2,
		intS: intS,							// trits per polynomial block (the y stride)
		intZ: intS * (2 * intK_a - 1)		// trits per matrix row (the z stride): room for every y product
	};
}

// one JNumber arithmetic operation of the run: evaluates a plan and records what it did
function ledger(strStage_a, strOperation_a, objPlan_a, intTritsA_a, intTritsB_a)
{
	var intStart = new Date().getTime();
	var objResult = objPlan_a.result();

	g_arrLedger.push({
		strStage: strStage_a,
		strOperation: strOperation_a,
		intTritsA: intTritsA_a,
		intTritsB: intTritsB_a,
		intTritsResult: objResult.tritLength(),
		intMs: new Date().getTime() - intStart
	});

	return objResult;
}

function modQ(intValue_a)
{
	return ((intValue_a % g_intQ) + g_intQ) % g_intQ;
}

// a JNumber from an array of balanced trits, least significant first, through the bytes form: 4 trits a
// byte, two bits a trit (0, + is 1, - is 2)
function numberFromTrits(arrTrits_a)
{
	var arrBytes = new Uint8Array(Math.max(1, Math.ceil(arrTrits_a.length / 4)));
	var intTrit = 0;
	var intCode = 0;

	for (intTrit = 0; intTrit < arrTrits_a.length; intTrit = intTrit + 1)
	{
		intCode = (arrTrits_a[intTrit] > 0) ? 1 : ((arrTrits_a[intTrit] < 0) ? 2 : 0);
		arrBytes[intTrit >> 2] = arrBytes[intTrit >> 2] | (intCode << ((intTrit & 3) * 2));
	}

	return new JNumber(arrBytes);
}

// packs polynomials into one JNumber. Each entry is { arrPoly, intY, intZ }: coefficient i of the polynomial
// goes to the slot at trit (intZ x Z stride) + (intY x S stride) + 22 i
function pack(objLayout_a, arrEntries_a)
{
	var intTrits = 0;
	var intBase = 0;
	var intEntry = 0;
	var intI = 0;
	var arrTrits = null;
	var objEntry = null;

	for (intEntry = 0; intEntry < arrEntries_a.length; intEntry = intEntry + 1)
	{
		objEntry = arrEntries_a[intEntry];
		intBase = objEntry.intZ * objLayout_a.intZ + objEntry.intY * objLayout_a.intS + g_intW * g_intN;
		intTrits = Math.max(intTrits, intBase);
	}
	arrTrits = new Int8Array(intTrits);

	for (intEntry = 0; intEntry < arrEntries_a.length; intEntry = intEntry + 1)
	{
		objEntry = arrEntries_a[intEntry];
		intBase = objEntry.intZ * objLayout_a.intZ + objEntry.intY * objLayout_a.intS;
		for (intI = 0; intI < g_intN; intI = intI + 1)
		{
			tritsWrite(arrTrits, intBase + g_intW * intI, objEntry.arrPoly[intI]);
		}
	}
	g_objWork.intPacks = g_objWork.intPacks + 1;
	g_objWork.intPackedCoefficients = g_objWork.intPackedCoefficients + arrEntries_a.length * g_intN;

	return numberFromTrits(arrTrits);
}

function Page_onReady()
{
	var intI = 0;
	var intPower = 1;

	for (intI = 0; intI < g_intW; intI = intI + 1)
	{
		g_arrPow3.push(intPower);
		intPower = intPower * 3;
	}

	g_objAPI.element(g_strPageScope, '.ge-run').on('click', Run_onClick);
}

// a + b modulo q, coefficient by coefficient
function polyAddRef(arrA_a, arrB_a)
{
	var arrResult = [];
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(modQ(arrA_a[intI] + arrB_a[intI]));
	}
	g_objWork.intSchoolbook = g_objWork.intSchoolbook + g_intN;

	return arrResult;
}

// a polynomial with coefficients from the centred binomial distribution
function polyCbd(intEta_a)
{
	var arrResult = [];
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(cbd(intEta_a));
	}

	return arrResult;
}

// the schoolbook product of two polynomials modulo x^256 + 1 and q, counting its multiply-adds
function polyMulRef(arrA_a, arrB_a)
{
	var arrAcc = [];
	var arrResult = [];
	var intI = 0;
	var intJ = 0;
	var intIndex = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrAcc.push(0);
	}
	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		for (intJ = 0; intJ < g_intN; intJ = intJ + 1)
		{
			intIndex = intI + intJ;
			if (intIndex < g_intN)
			{
				arrAcc[intIndex] = arrAcc[intIndex] + arrA_a[intI] * arrB_a[intJ];
			}
			else
			{
				arrAcc[intIndex - g_intN] = arrAcc[intIndex - g_intN] - arrA_a[intI] * arrB_a[intJ];
			}
		}
	}
	g_objWork.intSchoolbook = g_objWork.intSchoolbook + g_intN * g_intN;
	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(modQ(arrAcc[intI]));
	}

	return arrResult;
}

function polySame(arrA_a, arrB_a)
{
	var blnSame = true;
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		if (arrA_a[intI] !== arrB_a[intI])
		{
			blnSame = false;
		}
	}

	return blnSame;
}

// a - b modulo q, coefficient by coefficient
function polySubRef(arrA_a, arrB_a)
{
	var arrResult = [];
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(modQ(arrA_a[intI] - arrB_a[intI]));
	}
	g_objWork.intSchoolbook = g_objWork.intSchoolbook + g_intN;

	return arrResult;
}

// a polynomial with uniform coefficients in 0 .. q - 1
function polyUniform()
{
	var arrResult = [];
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(Math.floor(Math.random() * g_intQ));
	}

	return arrResult;
}

function randomBit()
{
	return (Math.random() < 0.5) ? 0 : 1;
}

// the ML-KEM public-key round trip in nine JNumber operations, checked against the schoolbook
function run(intK_a, strMessage_a, blnCorrupt_a)
{
	var objLayout = layout(intK_a);
	var intK = intK_a;
	var intI = 0;
	var intJ = 0;
	var arrA = [];			// k x k uniform polynomials
	var arrS = [];			// the secret vector
	var arrE = [];			// the key noise
	var arrT = [];			// the public vector t = A s + e
	var arrR = [];			// the encryption randomness
	var arrE1 = [];
	var arrE2 = null;
	var arrMsgBits = bitsOfText(strMessage_a);
	var arrMsgPoly = [];
	var arrU = [];			// ciphertext u = A^T r + e1
	var arrV = null;		// ciphertext v = t . r + e2 + msg x round(q / 2)
	var arrW = null;		// w = v - s . u
	var arrBitsOut = [];
	var arrEntries = [];
	var arrRef = null;
	var arrRow = null;
	var objPA = null;
	var objPS = null;
	var objPE = null;
	var objPAT = null;
	var objPR = null;
	var objPE1 = null;
	var objPT = null;
	var objPE2 = null;
	var objPM = null;
	var objPU = null;
	var objPV = null;
	var objProduct = null;
	var objT = null;
	var objU = null;
	var objV = null;
	var objW = null;
	var objBytes = null;
	var blnRefSame = true;
	var intWValue = 0;

	g_arrLedger = [];
	g_objWork = { intPacks: 0, intPackedCoefficients: 0, intSlotReads: 0, intSchoolbook: 0 };

	// key generation: A uniform, s and e from the binomial
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrRow = [];
		for (intJ = 0; intJ < intK; intJ = intJ + 1)
		{
			arrRow.push(polyUniform());
		}
		arrA.push(arrRow);
		arrS.push(polyCbd(objLayout.intEta1));
		arrE.push(polyCbd(objLayout.intEta1));
	}

	// t = A s + e: one multiply, one add. a_ij at (z = i, y = j); s_j at (y = k - 1 - j); so row i's dot
	// product lands in block (z = i, y = k - 1), where e_i is packed
	arrEntries = [];
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		for (intJ = 0; intJ < intK; intJ = intJ + 1)
		{
			arrEntries.push({ arrPoly: arrA[intI][intJ], intY: intJ, intZ: intI });
		}
	}
	objPA = pack(objLayout, arrEntries);
	arrEntries = [];
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrEntries.push({ arrPoly: arrS[intJ], intY: intK - 1 - intJ, intZ: 0 });
	}
	objPS = pack(objLayout, arrEntries);
	arrEntries = [];
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrEntries.push({ arrPoly: arrE[intI], intY: intK - 1, intZ: intI });
	}
	objPE = pack(objLayout, arrEntries);

	objProduct = ledger('key generation', 'multiply   A x s', new JNumber(objPA).multiply(objPS), objPA.tritLength(), objPS.tritLength());
	objT = ledger('key generation', 'add        + e', new JNumber(objProduct).add(objPE), objProduct.tritLength(), objPE.tritLength());

	objBytes = objT.result(g_objJNumberForm.bytes);
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrT.push(unpackPoly(objBytes, objLayout, intK - 1, intI));
	}
	drawTrits('.ge-canvas-a', objPA.result(g_objJNumberForm.bytes), objPA.tritLength());
	drawTrits('.ge-canvas-t', objBytes, objT.tritLength());

	// the schoolbook check of t
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrRef = arrE[intI];
		for (intJ = 0; intJ < intK; intJ = intJ + 1)
		{
			arrRef = polyAddRef(arrRef, polyMulRef(arrA[intI][intJ], arrS[intJ]));
		}
		blnRefSame = blnRefSame && polySame(arrRef, arrT[intI]);
	}

	// encryption: r from the binomial, e1 and e2 from the binomial, the message as 0 or round(q / 2)
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrR.push(polyCbd(objLayout.intEta1));
		arrE1.push(polyCbd(objLayout.intEta2));
	}
	arrE2 = polyCbd(objLayout.intEta2);
	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrMsgPoly.push(arrMsgBits[intI] * g_intHalfQ);
	}

	// u = A^T r + e1: one multiply, one add. Entry (z = i, y = j) holds a_ji
	arrEntries = [];
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		for (intJ = 0; intJ < intK; intJ = intJ + 1)
		{
			arrEntries.push({ arrPoly: arrA[intJ][intI], intY: intJ, intZ: intI });
		}
	}
	objPAT = pack(objLayout, arrEntries);
	arrEntries = [];
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrEntries.push({ arrPoly: arrR[intJ], intY: intK - 1 - intJ, intZ: 0 });
	}
	objPR = pack(objLayout, arrEntries);
	arrEntries = [];
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrEntries.push({ arrPoly: arrE1[intI], intY: intK - 1, intZ: intI });
	}
	objPE1 = pack(objLayout, arrEntries);

	objProduct = ledger('encryption', 'multiply   A^T x r', new JNumber(objPAT).multiply(objPR), objPAT.tritLength(), objPR.tritLength());
	objU = ledger('encryption', 'add        + e1', new JNumber(objProduct).add(objPE1), objProduct.tritLength(), objPE1.tritLength());

	objBytes = objU.result(g_objJNumberForm.bytes);
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrU.push(unpackPoly(objBytes, objLayout, intK - 1, intI));
	}

	// v = t . r + e2 + msg: one multiply, two adds. t_j at (y = j), r_j at (y = k - 1 - j); the dot product is block y = k - 1
	arrEntries = [];
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrEntries.push({ arrPoly: arrT[intJ], intY: intJ, intZ: 0 });
	}
	objPT = pack(objLayout, arrEntries);
	objPE2 = pack(objLayout, [{ arrPoly: arrE2, intY: intK - 1, intZ: 0 }]);
	objPM = pack(objLayout, [{ arrPoly: arrMsgPoly, intY: intK - 1, intZ: 0 }]);

	objProduct = ledger('encryption', 'multiply   t . r', new JNumber(objPT).multiply(objPR), objPT.tritLength(), objPR.tritLength());
	objProduct = ledger('encryption', 'add        + e2', new JNumber(objProduct).add(objPE2), objProduct.tritLength(), objPE2.tritLength());
	objV = ledger('encryption', 'add        + msg x 1665', new JNumber(objProduct).add(objPM), objProduct.tritLength(), objPM.tritLength());

	arrV = unpackPoly(objV.result(g_objJNumberForm.bytes), objLayout, intK - 1, 0);

	// the schoolbook check of u and v
	for (intI = 0; intI < intK; intI = intI + 1)
	{
		arrRef = arrE1[intI];
		for (intJ = 0; intJ < intK; intJ = intJ + 1)
		{
			arrRef = polyAddRef(arrRef, polyMulRef(arrA[intJ][intI], arrR[intJ]));
		}
		blnRefSame = blnRefSame && polySame(arrRef, arrU[intI]);
	}
	arrRef = polyAddRef(arrE2, arrMsgPoly);
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrRef = polyAddRef(arrRef, polyMulRef(arrT[intJ], arrR[intJ]));
	}
	blnRefSame = blnRefSame && polySame(arrRef, arrV);

	// the ciphertext travels: with the box ticked, every coefficient of v picks up noise on the way
	if (blnCorrupt_a)
	{
		for (intI = 0; intI < g_intN; intI = intI + 1)
		{
			arrV[intI] = modQ(arrV[intI] + Math.floor(Math.random() * 601) - 300);
		}
	}
	else
	{
		doNothingMlkem();
	}

	// decryption: w = v - s . u: one multiply, one subtract. u_j at (y = j) against s_j at (y = k - 1 - j); v packed at block y = k - 1
	arrEntries = [];
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrEntries.push({ arrPoly: arrU[intJ], intY: intJ, intZ: 0 });
	}
	objPU = pack(objLayout, arrEntries);
	objPV = pack(objLayout, [{ arrPoly: arrV, intY: intK - 1, intZ: 0 }]);

	objProduct = ledger('decryption', 'multiply   s . u', new JNumber(objPS).multiply(objPU), objPS.tritLength(), objPU.tritLength());
	objW = ledger('decryption', 'subtract   v - (s . u)', new JNumber(objPV).subtract(objProduct), objPV.tritLength(), objProduct.tritLength());

	arrW = unpackPoly(objW.result(g_objJNumberForm.bytes), objLayout, intK - 1, 0);

	// the schoolbook check of w
	arrRef = arrV;
	for (intJ = 0; intJ < intK; intJ = intJ + 1)
	{
		arrRef = polySubRef(arrRef, polyMulRef(arrS[intJ], arrU[intJ]));
	}
	blnRefSame = blnRefSame && polySame(arrRef, arrW);

	// a coefficient nearer q / 2 than 0 is a 1 bit
	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		intWValue = arrW[intI];
		arrBitsOut.push((intWValue > 832 && intWValue < 2497) ? 1 : 0);
	}

	return {
		intK: intK,
		objLayout: objLayout,
		arrMsgBits: arrMsgBits,
		arrBitsOut: arrBitsOut,
		strMessageOut: textOfBits(arrBitsOut),
		blnRefSame: blnRefSame,
		intTritsA: objPA.tritLength(),
		intTritsS: objPS.tritLength(),
		intTritsT: objT.tritLength()
	};
}

function Run_onClick(objThis_a, objElement_a, objEvent_a)
{
	var intK = parseInt(g_objAPI.element(g_strPageScope, '.ge-k').val(), 10);
	var strMessage = String(g_objAPI.element(g_strPageScope, '.ge-message').val());
	var blnCorrupt = g_objAPI.element(g_strPageScope, '.ge-corrupt').prop('checked');
	var intStart = new Date().getTime();
	var objResult = null;
	var intMs = 0;
	var blnMatch = false;
	var objStatus = g_objAPI.element(g_strPageScope, '.ge-status');

	objResult = run(intK, strMessage, blnCorrupt);
	intMs = new Date().getTime() - intStart;
	blnMatch = (objResult.strMessageOut === textOfBits(objResult.arrMsgBits));

	objStatus.removeClass('gs-status-good gs-status-bad');
	objStatus.addClass(blnMatch && objResult.blnRefSame ? 'gs-status-good' : 'gs-status-bad');
	objStatus.text((blnMatch ? 'The message came back. ' : 'The message did not come back. ') +
		(objResult.blnRefSame ? 'Every coefficient of t, u, v and w agrees with the schoolbook. ' : 'The schoolbook disagrees somewhere: that is a fault. ') +
		'Whole run ' + intMs + ' ms, of which the nine JNumber operations took ' + totalMs() + ' ms.');

	showRoundTrip(objResult, blnCorrupt);
	showLedger();
	showCounts(objResult);
	showLayout(objResult);
}

function showCounts(objResult_a)
{
	var intK = objResult_a.intK;
	var objTable = g_objAPI.element(g_strPageScope, '.ge-counts');

	objTable.empty();
	tableHead(objTable, ['work', 'JNumber route', 'schoolbook route']);
	tableRow(objTable, ['arithmetic operations (multiply, add, subtract)', '9', String(g_objWork.intSchoolbook) + ' coefficient multiply-adds and adds']);
	tableRow(objTable, ['polynomial products formed', '4 multiplies form ' + (2 * intK * intK + 2 * intK) + ' polynomial products', String(2 * intK * intK + 2 * intK) + ' products of 65,536 multiply-adds each']);
	tableRow(objTable, ['packs (integers written from coefficients)', String(g_objWork.intPacks) + ' packs, ' + String(g_objWork.intPackedCoefficients) + ' coefficients written', '-']);
	tableRow(objTable, ['slot reads (coefficients read back, folded and reduced)', String(g_objWork.intSlotReads) + ' slot reads', '-']);
	tableRow(objTable, ['largest integer', String(objResult_a.intTritsA) + ' trits (about ' + Math.round(objResult_a.intTritsA * 0.4771) + ' decimal digits)', 'coefficients below 3329']);
}

function showLayout(objResult_a)
{
	var objLayout = objResult_a.objLayout;
	var intK = objResult_a.intK;
	var strText = '';

	strText = strText + 'k = ' + intK + '    q = ' + g_intQ + '    eta1 = ' + objLayout.intEta1 + '    eta2 = ' + objLayout.intEta2 + '\n';
	strText = strText + 'slot      22 trits      one coefficient; a product sum of up to ' + intK + ' x 256 x 3328^2 fits\n';
	strText = strText + 'block    ' + objLayout.intS + ' trits      511 slots, one polynomial with room for its product (the y stride)\n';
	strText = strText + 'row      ' + objLayout.intZ + ' trits      ' + (2 * intK - 1) + ' blocks, one matrix row with room for every y product (the z stride)\n';
	strText = strText + 'A        ' + objResult_a.intTritsA + ' trits      k x k polynomials, a_ij at (z = i, y = j)\n';
	strText = strText + 's        ' + objResult_a.intTritsS + ' trits      k polynomials, s_j at (y = k - 1 - j)\n';
	strText = strText + 'A x s + e ' + objResult_a.intTritsT + ' trits      row i read from block (z = i, y = k - 1): 511 slots, folded to 256 as c[i] - c[i + 256]\n';
	g_objAPI.element(g_strPageScope, '.ge-layout').text(strText);
}

function showLedger()
{
	var objTable = g_objAPI.element(g_strPageScope, '.ge-ledger');
	var intI = 0;
	var objRow = null;

	objTable.empty();
	tableHead(objTable, ['#', 'stage', 'operation', 'trits in (a)', 'trits in (b)', 'trits out', 'ms']);
	for (intI = 0; intI < g_arrLedger.length; intI = intI + 1)
	{
		objRow = g_arrLedger[intI];
		tableRow(objTable, [String(intI + 1), objRow.strStage, objRow.strOperation, String(objRow.intTritsA), String(objRow.intTritsB), String(objRow.intTritsResult), String(objRow.intMs)]);
	}
	tableRow(objTable, ['', 'total', String(g_arrLedger.length) + ' operations', '', '', '', String(totalMs())], 'gs-cell-total');
}

function showRoundTrip(objResult_a, blnCorrupt_a)
{
	var objTable = g_objAPI.element(g_strPageScope, '.ge-roundtrip');
	var intDiffer = 0;
	var intI = 0;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		if (objResult_a.arrMsgBits[intI] !== objResult_a.arrBitsOut[intI])
		{
			intDiffer = intDiffer + 1;
		}
	}

	objTable.empty();
	tableHead(objTable, ['what', 'value']);
	tableRow(objTable, ['message in', textOfBits(objResult_a.arrMsgBits)]);
	tableRow(objTable, ['as 256 bits', objResult_a.arrMsgBits.join('')], 'gs-cell-mono');
	tableRow(objTable, ['ciphertext', blnCorrupt_a ? 'v carried noise of up to +-300 on every coefficient; decryption tolerates up to about q / 4 = 832 in total' : 'as encrypted']);
	tableRow(objTable, ['bits decrypted', objResult_a.arrBitsOut.join('')], 'gs-cell-mono');
	tableRow(objTable, ['message out', objResult_a.strMessageOut]);
	tableRow(objTable, ['bits that differ', String(intDiffer) + ' of 256']);
}

function tableHead(objTable_a, arrCells_a)
{
	var objRow = $('<tr>');
	var intI = 0;

	for (intI = 0; intI < arrCells_a.length; intI = intI + 1)
	{
		objRow.append($('<th>').text(arrCells_a[intI]));
	}
	objTable_a.append(objRow);
}

function tableRow(objTable_a, arrCells_a, strClass_a)
{
	var objRow = $('<tr>');
	var objCell = null;
	var intI = 0;

	for (intI = 0; intI < arrCells_a.length; intI = intI + 1)
	{
		objCell = $('<td>').text(arrCells_a[intI]);
		if (strClass_a !== undefined && intI > 0)
		{
			objCell.addClass(strClass_a);
		}
		else
		{
			doNothingMlkem();
		}
		objRow.append(objCell);
	}
	objTable_a.append(objRow);
}

// 256 bits back to text: 32 bytes, least significant bit first; a zero byte ends it, a control code shows as .
function textOfBits(arrBits_a)
{
	var strResult = '';
	var intByte = 0;
	var intBit = 0;
	var intCode = 0;
	var blnEnded = false;

	for (intByte = 0; intByte < 32; intByte = intByte + 1)
	{
		intCode = 0;
		for (intBit = 0; intBit < 8; intBit = intBit + 1)
		{
			intCode = intCode + (arrBits_a[intByte * 8 + intBit] << intBit);
		}
		if (intCode === 0)
		{
			blnEnded = true;
		}
		else if (!blnEnded)
		{
			strResult = strResult + ((intCode < 32 || intCode === 127) ? '.' : String.fromCharCode(intCode));
		}
		else
		{
			doNothingMlkem();
		}
	}

	return strResult;
}

function totalMs()
{
	var intTotal = 0;
	var intI = 0;

	for (intI = 0; intI < g_arrLedger.length; intI = intI + 1)
	{
		intTotal = intTotal + g_arrLedger[intI].intMs;
	}

	return intTotal;
}

// trit number intPosition_a of a bytes-form block, least significant first: 0, 1 or -1
function tritAt(arrBytes_a, intPosition_a)
{
	var intCode = 0;
	var intResult = 0;

	if ((intPosition_a >> 2) < arrBytes_a.length)
	{
		intCode = (arrBytes_a[intPosition_a >> 2] >> ((intPosition_a & 3) * 2)) & 3;
		intResult = (intCode === 1) ? 1 : ((intCode === 2) ? -1 : 0);
	}
	else
	{
		doNothingMlkem();
	}

	return intResult;
}

// writes a signed integer as balanced trits, least significant first, at an offset of a trit array
function tritsWrite(arrTrits_a, intOffset_a, intValue_a)
{
	var intValue = intValue_a;
	var intRemainder = 0;
	var intPosition = intOffset_a;

	while (intValue !== 0)
	{
		intRemainder = ((intValue % 3) + 3) % 3;
		if (intRemainder === 2)
		{
			arrTrits_a[intPosition] = -1;
			intValue = (intValue + 1) / 3;
		}
		else
		{
			arrTrits_a[intPosition] = intRemainder;
			intValue = (intValue - intRemainder) / 3;
		}
		intPosition = intPosition + 1;
	}
}

// reads one polynomial out of a packed product: 511 slots of block (y, z), folded modulo x^256 + 1 as
// c[i] - c[i + 256], then reduced modulo q
function unpackPoly(arrBytes_a, objLayout_a, intY_a, intZ_a)
{
	var intBase = intZ_a * objLayout_a.intZ + intY_a * objLayout_a.intS;
	var arrSlots = [];
	var arrResult = [];
	var intSlot = 0;
	var intTrit = 0;
	var intValue = 0;
	var intI = 0;

	for (intSlot = 0; intSlot < g_intSlots; intSlot = intSlot + 1)
	{
		intValue = 0;
		for (intTrit = 0; intTrit < g_intW; intTrit = intTrit + 1)
		{
			intValue = intValue + tritAt(arrBytes_a, intBase + intSlot * g_intW + intTrit) * g_arrPow3[intTrit];
		}
		arrSlots.push(intValue);
	}
	g_objWork.intSlotReads = g_objWork.intSlotReads + g_intSlots;

	for (intI = 0; intI < g_intN; intI = intI + 1)
	{
		arrResult.push(modQ(arrSlots[intI] - ((intI + g_intN < g_intSlots) ? arrSlots[intI + g_intN] : 0)));
	}

	return arrResult;
}

$(Page_onReady);
