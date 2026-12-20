// jtreetest: checks the tree matrix (a JMatrix with pointers('tree')), the data tree for probability analysis. node tools/jnumbertest/jtreetest.js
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

function shuffle(arrValues_a)
{
	var arrResult = arrValues_a.slice();
	var intI = 0;
	var intJ = 0;
	var varSwap = null;

	for (intI = arrResult.length - 1; intI > 0; intI = intI - 1)
	{
		intJ = Math.floor(Math.random() * (intI + 1));
		varSwap = arrResult[intI];
		arrResult[intI] = arrResult[intJ];
		arrResult[intJ] = varSwap;
	}

	return arrResult;
}

// a tree matrix with the values (each a value or a tuple) added in order; the machine optional
function tree(arrValues_a, objMachine_a)
{
	var objResult = new JMatrix(objMachine_a).pointers('tree');
	var intI = 0;

	if (arrValues_a !== undefined)
	{
		for (intI = 0; intI < arrValues_a.length; intI = intI + 1)
		{
			objResult.add(arrValues_a[intI]);
		}
	}

	return objResult;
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
	var arrRows = null;
	var objTree = null;
	var objContext = null;
	var objResult = null;
	var arrSequence = [1, 2, 3, 1, 2, 3, 1, 2, 4, 1, 2, 3];
	var arrBase = [5, 17, 3, 9, 21, 14, 30, 2, 25, 11, 19];
	var strWalk = '';
	var blnSame = true;
	var intI = 0;

	// placement and counts
	objTree = tree([10, 30, 12, 28, 12, 30, 30]);
	check('walk is sorted with counts', objTree.toString(), '10:1 12:2 28:1 30:3');
	check('count, nodes, depth', objTree.total().toString() + ' ' + objTree.nodes() + ' ' + objTree.depth(), '7 4 4');
	check('nearer neighbour takes the node: 12 under 10, 28 under 30', objTree.parents().toString(), '[["10","10"],["12","10"],["28","30"],["30","12"]]');
	check('equidistant goes to the left node right branch', tree([10, 30, 20]).parents().toString(), '[["10","10"],["20","10"],["30","20"]]');
	check('a displaced branch moves under the new node', tree([10, 30, 11]).parents().toString(), '[["10","10"],["11","10"],["30","11"]]');
	check('the first value is the root', tree([30, 10]).parents().toString(), '[["10","30"],["30","30"]]');
	check('a value that is not a number throws', threw(function() { tree(['bone']); }), 'true');
	check('an empty tuple throws', threw(function() { tree([[]]); }), 'true');

	// what depends on arrival order and what does not
	strWalk = tree(arrBase).toString();

	for (intI = 0; intI < 50 && blnSame; intI = intI + 1)
	{
		blnSame = tree(shuffle(arrBase)).toString() === strWalk;
	}

	check('the walk, and so every read, is the same in any arrival order', String(blnSame), 'true');
	blnSame = true;

	for (intI = 0; intI < 50 && blnSame; intI = intI + 1)
	{
		blnSame = tree(shuffle(arrBase)).read('dendrogram', null).toString() === tree(arrBase).read('dendrogram', null).toString();
	}

	check('the dendrogram is the same in any arrival order', String(blnSame), 'true');

	// reads
	objTree = tree([10, 30, 12, 28, 12, 30, 30]);
	check('gaps', objTree.read('gaps', null).toString(), '["2","16","2"]');
	check('level 1 cuts the largest gap', objTree.read('level', { n: 1 }).toString(), '[["10","12","3"],["28","30","4"]]');
	check('level beyond the data is every value alone', objTree.read('level', { n: 9 }).toString(), '[["10","10","1"],["12","12","2"],["28","28","1"],["30","30","3"]]');
	check('level 0 is everything', objTree.read('level', { n: 0 }).toString(), '[["10","30","7"]]');
	check('equal gaps cut leftmost first', tree([0, 10, 20, 30]).read('level', { n: 1 }).toString(), '[["0","0","1"],["10","30","3"]]');
	check('dendrogram merges smallest gaps first, leftmost on ties', objTree.read('dendrogram', null).toString(), '[["0","1","2","3"],["2","3","2","4"],["4","5","16","7"]]');
	check('density: value, count, twice the span', objTree.read('density', null).toString(), '[["10","1","4"],["12","2","18"],["28","1","18"],["30","3","4"]]');
	check('probability is an exact fraction, no marks', objTree.read('probability', { from: 12, to: 28 }).toString(), '["3","7","0","0"]');
	check('recency carries the last arrival', objTree.read('recency', null).toString(), '[["10","1","1"],["12","2","5"],["28","1","4"],["30","3","7"]]');
	check('walk read', objTree.read('walk', null).toString(), '[["10","1"],["12","2"],["28","1"],["30","3"]]');
	check('entropy in nats at 10^6', objTree.read('entropy', { scale: 1000000 }).toString(), '1277034');
	check('entropy of one value is zero', tree([5, 5, 5]).read('entropy', { scale: 1000 }).toString(), '0');
	check('entropy of two equal halves is ln 2', tree([1, 2]).read('entropy', { scale: '100000000000000000000' }).toString(), '69314718055994530942');
	check('bucket by tens, boundary to the left', tree([1, 5, 10, 11, 15, 20, 21, -3, -10, 0, 100]).read('bucket', { width: 10 }).toString(), '[["-20","-10","1"],["-10","0","2"],["0","10","3"],["10","20","3"],["20","30","1"],["90","100","1"]]');
	check('bucket by hundreds', tree([1, 5, 10, 11, 15, 20, 21, -3, -10, 0, 100]).read('bucket', { width: 100 }).toString(), '[["-100","0","3"],["0","100","8"]]');
	check('read callback replaces', objTree.read('gaps', null, function(objResult_a) { return objResult_a.calculate('sum', null, null).result(); }).toString(), '20');
	check('unknown read throws', threw(function() { objTree.read('shape', null); }), 'true');
	objTree.reads.spread = function(objParameters_a)
	{
		var arrWalk = objTree.inOrder();
		return arrWalk[arrWalk.length - 1].objValue.subtract(arrWalk[0].objValue).result();
	};
	check('a custom read', objTree.read('spread', null).toString(), '20');
	check('a read needs the tree constraint', threw(function() { new JMatrix([1, 2]).read('gaps', null); }), 'true');

	// the tree is a matrix: a row per node of [value, count, left, right], the pointers indexing rows
	check('the tree is a matrix of node rows', objTree.shape().join('x') + ' ' + objTree.toArray('decimal').join(' | '), '4x4 10,1,-1,2 | 30,3,3,-1 | 12,2,-1,1 | 28,1,-1,-1');
	check('a node row read as cells', objTree.cell([1, 0]).toString() + ' ' + objTree.cell([1, 1]).toString() + ' ' + objTree.cell([1, 2]).toString(), '30 3 3');
	check('the matrix calculations see the node rows', objTree.copy().walk('column', { column: 1 }).calculate('sum', null, null).result().toString(), '7');
	check('pointers() reads the constraint', objTree.pointers() + ' ' + new JMatrix([1]).pointers(), 'tree none');

	// contexts: tuples of (k context values, outcome)
	objContext = tree();

	for (intI = 2; intI < arrSequence.length; intI = intI + 1)
	{
		objContext.add([arrSequence[intI - 2], arrSequence[intI - 1], arrSequence[intI]]);
	}

	check('tuple total is the number of tuples', objContext.total().toString(), '10');
	objResult = objContext.read('next', { context: [1, 2] });
	check('next after a seen context', objResult.toString() + ' ' + objResult.intDepth, '[["3","3"],["4","1"]] 2');
	objResult = objContext.read('next', { context: [9, 2] });
	check('next backs off to the suffix, any oldest value', objResult.toString() + ' ' + objResult.intDepth, '[["3","3"],["4","1"]] 1');
	objResult = objContext.read('next', { context: [7, 7] });
	check('next backs off to every outcome', objResult.toString() + ' ' + objResult.intDepth, '[["1","3"],["2","3"],["3","3"],["4","1"]] 0');
	check('under a sequence', objContext.under([1, 2]).toString(), '3:3 4:1');
	check('under an unseen sequence is null', String(objContext.under([5])), 'null');

	// marks: poison and ghost keep their position and stay in the totals
	objTree = tree([10, '#', 20, '#', "#'", 10]);
	check('marks are counted beside the order', objTree.toString() + ' | ' + objTree.total() + ' ' + objTree.nodes(), "10:2 20:1 #:2 #':1 | 6 2");
	check('marks()', objTree.marks().objPoison.toString() + ' ' + objTree.marks().objGhost.toString(), '2 1');
	check('order reads see real values only', objTree.read('gaps', null).toString() + ' ' + objTree.read('level', { n: 1 }).toString() + ' ' + objTree.read('bucket', { width: 100 }).toString(), '["10"] [["10","10","2"],["20","20","1"]] [["0","100","3"]]');
	check('probability carries the unknown mass: lower 2/6, upper 5/6', objTree.read('probability', { from: 10, to: 10 }).toString(), '["2","6","2","1"]');
	check('entropy is over the known values', objTree.read('entropy', { scale: 1000000 }).toString(), tree([10, 20, 10]).read('entropy', { scale: 1000000 }).toString());
	check('entropy with nothing known throws', threw(function() { tree(['#']).read('entropy', { scale: 10 }); }), 'true');
	check('recency sees real values only', objTree.read('recency', null).toString(), '[["10","2","6"],["20","1","3"]]');
	check('the mark node is found', objTree.node(new JNumber('#')).objCount.toString(), '2');

	// the knucklebones capture: [caught, face, x, y], a face unread as #, a half-read throw as #'
	objTree = tree([[1, 1, 5, 5], [1, 2, 6, 5], [1, '#', 7, 8], [0, '#', 0, 0], [1, 1, 5, 6], [1, "#'", 9, 9], [1, 3, 2, 2]]);
	check('catch rate as bounds', objTree.read('probability', { from: 1, to: 1 }).toString(), '["6","7","0","0"]');
	objResult = objTree.read('next', { context: [1] });
	check('face given caught, unknowns among the outcomes', objResult.toString() + ' ' + objResult.intDepth, '[["1","2"],["2","1"],["3","1"],["#","1"],["#\'","1"]] 1');
	check('face 1 given caught: lower 2/6, upper 4/6', objTree.under([1]).read('probability', { from: 1, to: 1 }).toString(), '["2","6","1","1"]');
	check('a mark in the context: where the unread faces landed', objTree.read('next', { context: [1, '#'] }).toString() + ' ' + objTree.under([1, '#']).toString(), '[["7","1"]] 7:1');
	check('the ghost keeps its own position', objTree.under([1, "#'"]).toString(), '9:1');
	check('a mark in the context backs off like a value', String(objTree.read('next', { context: [5, '#'] }).intDepth), '1');
	check('entropy of the face given caught, over the known faces', objTree.under([1]).read('entropy', { scale: 1000000 }).toString(), tree([1, 1, 2, 3]).read('entropy', { scale: 1000000 }).toString());
	check('grid of the landings for face 1', objTree.under([1, 1]).read('grid', { widths: [5, 5] }).toString(), '[["0","0","1"],["0","5","1"]]');
	check('grid is left-loaded on both axes', tree([[5, 5], [5, 6], [6, 5], [10, 10]]).read('grid', { widths: [5, 5] }).toString(), '[["0","0","1"],["0","5","1"],["5","0","1"],["5","5","1"]]');
	check('grid at a coarser width', tree([[5, 5], [5, 6], [6, 5], [10, 10]]).read('grid', { widths: [10, 10] }).toString(), '[["0","0","4"]]');
	check('grid needs positive widths', threw(function() { tree([[1, 1]]).read('grid', { widths: [0, 1] }); }), 'true');

	// seeding: a prior as counts, then data outweighs it
	objTree = tree([1, 2, 3, 4]);
	check('a uniform seed of one each', objTree.read('probability', { from: 1, to: 1 }).toString(), '["1","4","0","0"]');

	for (intI = 0; intI < 96; intI = intI + 1)
	{
		objTree.add((intI % 5 === 0) ? 2 : 1);
	}

	check('after 96 observations the seed is outweighed', objTree.read('probability', { from: 1, to: 1 }).toString(), '["77","100","0","0"]');

	// proof(): a control vector the machine runs: the order of the in-order walk, each count, the total
	objTree = tree([10, 30, 12, 28, 12, '#', [5, 7], [5, 8]]);
	arrRows = objTree.proof();
	check('the tree proves node by node, the machine comparing neighbours and summing the counts', arrRows.length + ' ' + objMachine.verify(arrRows).blnVerified, '104 true');
	check('a bigger tree verifies', (function()
	{
		var objBig = tree();
		for (intI = 0; intI < 200; intI = intI + 1)
		{
			objBig.add((intI * 37) % 101);
		}
		return String(objMachine.verify(objBig.proof()).blnVerified);
	})(), 'true');
	check('ancestors', tree([10, 30, 12, 28]).ancestors(28).join(',') + ' | ' + tree([10, 30, 12, 28]).ancestors(10).join(',') + ' | ' + tree([10]).ancestors(99).join(','), '10,12,30 |  | ');
	check('a count edited in the program is caught at the total', (function()
	{
		var arrEdited = tree([1, 2]).proof();
		var intI = 0;
		for (intI = 0; intI < arrEdited.length; intI = intI + 1)
		{
			if (arrEdited[intI][0] === 'add')
			{
				arrEdited[intI][2] = 5;
			}
		}
		return objMachine.verify(arrEdited).strReason;
	})(), 'check failed: 8 is not zero');
	check('a tree with a machine verifies itself, and so do its cells', tree([10, 30, 12], objMachine).verify().blnVerified + ' ' + tree([10, 30, 12], objMachine).cell([1, 0]).verify().blnVerified, 'true true');
	check('the empty tree verifies', objMachine.verify(tree().proof()).blnVerified + ' ' + tree().proof().length, 'true 6');

	console.log('passed ' + g_intPassed + ', failed ' + g_intFailed);
}

loadLibrary(['jnumber.js', 'jmatrix.js', 'jcontrol.js']);
run();
