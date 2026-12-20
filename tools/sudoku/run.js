// Runs the sudoku control vector from the command line: node tools/sudoku/run.js <grid81> [budget]
// Copyright Cyborg Unicorn Pty Ltd

// loads the library files as plain scripts into this process's global scope, as a browser would (the libraries
// have no module plumbing); the folder is the repository root
function loadLibrary(arrFiles_a)
{
	var objFs = require('fs');
	var objPath = require('path');
	var objVm = require('vm');
	var strDir = objPath.join(__dirname, '..', '..');
	var intI = 0;

	for (intI = 0; intI < arrFiles_a.length; intI = intI + 1)
	{
		objVm.runInThisContext(objFs.readFileSync(objPath.join(strDir, arrFiles_a[intI]), 'utf8'), { filename: arrFiles_a[intI] });
	}
}

// the command line: the grid string, then an optional step budget
function run()
{
	var objResult = sudokuSolve(sudokuFromString(process.argv[2]), (process.argv.length > 3) ? parseInt(process.argv[3], 10) : 20000000, new JControl());

	console.log(sudokuToString(objResult.arrGrid) + (objResult.blnSolved ? 'solved' : 'not solved: ' + objResult.strState) + ' in ' + objResult.intSteps + ' steps');
}

loadLibrary(['jnumber.js', 'jmatrix.js', 'jcontrol.js', 'tools/sudoku/sudoku.js']);
run();
