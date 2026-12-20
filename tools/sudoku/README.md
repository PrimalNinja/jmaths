# sudoku

A sudoku solver written as a JControl control vector: a depth-first search with backtracking, run entirely by
the machine. It is the Turing-completeness demonstration for JControl - the grid lives in memory through
indirect addressing, every test is a gate-and-jumpTo branch (there is no compare-and-branch), the loops are
jumpTos, and the backtrack trail is stack 1.

## What it does

`sudokuProgram()` returns the control vector (with labels, which the machine's `assemble` resolves when it is given to `program`). Memory 0..80 is
the grid (0 = empty), 90..97 the search state. `sudokuSolve(arrGrid81, intBudget, objMachine)` loads a grid into the JControl given, runs it and
returns `{ arrGrid, strState, intSteps, blnSolved }`. Memory 90 ends at 81 when solved, -1 when there is no
solution (the backtrack popped an empty stack: the pop steps aside under the ghost absence policy and the -1
loaded before it stays).

## Run

	node tools/sudoku/run.js 530070000600195000098000060800060003400803001700020006060000280000419005000080079

`sudoku.js` is the solver as a plain script (the demo page loads it as one); `run.js` is the node runner that
loads the libraries and it, then runs the grid from the command line.

Prints the grid and the step count. The classic puzzle above takes 8,361,391 machine steps, about 65 s on
Node 22 (one JNumber instance per step is the cost; the machine was not built for speed). A grid with 20 to 30
empties takes under a second, which is what jcontroltest runs. The optional second argument is the step
budget (default 20,000,000).

## Checked by

tools/jnumbertest/jcontroltest.js: 20 empties to the known grid, 30 empties to a valid grid keeping the givens,
a grid with no solution ending in the empty-stack halt, and the budget stopping a run.
