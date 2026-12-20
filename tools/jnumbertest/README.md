# jnumbertest

Regression test for JNumber. Every result is checked against Node's BigInt. The libraries have no module
plumbing; each runner reads the library files and runs them as scripts in its own global scope (`loadLibrary`),
from the repository root, or from the folder given as the first argument (e.g. a folder of the `.min.js` files
under the plain names).

## What it does

- round trips of small values through `value()`, `toString()` and `toNumber()`
- every pair from a set of 21 small values, all four operations (covers the fpu engine, the trit engine,
  sign combinations and division by zero)
- 200 random values of up to 60 digits, all four operations (trit engine)
- a chained 300-digit plan with a JNumber operand
- `plan()` engine selection and `guard()` stopping a run
- `toNumber()` refusing a value that does not fit
- formulas as operands, every `result()` form, `remainder` and `modPow` against BigInt
- divideByZero: every line of the paper's section 3 tables and its worked examples
- infinitesimal: every row of the paper's Appendix D and E and section 5
- negativePrimes: the prime functions, Mersenne primes, a strong pseudoprime
- `functions`: sin, cos, tan, exp, log, sqrt, pi at a scale, and random of a trit count
- `proof()`: the proof program, verified by a JControl, and edits to it caught where they run
- a machine on the factory: `verify()` on the number, derived numbers carrying the machine

## How to build

Nothing to build.

## How to run

    node tools/jnumbertest/jnumbertest.js

Last line is `passed N, failed M`. Any failure prints the operation, the result and the expected value.
The test itself uses BigInt (ES2020), which is why it is a tool and not part of the library.

## jmatrixtest.js

    node tools/jnumbertest/jmatrixtest.js

JMatrix: products against BigInt, transforms against hand-worked points, the two engines' roll-ups against
their float formulas (within one unit of the scale), the three absence policies, the gate mask, every
traversal, maps, plan/guard/result on a chain of calculations, proof programs for a calculation's axioms and
for the cells (run by a JControl), `verify()` on a matrix made with a machine, derived matrices carrying the
machine, `create()` with a callback, and adding a calculation, a traversal and a set to an instance's own objects.

## jcontroltest.js

    node tools/jnumbertest/jcontroltest.js

JControl: GCD by Euclid (the gate branch, a loop, a stack; small and 30-digit operands against BigInt), a
two-stack tape, call and return, substitution, indirection, the step budget, the three absence policies on an
empty pop, poison and ghost targets, a gate-masked program, the tritwise operations, adding an operation to a
machine's own operations, the program's own proof program, and verify() on hand-written proof programs.

## nttcheck.js

Checks the NTT multiply on random blocks without any decimal conversion (which would take far longer than
the multiply at these sizes). The product is verified modulo three primes: a mod p times b mod p must equal
the product mod p, each worked by Horner over the bytes.

    node tools/jnumbertest/nttcheck.js <folder holding jnumber.js> <bytes of a> <bytes of b>

Sizes to cover each path: under 32768 bytes is schoolbook; 32768 and up is NTT with one prime; 566000 and
up is NTT with two primes and CRT. The piece split (operands over 2^23 bytes) is tested on a copy of the
library with `m_intNTTMaxLength` and `m_intNTTPiece` lowered, e.g. to 8192 and 4096:

    sed 's/m_intNTTMaxLength = 16777216/m_intNTTMaxLength = 8192/; s/m_intNTTPiece = 8388608/m_intNTTPiece = 4096/' jnumber.js > /tmp/jnumber-pieces.js
    node tools/jnumbertest/nttcheck.js . 20000 9000

jcontroltest.js also runs the sudoku control vector from tools/sudoku on small puzzles.

jtreetest.js checks the tree matrix (`jtree()`, a JMatrix with `pointers('tree')`): placement by the left-loaded rule, order
independence of the walk and dendrogram, every read (level, bucket, dendrogram, density, probability, entropy,
recency, next with back-off), tuples and contexts, a custom read, the node rows as matrix cells, and the tree's
proof program. `node tools/jnumbertest/jtreetest.js`.
