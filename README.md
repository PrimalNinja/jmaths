# JMaths

JNumber, JMatrix and JControl: exact arithmetic, the structures on it (matrices, maps and trees are one
structure, a tree being a matrix with its pointer cells constrained), a machine that runs programs over them,
and proofs that are programs the machine runs. JavaScript (ES5).
Copyright Cyborg Unicorn Pty Ltd. MIT License.

## JNumber

Fluent arbitrary-size integer.

The value is a trit block: balanced ternary, 4 trits per byte (2 bits a trit: 00 = 0, 01 = +1, 10 = -1),
least significant trit first, in a `Uint8Array`. No mantissa, no rounding: every operation is exact.

`jmatrix.js` adds JMatrix, a collection of JNumbers indexed by tuples: matrices, maps, trees (a matrix whose
pointer cells are constrained) and the traversals, calculations and sets over them, probability matrices
included. `jcontrol.js` adds JControl, a machine that runs a control vector, which is a program held as a
matrix - and proofs are programs it runs. Each has its section below.

## Use

```js
var objN = new JNumber('123456789012345678901234567890')
	.multiply('987654321098765432109876543210')
	.add(7)
	.divide(3)
	.result();                          // the raw value, for more work

objN.result(g_objJNumberForm.decimal);  // '40644210379007265075395010911207641110745821267037087842302'
objN.result(g_objJNumberForm.standard); // '4.0644210379007265075395010911207641110745821267037087842302 x 10^58'
```

`new JNumber(x)` holds x. An operand `x` anywhere is a JS number, a decimal string, a `Uint8Array` of packed
trits (the bytes form), or another JNumber, including one with a plan still pending: a formula is an operand
like any other, so `new JNumber(100).divide(new JNumber(10).subtract(3))` is a tree.

`new JNumber(x, objMachine)` (or `new JNumber(objMachine)`, the value set later) gives the number a JControl:
`verify()` runs its proof program there, and every number it makes - results, `divmod` parts, `functions`
values - carries the same machine. The constructor tells a value from a machine by what it is, so either may
be left out. A program makes one machine and hands it to what it creates; nothing is global.

The three files are plain scripts: no module system, nothing exported, nothing required. In a page they are
`<script>` tags and `JNumber`, `JMatrix`, `JControl` are the globals; the node test runners under tools/
read the files and run them as scripts the same way.

| Member | Does |
|---|---|
| `.value(x)` | sets the value; drops any plan. A decimal string is not parsed here: it becomes a `literal` step of the plan, sized from its digit count (n digits = ⌈2.096·n⌉ + 1 trits), so `guard()` refuses a million-digit literal before a trit of it exists. `result()` parses it; so does any immediate that needs the value (`toString()`, `compare()`, `pow()`, ...). The same holds for a decimal string given as an operand to a step |
| `.add(x)` `.subtract(x)` `.multiply(x)` `.divide(x)` `.remainder(x)` | queue a step |
| `.plan()` | the execution plan: sizes only, nothing calculated and nothing parsed. Per step the operation, trits in and out, FPU workspace bytes, bytes live; plus peak bytes. A `literal` step shows its digit count as `intTritsOperand` |
| `.guard(mb)` | identical to `.plan()` but stops at the first step whose live bytes would exceed `mb` megabytes; `intStoppedAt` then holds the step number |
| `.result()` | runs the plan; the value becomes the result; returns the instance (the raw value) |
| `.result(form)` | runs the plan and returns a view of the value: see Forms |
| `.compare(x)` `.lessThan(x)` `.greaterThan(x)` `.equal(x)` | ordering, infinitesimal tier included when that mode is on |
| `.sqrt()` `.abs()` `.negate()` `.sign()` `.isZero()` `.gcd(x)` | done at once on an evaluated value; sqrt is the integer square root (floor) by Newton's method; gcd is Euclid on the blocks, non-negative |
| `.lcm(x)` `.pow(n)` `.root(n)` `.log(base)` | done at once: least common multiple; whole power by squaring; floor of the nth root by bisection (odd n takes a negative); floor of the integer logarithm |
| `.factorial()` `.binomial(k)` `.primorial()` | done at once, exact; primorial within the sieve |
| `.modInverse(m)` `.jacobi(n)` `.isProbablePrime(witnesses)` | the inverse mod m (throws when there is none); the Jacobi symbol; Miller-Rabin with the witnesses given, deterministic only as far as they reach (`isPrime` chooses its own) |
| `.isSquare()` `.isPowerOf(b)` | booleans |
| `.digitSum(radix)` `.digitCount(radix)` `.tritCount()` `.tritSum()` `.tritLength()` | the digits of the value in a radix (sign dropped); the nonzero trits, the balanced-ternary weight (+1/0/-1 each), the trits taken |
| `.divmod(x)` | `{ objQuotient, objRemainder }` as new JNumbers in one division; this value unchanged |
| `.functions.random(trits)` | a new JNumber of exactly that many trits (the top trit nonzero), each trit from `Math.random()`. Random means random: to use a set of random numbers twice, keep the ones drawn |
| `.functions.sin(d, scale, guard)` `.cos` `.tan` `.exp` `.log` `.sqrt` `.pi` | round(f(this / d) · scale) as a new JNumber, exact to the scale (see Exact functions under JMatrix); `pi` gives round(π · this / d · scale) |
| `.axioms` | the operations' axioms (`add`, `subtract`, `multiply`, `divide`, `remainder`), each `{ arrNeeds, fnGives }`; `.proof()` writes them into a program (see Proofs). Extend by assignment |
| `.proof()` `.verify()` | the proof program; it run on the machine the number was made with (throws without one): `{ blnVerified, intEntry, strReason }` |
| `.modPow(e, m)` | this ^ e mod m, done at once by Montgomery multiplication; m not a multiple of 3 |
| `.mode({...})` `.modes()` | switch the extensions on or off; read them |
| `.toString()` `.toNumber()` `.block()` | the decimal string; a JS number (throws if not exact); the raw block |

Nothing is computed until `.result()`. Divide is truncated (toward zero), as JS `/` on integers; remainder has the
sign of the dividend. A JS number over 2^53 - 1 is refused: pass it as a string.

## Forms

`result(form)` with a constant from `g_objJNumberForm`:

| Constant | Returns |
|---|---|
| `raw` (0) | the instance, the same as no parameter |
| `decimal` (1) | the digits as a string |
| `standard` (2) | standard form, `x × 10^n` written `1.23456 x 10^5`, exact: the whole mantissa, trailing zeros dropped (also called scientific notation or exponent form) |
| `trits` (3) | the balanced digits as text, most significant first: `+`, `0`, `-` |
| `number` (4) | a JS number; throws if the value does not fit exactly |
| `bytes` (5) | a `Uint8Array` of the packed block, 4 trits a byte, least significant first; `new JNumber(bytes)` reads it back |

The form is output only; it never changes what is computed.

## Extensions

Each is off by default, and off means exactly the behaviour above. `new JNumber(x).mode({ divideByZero: true })`
switches one on for that instance; results carry the mode. An operand still in the default mode joins any
instance; two instances with extensions on must agree, or the operation throws.

### divideByZero

Division by zero is a value (see *Alien Maths - Division by Zero*). Two of them:

- poison, written `#`: anything it touches becomes `#`
- ghost, written `#'`: it steps aside when it meets a real number

Which one a zero denominator gives is a mark on the denominator, declared in advance:

```js
new JNumber(10).divide(new JNumber(y).upTack()).add(42)    // (10/y)' + 42: 42 when y is 0
new JNumber(10).divide(y)                                   // 10/y: # when y is 0 (unmarked = poison)
new JNumber(10).divide(new JNumber(y).downTack())           // the same, the poison stated
new JNumber(y).subtract(z).result().upTack()                // a formula's result, marked, for use as a denominator
```

`.upTack()` and `.downTack()` mark an instance. The mark is
a property of the value, does nothing to a real number (`r' = r`) and is only consulted when the value is a zero
denominator. `isUndefined()` tells `#` and `#'` from numbers; arithmetic alone cannot, on purpose.

The tables, all implemented and tested: `#` wins every operation; `#'` vanishes under `+` and `-`, acts as zero
under `×`, is a hard error (`#`) as a denominator, stays `#'` over zero; `# + #' = #`. What a poison does to
the rest of an evaluation is the `onPoison` policy (carry, stop, abort - see Callbacks and the poison and ghost
policies); `plan()` sizes every step regardless.

`#` and `#'` are the ASCII forms of ⊥ and ⊥'; `value('#')` and `value("#'")` construct them. The method names
follow the glyph: ⊥ is a tack with its bar at the bottom (Unicode names it UP TACK, after the stem).

### infinitesimal

A value carries an offset (exact, above, below), an elevation (1..radix-1) and a nudge count, written as in the
paper: `1...2[3]` is one, above, elevation 2, three nudges; `5.-.1` is five, below, elevation 1. The nudge count
is itself a JNumber, so it is unbounded. `value('1...2[3]')` parses the notation; `toString()` and every form
print it.

| Member | Does |
|---|---|
| `.nudgePositive()` `.nudgeNegative()` `.nudgeBack()` | one nudge on, one nudge off; from an exact value the first nudge sets the offset and elevation 1 |
| `.elevateUp()` `.elevateDown()` | one elevation; past the radix carries one into the base |
| `.standardPart()` | drops the tier, leaving the base |
| `.radix(n)` | elevations per unit of the base (default 10) |
| `.compare()` and friends | base, then offset, then elevation, then nudges |

Arithmetic follows the as-built rules of the paper: elevations add with sign (carry into the base at the radix,
surviving nudges promoted to elevation 1), multiply (the tally rule, kept pluggable in spirit: it is one
function), floor-divide; nudges add or cancel by count. The `0/0` seam of the paper is joined: with
`divideByZero` on as well, a pure infinitesimal over a pure infinitesimal takes the denominator's mark.

### negativePrimes

The integers' primes have four factors, ±1 and ±p, and -7 is as prime as 7 (see *Negative Primes and Inverse
Primes*). Off, the functions give the textbook answers; on, the paper's.

| Member | Off | On |
|---|---|---|
| `.isPrime()` | positive primes only | P and negP |
| `.factorCount()` | 2 for a prime; the count of positive divisors otherwise (under 10^12) | doubled: 4 for a prime |
| `.primeSet()` | `'P'` or `'none'` | `'P'`, `'negP'` or `'none'` |
| `.primeIndex()` | π(x), the count of primes up to x | also π₋(x) on negP, counting outward from -2 |
| `.nthPrime(n)` | the nth of P | n < 0 gives the nth of negP |

`primeIndex` and `nthPrime` work within a shared sieve to 10^7. `isPrime` has no limit: it is trial division by
the primes under 1000, then Miller-Rabin on `modPow`, deterministic to 3.3 × 10^24 (13 witnesses) and 26 rounds
beyond. 2^521 - 1 (157 digits) tests prime in 0.7 s.

### Montgomery modPow

`modPow` never divides in its loop: the operands go into Montgomery form (R = 3^(12n) for an n-limb modulus),
every step is a limb multiply plus a cancellation of the low limb, and the exponent is walked two trits at a time
against precomputed g^0..g^8. The construction is the one in jsconnect's `trits.js`, carried to balanced 12-trit
limbs: the only requirement that changes is that the modulus is not a multiple of 3.

## Callbacks and the poison and ghost policies

Every operation takes an optional trailing callback, and every value carries two policies for what an
undefined result does to the evaluation it is in.

### The callback

`add(x, fn)`, `subtract`, `multiply`, `divide`, `remainder` (planned), and `abs(fn)`, `negate`, `sqrt`, `gcd`,
`modPow`, `shiftTrits`, `tritAnd` / `tritOr` / `tritXor` / `tritNot`, `nthPrime` (done at once). On JMatrix:
`calculate(name, arg, params, fn)` (fired when the step runs in `result()`), `traverse(name, params, fn)`,
`walk(name, params, fn)`, `read(name, params, fn)`. On JControl: `run(budget, fn)`, called after every entry
with the machine and the entry.

A JNumber callback fires when its node is evaluated and gets `(objResult, objContext)`: the node's result as a
JNumber, and `{ strOp, intStep, arrPath, arrOperands }` (the operands as JNumbers over the live records: read
them, don't change them). It returns nothing to keep the result, or a replacement: a plain value, or a JNumber
- including one built fluently on what it was given, which is then a separate evaluation of its own, run at
that point under the same policies. So a callback is a per-node substitution, a mark, a short-circuit, or an
entire alternative calculation, as needed:

```js
new JNumber(5).mode({ divideByZero: true, onPoison: 'stop' })
	.divide(0, function(objX_a, objContext_a)
	{
		return objX_a.isUndefined() ? new JNumber(objContext_a.arrOperands[0]).multiply(1000).add(1) : undefined;
	})
	.add(7).result();	// 5008: the poison was intercepted, the stop never happened
```

A callback is not a parameter that can be left out by accident: anything passed that is not a function throws.

Plan is the best outcome: every node sized as if it comes out real, nothing discounted for a poison it cannot
foresee (an earlier version sized a poisoned subtree as free; that was wrong by this rule and is gone). What a
callback does cannot be seen from the plan, so its step is noted `callback: cost unknown` and counted in
`intUnknownSteps`; guard counts it as nothing towards the limit and says so. A guard that passes with unknown
steps in it passes for what can be seen.

### The policies: carry, stop, abort

Mode keys `onPoison` and `onGhost`, each `'carry'` (default), `'stop'` or `'abort'`, on JNumber, JMatrix and
JControl (a matrix or machine passes them to its cells). They are the evaluating instance's own: operands with
different policies are not a mode mismatch.

| | the tree (one JNumber result) | the map (a calculation over cells) | the machine (a run) |
|---|---|---|---|
| carry | the mark is a value; every node evaluates, the tables decide each one, callbacks fire; the result is marked. Costs the whole evaluation, possibly more than the clean path: that is what buys a finished calculation with information in it instead of a flag | every cell computed; the mask comes out complete | the run continues with the mark in the accumulator |
| stop | the first node whose result is marked ends this tree; `stoppedAt()` gives `{ strOp, intStep, arrPath, strMark, strPolicy }`; the value is the mark | every cell is still computed (each cell is its own tree); the marked cells carry their `stoppedAt()` | each entry is its own tree: the run continues, the accumulator carries where it stopped |
| abort | `result()` throws an Error with `objJNumberAbort` set to that record | the first marked cell ends the calculation; the result is the matrix as far as it was filled, with `stoppedAt()` = `{ arrIndices, objNode }` (the cell and the node inside it); cells done before it are kept, the rest absent | the run halts in state `aborted`, `stoppedAt()` = `{ intEntry, strName, objNode }`, `describe()` carries it |

The callback fires before the policy is applied, so a callback that replaces a marked result with a real one
cancels the stop or abort at that node: terminate early becomes intercept early. The one evaluation skip that
remains is an operand subtree on the right of a poison with no callback anywhere in it and none on the node:
its result is `#` whatever happens, and nothing can observe that it was not run.

Inside a map calculation the map's policy governs: cells are evaluated under the map's mode, so a cell's own
policy does not apply there (the map's abort is the map's decision about its own process). A JNumber used on
its own uses its own. The same holds for the machine and its accumulator.

## Proofs: programs the machine runs

A calculation can be tested by running it. A proof is different: it says what the result rests on. Every
operation carries its axioms - what it needs and what it guarantees under the modes in force - and `proof()`
on a number, a matrix or a machine walks the plan without calculating anything and writes a *program*: a
control vector of `[operation, mode, operand, comment]` rows that JControl runs. `new JControl().verify(rows)`
runs it and answers `{ blnVerified, intEntry, strReason }`: the program ran to its end, or it halted at the
entry that failed, with the reason. `proofText(rows)` renders it for reading. A hand-written program is
verified the same way as a written one, and an edited line fails where the edit bites - the reader is the
machine, and it does not consult the writer.

There are two parts, and the boundary between them is kept honest. The axioms themselves - that `a + 1` is one
more than `a`, that a quotient of non-negatives is non-negative - are declared, not proved: they are the
`axiomAdd`, `axiomDivide`, ... operations, and what each gives is the library's statement of it. A chain built
from them is checked mechanically, which is what this does. `x + 1 is one more than x` is true under the mode
it was computed in and nowhere else - with divideByZero on, `# + 1` is `#` - so a proof always reads "holds
under these modes, given these grants": the flags are the assumptions made explicit and switchable. Finding
a proof is a search, and this does not pretend to do it.

```js
var objMachine = new JControl();
var objX = new JNumber(5, objMachine).divide(new JNumber(3).subtract(3));
var arrRows = objX.proof();
objX.verify();                              // { blnVerified: true, intEntry: -1, strReason: '' } - the same as the two lines below
objMachine.proofText(arrRows);
// 0: proofMode immediate 0    ; modes: none
// 1: claim immediate 3    ; literal 3 is real, nonzero, nonnegative
// 2: store immediate 0
// ...
// 7: axiomSubtract direct 1
// 8: store immediate 2    ; step 1 gives real
// ...
// 12: grant immediate 2    ; assumed: divisor nonzero (step 1 is not known nonzero)
// 13: axiomDivide direct 2
// 14: store immediate 3    ; step 2 gives real
objMachine.verify(arrRows);                 // { blnVerified: true, intEntry: -1, strReason: '' }
arrRows.splice(12, 1);                      // take the grant away
objMachine.verify(arrRows);                 // { blnVerified: false, intEntry: 12, strReason: 'divide: divisor nonzero is not discharged' }
```

### How a proof program runs

The machine keeps, beside its accumulator and memory, a mask of guarantees per value (`real`, `nonzero`,
`nonnegative`, `poison`, `ghost`), the proof mode mask and the grants in force. The proof operations:

| Operation | Does |
|---|---|
| `proofMode m` | the modes the proof holds under (bits: divideByZero 1, infinitesimal 2, negativePrimes 4) |
| `claim x` | loads a literal (or a mark) with what a literal of that value is - its guarantees are read off the value itself |
| `axiomAdd a` `axiomSubtract` `axiomMultiply` `axiomDivide` `axiomRemainder` | the axiom applied to the accumulator and the operand's memory cell: each need is discharged by the guarantees the operands carry, by the mode, or by a grant - or the machine halts naming the need; the result carries what the axiom gives |
| `grant g` | an assumption accepted for the next axiom step (bits: 1 operands defined, 2 divisor nonzero) |
| `assume 0` | nothing is guaranteed past here (a callback, a calculation with no axioms) |
| `checkZero` `checkNonzero` `checkPositive` | the accumulator is tested; a failure halts with the value |
| `checkOpcode n` `checkMode` `checkOperand` `checkTarget` | the checks a machine's own proof uses on a program's entries |
| `note` | a comment line; does nothing |

A proof is data: store it, mask it with a gate, hand it to another machine. Everything the ordinary
operations do is available inside one, which is how a matrix proof has the machine sum a transition row and
test the sum, rather than asserting it.

### The machine on the constructor

A number or matrix is made with its machine - `new JNumber(x, objMachine)`, `new JMatrix(rows, objMachine)`,
`new JMatrix(objMachine).pointers('tree')` - and `verify()` on it
runs its own `proof()` there. Every number or matrix it makes (a result, a copy, a walk, a set, a tree read,
a cell, a `divmod` part) carries the same machine, so a program constructs one JControl, gives it to the
first values it makes, and never names it again; two programs on one page have two machines and see nothing
of each other. A value made without a machine cannot `verify()` - it throws rather than make a machine
behind your back. A machine's own memory, stacks and accumulator carry that machine.

### On the other objects

The per-node principle: a matrix built on a proven JNumber mechanism stays proven, but it is checked node by
node, not assumed.

- JMatrix `proof()`: the matrix's own invariants - the scale whole and positive, then every cell's own proof
  program in turn (a hole read by the absence policy); on a tree, after the cells, the in-order walk tested
  neighbour by neighbour and the counts summed against the total. JMatrix `proof(name, argument, parameters)`:
  a calculation's axioms (`objMatrix.axioms[name]`) checked against the actual matrices before it runs -
  `step`: the state has n cells, the transition matrix is n x n at the same scale, and every row is summed by
  the machine and tested against the scale; `multiply`: the shapes conform; `add`, `subtract`, `hadamard`,
  `gate`: the same shape; `normalise`: the total is not zero; `residues`: the modulus is not zero. A
  calculation with no axioms declared is an `assume` line, never a claim.
- JControl `proof()`: the loaded program entry by entry - the opcode names an operation, the mode is known,
  the operand is a real value or a mark (the walker's halt and skip), an immediate jumpTo or call lands on an
  entry of the program.

## JMatrix

A collection of JNumbers indexed by tuples. With a shape it is a matrix (every cell of the shape is a cell);
without one it is a map (any tuple is a key, the rest are absent). Trees, maps and matrices are one structure
with different constraints on the index set, and JMatrix is that structure. Cells are JNumbers, so everything
above applies to them; the matrix carries one mode for all of them.

```js
var objT = new JMatrix([[2, 0, 0], [0, 2, 0], [0, 0, 1]])               // scale by 2 (homogeneous 2-D)
	.calculate('multiply', new JMatrix([[1, 0, 3], [0, 1, 4], [0, 0, 1]]), null);   // after a translation (3, 4): planned, not run

new JMatrix([[1, 1], [2, 0]]).calculate('transform', objT, null).result().toString();   // [["8","10"],["10","8"]]
```

As on JNumber, nothing is computed until `result()`: `calculate` queues a step, `plan()` sizes the chain from
the shapes (estimates, flagged as such), `guard(mb)` stops at the step that would exceed the megabytes, and
`result()` runs the chain - the matrix becomes the result when the chain ends in a matrix, and the value is
returned when it ends in one (`sum`, `count`, `determinant`, `contains`...), the matrix left as it was. A
pending matrix given as an operand is resolved first. Reads (`cell`, `toString`, `keys`...) refuse while a
plan is pending, so a guard is never bypassed by accident; `calculations.name(...)` runs one now.

| Member | Does |
|---|---|
| `new JMatrix(rows, objMachine)` | from nested arrays: `[1, 2, 3]` is 1-D, `[[..], [..]]` 2-D, deeper is deeper, or from another JMatrix; `new JMatrix()` is an empty map; the machine is optional and carried to what the matrix makes, and the constructor tells a source from a machine by what it is |
| `.shape([r, c, ...])` `.shape()` | set or read the shape; `null` makes a map |
| `.set([i, j], x)` `.cell([i, j])` `.has()` `.remove()` `.count()` `.keys()` `.each(fn)` | the cells |
| `.scale(S)` `.scale()` | a cell stands for cell / S: how fractions and probabilities are held exactly |
| `.absence('poison' | 'ghost' | 'zero')` | what a missing cell reads as (default poison) |
| `.calculate(name, argument, parameters, fn)` | queue one of `.calculations`; `null` for what it does not take; the callback sees the step's result |
| `.plan()` `.guard(mb)` `.result()` | the plan of the queued steps (shapes, trits, bytes, peak); the plan stopped at a size; run it |
| `.calculations` `.traversals` `.sets` `.axioms` `.reads` | this matrix's own objects of named functions, extended by assignment |
| `.create(name, parameters, fn)` | a set by name as a new matrix, the callback seeing the result; `sets.name(parameters)` is the same without the callback |
| `.traverse(name, parameters)` `.walk(name, parameters)` | the index tuples a traversal visits; the cells it visits, as a 1-D matrix |
| `.pointers('tree' | 'none')` `.pointers()` | the constraint on the pointer cells, set before any cell is placed (see Trees); read it |
| `.proof()` `.proof(name, argument, parameters)` | the proof program (see Proofs) |
| `.verify()` `.verify(name, argument, parameters)` | the proof program run on the machine the matrix was made with (throws without one) |
| `.toArray(form)` `.toString()` | nested arrays of the cells in a `g_objJNumberForm` form (value or name) or `'scaled'`, which prints a scaled cell as a decimal fraction |
| `.mode({...})` `.modes()` `.copy()` | the cells' JNumber mode; a deep copy |

### Traversals

Entries of `objMatrix.traversals`, each `function(objParameters_a)` on its matrix returning an array of index
tuples. The one that matters is `line`: `{ origin, direction, count, wrap }` visits origin + k × direction in
any number of dimensions; leaving the shape throws unless `wrap` is true, when each index wraps modulo its
extent (a tracker's order list, or the prime circle). `row`, `column`, `diagonal` and `all` are lines or
walks over the shape. A new traversal is one assignment:

```js
objM.traversals.antidiagonal = function(objParameters_a) { ... return arrIndexTuples; };
```

It is that matrix's own: another instance does not have it unless it is given it too, and nothing outside the
two of them knows.

### Calculations

Entries of `objMatrix.calculations`, each `function(varArgument_a, objParameters_a)` on its matrix returning
a JMatrix or a JNumber; `calculate(name, ...)` queues one by name. Shipped:

| Name | Argument | Does |
|---|---|---|
| `add` `subtract` `hadamard` | a matrix of the same shape | cell by cell |
| `scalar` | a number or JNumber | every cell times it; `{ scale }` for a scaled scalar |
| `multiply` | a matrix | the matrix product; inner dimensions must agree or it throws |
| `transpose` | | |
| `transform` | a (D+1) x (D+1) homogeneous transformation | applied to every point of an N x D points matrix |
| `sum` `max` `min` | | over the shape, so a hole reads by the absence policy |
| `normalise` | | each cell over the total: shares at the scale; `{ total }` to divide by something else |
| `step` | the transition matrix | one Markov step: the state (n cells, 1-D or 1 x n) times the row-stochastic matrix, scale divided out; the units truncation loses are given back to the cells with the largest remainders, so the mass is exact across any number of steps |
| `probabilityRollup` | | the Probability Engine's roll-up per group, see below |
| `plausibility` | a clue mass vector | the Plausibility Engine's roll-up per hypothesis, see below |
| `gate` | a data matrix | the data times this matrix's gates `(c/c)'`: the mask of the division paper, section 8.7 |

Scales: a product of two scaled matrices keeps the larger scale and divides the other out; a scaled matrix
times an unscaled one keeps its scale. So a rotation held as `[[6, -8], [8, 6]]` at scale 10 is cos 0.6, sin
0.8, and applying it to the point (5, 0) gives (3, 4), exactly. Rotations by angles whose sine and cosine are
not rational are supplied as scaled integers at whatever precision the caller wants; nothing in JMatrix rounds.

### Sets: the matrix creators

Entries of `objMatrix.sets`, each `function(objParameters_a)` returning a new JMatrix:
`new JMatrix().sets.primes({ upTo: 30 })`, or `create('primes', { upTo: 30 }, fn)` with a callback. A set is a
matrix, so everything above applies to it the moment it exists.

| Name | Parameters | Gives |
|---|---|---|
| `range` | `{ from, to, step }` | an arithmetic progression |
| `build` | `{ count, fn }` | `fn(i)` for i = 0..count-1 |
| `constant` `identity` | `{ shape, value }`, `{ n, scale }` | filled; the unit of multiply |
| `powers` `squares` `triangular` `fibonacci` | `{ base, count }`, `{ count }` | the named sequences |
| `collatz` | `{ start, budget }` | the sequence to 1, or throws at the budget |
| `primes` | `{ set: 'P' or 'negP', count }` or `{ set, upTo }` | the prime set by ordinal or by bound (within the sieve); the cells carry `negativePrimes` |
| `invP` | `{ N }` | the paper's inverse primes, finitely: p_n + negP(N - n + 1) |
| `fill` | `{ count, fn, scale, from, step, denominator, guard }` | `round(fn(x) * scale)` for x = (from + i·step) / denominator, all integers; `fn` the name of one of JNumber's `functions` or a function over JNumbers; exact to the scale, no doubles (see Exact functions) |
| `coprime` | `{ count, from }` | count numbers walking up from `from`, each coprime to every one chosen before it: a set of a defined size with no shared period (from 2 it is the primes; from 100: 100, 101, 103, 107, 109, 111, 113, 119) |
| `geometric` | `{ from, ratio, count }` | a geometric progression |
| `lucas` `pell` `catalan` `bell` `partitions` | `{ count }` | the named sequences, exact (partitions by Euler's pentagonal recurrence; p(100) = 190569292) |
| `harmonicNumerators` `harmonicDenominators` | `{ count }` | H_1 .. H_count in lowest terms, as two sets |
| `composites` `semiprimes` `squarefree` | `{ upTo }` | by bound |
| `factors` | `{ n }` | rows `[prime, exponent]` by trial division with the sieve primes (to 10^7); a cofactor left over is accepted if `isPrime` says so, otherwise the set throws - beyond trial division this library does not guess |
| `divisors` | `{ n }` | all divisors ascending, from the factorisation |
| `totients` `moebius` `sigma` | `{ count }` | phi, mu and the sum of divisors for 1 .. count |
| `pythagorean` | `{ upTo }` | the primitive triples with hypotenuse at most upTo, rows `[a, b, c]`, by Euclid's formula |
| `random` | `{ count, trits }` | count values of `functions.random(trits)` |
| `polynomial` | `{ coefficients, count }` | p(0) .. p(count-1) in exact arithmetic |
| `digits` `trits` | `{ n, radix }`, `{ n }` | a number as the set of its digits (most significant first) or trits (-1, 0, 1) |
| `continuedFraction` | `{ p, q, count }` | the partial quotients of p / q, floor convention, at most count |
| `product` | `{ a, b, fn }` | the cartesian product of two 1-D sets as rows `[a, b]`, or a 1-D set of fn(a, b) |

The traversal `shuffle` visits a matrix in a random order (Fisher-Yates over `Math.random()`).


### Exact functions

`objNumber.functions` holds `sin`, `cos`, `tan`, `exp`, `log`, `sqrt` and `pi`, each
`fn(varDenominator, varScale, intGuard)` on its number x giving `round(f(x / d) * scale)` as a new JNumber, computed in
JNumber arithmetic at `scale * 10^guard` (guard 15 unless given) and rounded once at the end: the series
(Taylor for sin, cos and exp, artanh for log, Machin for pi) run until a term is zero at the working unit,
with range reduction first (sin and cos into [-pi, pi], exp by halving and squaring, log by powers of two).
There is no double anywhere, so the scale is whatever you ask for: `new JNumber(1).functions.sin(1, '1' + 300
zeros)` is sin 1 to 300 places (checked against an independent 330-digit computation),
`new JNumber(1).functions.pi(1, 10^30)` is pi to 30 places, and `fill` with `step: new JNumber(1).functions.pi(1,
10^12), denominator: 8 * 10^12` samples at exact multiples of pi / 8. The
one honest limit: a value within 10^-guard of a half unit of the scale can round either way; raise `guard`
if a case needs it. A pole of tan cannot be hit in fixed point, so tan near one is large, not an error; an
exact zero cosine throws.

More calculations: `sort`, `distinct`, `reverse` (any shape, the traversal order reversed), `cumulative` and
`differences` (1-D; the prime gaps are `primes` then `differences`), `product`, `count`, `mean` (floor),
`median`, `gcd` and `lcm` of all cells, `determinant` (Bareiss, exact, the scale divided out), `adjugate`,
`inverse` (the adjugate with `objDeterminant` on the result - inverse = adjugate / determinant cell by cell,
the division left to the reader until a cell can hold a ratio; a singular matrix throws), `trace`, `rank`
(fraction-free elimination), `power { n }` (square matrices, n = 0 the identity), `kronecker`, `outer`,
`convolve` (1-D, the polynomial product), `contains`, `indexOf`, `isSubset` (as JNumber 1 / 0 or index),
`histogram { m }` (rows `[residue, count]`), `apply { fn }` (the map, fn given a copy of each cell) and `zip
{ fn }` (cell by cell with the argument's cell), `difference` and `symmetricDifference`.

Set algebra, as calculations: `union` and `intersection` (the values in either or both, each once, ascending,
carrying the first matrix's mode), `bounds` (a 2-cell matrix `[least, greatest]`) and `filter` (`{ min, max }`
inclusive, either optional, or `{ fn }` a predicate given a copy of each cell). `gcd` is on JNumber
(`new JNumber(462).gcd(1071)` is 21, Euclid on the blocks) and is what `coprime` builds on.

With the traversals `reverse` (a set from its far end) and `everyNth` (`{ n, offset }`) and the calculations
`shift` (every cell plus a constant), `overlap` (how many values two sets share) and `residues` (`{ m }`,
every cell mod m, positions on a circle), the negative-primes paper's manipulations are one line each:

```js
var objSets = new JMatrix();
objSets.sets.primes({ set: 'P', count: 10 })
	.calculate('add', objSets.sets.primes({ set: 'negP', count: 20 }).walk('everyNth', { n: 2, offset: 1 }), null).result();
// the paper's section 5 table: -1, -4, -8, -12, -18, -24, -26, -34, -38, -42

objSets.sets.primes({ upTo: 100 })
	.calculate('overlap', objSets.sets.primes({ set: 'negP', upTo: 100 }).calculate('shift', 100, null), null).result();
// section 6: the overlaps of P and negP + k are the ways to write k as a sum of two primes: 12 for 100
```

### Matrices as probability

The prior art is the Markov chain: a row-stochastic matrix (each row a distribution, summing to 1) times a
state vector is one step of the chain, and powers of the matrix are its evolution. With a scale that is exact
here: `[[0.9, 0.1], [0.5, 0.5]]` is `new JMatrix([[900, 100], [500, 500]]).scale(1000)`, and `step` from the
state `[1, 0]` gives `[0.9, 0.1]`, then `[0.86, 0.14]`.

The two engines' formulas (from *Probability Engine and Plausibility Engine - every formula that is
implemented*) are calculations:

- `probabilityRollup` on a groups x 2 matrix of (value V, row count n) with `{ total: T, k: 8, priors: [...],
  scale: 10^9 }` returns groups x 4: share V/T, estimate (share n + prior k)/(n + k), low, high, with margin
  0.5/sqrt(n + k) done as floor(sqrt(S^2 / 4(n + k))), which is exact to the scale (floor(sqrt(y)) =
  floor(sqrt(floor(y)))). A null prior means "use the share", as the engine does.
- `plausibility` on a clues x hypotheses stance table (1 supports, -1 contradicts, 0 neutral) with the clue
  mass vector (weight x status weight, scaled) returns hypotheses x 3: belief S/T, plausibility 1 - C/T,
  point (S + N/2)/T.

The tests check both against the float formulas to within one unit of the scale.

### Holes, and the two-run mask

A matrix with holes read under `poison` gives `#` for every result a hole reaches: a dependency map. Read
under `ghost` it gives every result the present cells support: the partial answer. Read under `zero` it
is the sparse-matrix convention. The same matrix, the same calculation, three readings; which holes are
faults and which are filters is the absence policy, declared, never a silent zero. `gate` makes the mask
explicit as a matrix of `1` and `#'` and applies it by multiplication, so masks compose by multiplying.

## JControl: the control vector and its machine

A control vector is a program held as data: an N x 3 JMatrix of (operation, addressing mode, operand)
triples. Because it is a matrix it can be stored in the bytes form, computed by a calculation, and masked by a
gate: a masked entry's operand is `#'` and the entry steps aside; a `#` operand halts the machine. JControl is
the machine that walks it: a program counter, an accumulator, a memory map, any number of ordinal-numbered
stacks, a return stack for `call`, and a step budget. It is a two-stack machine when two stacks are in use,
which is Turing complete, and the budget is what makes a run sizeable.

```js
var objMachine = new JControl();
objMachine.memory().set([0], 1071).set([1], 462);
objMachine.program([
	['load', 'direct', 1],        // acc = b
	['gate', 'accumulator'],      // acc = 1 if b != 0, else #'
	['multiply', 'immediate', 5], // acc = 5, or #'
	['jumpTo', 'accumulator'],      // 5 is the loop body; #' falls through
	['halt', 'immediate'],
	['load', 'direct', 0],        // acc = a
	['remainder', 'direct', 1],   // acc = a mod b
	['push', 'immediate', 1],
	['load', 'direct', 1],
	['store', 'immediate', 0],    // a = b
	['pop', 'immediate', 1],
	['store', 'immediate', 1],    // b = a mod b
	['jumpTo', 'immediate', 0]
]).run(1000);
objMachine.memory().cell([0]).toString();   // '21'
```

There is no compare-and-branch. The test is the paper's gate: `gate` turns the accumulator into `1` or `#'`,
a multiply turns that into a target or `#'`, and `jumpTo` on the accumulator jumps or falls through. The branch
is arithmetic.

Branch on zero is the gate inverted by arithmetic: `gate`, `subtract 1` (1 becomes 0, `#'` becomes -1), `gate`
again, multiply, jumpTo. The assembler takes labels: a row that is a string names the next entry, and a string
operand that is a label becomes its entry number.

### Turing completeness: the sudoku solver

Unbounded cells, indirect addressing and the gate branch make the machine a counter machine with any number
of registers, which is enough. The demonstration is `tools/sudoku/sudoku.js`: a sudoku solver as a control
vector - depth-first search with backtracking, the grid in memory 0..80, the trail on stack 1, every decision a
gate-and-jumpTo. About 150 entries. The classic puzzle (`530070000...`) solves in 8,361,391 steps, about 65 s;
a grid with 20 to 30 empties in under a second, which is what the test runs. No solution ends with the
backtrack popping an empty stack: the pop steps aside under the ghost absence policy and the -1 loaded before
it is the answer.

| Member | Does |
|---|---|
| `.program(rows or matrix)` | the control vector; rows `[name, mode, operand]` (a fourth column, a comment, is ignored) go through `.assemble` |
| `.assemble(rows)` `.disassemble(matrix)` | rows to the N x 3 matrix, labels resolved; the matrix back to rows |
| `.programRegister(rows or matrix)` | another control vector, by ordinal, for `substitute` |
| `.run(budget)` | runs until the program ends, halts, is poisoned, or the budget is spent; returns `describe()` |
| `.describe()` `.plan()` | state, counter, steps, accumulator, stack depths; the decoded program and budget, nothing run |
| `.memory()` `.stack(n)` `.accumulator()` | the memory map; stack n bottom first as a 1-D matrix; the accumulator |
| `.absence(policy)` | what an empty pop or an unset address reads as: poison halts, ghost skips the entry, zero reads 0 |
| `.push(n, x)` `.pop(n)` `.jump(i)` `.halt()` `.setAccumulator(x)` | for operations to use |
| `.haltedAt()` | where and why the last run halted: `{ intEntry, strReason }`, or null |
| `.verify(rows)` `.proofText(rows)` `.proof()` | run a proof program on a fresh machine (see Proofs); render one; the proof program of the loaded program. `verify()` on a number or matrix made with this machine is `machine.verify(value.proof())` |
| `.operations` `.addressing` | this machine's own operations by name; the addressing modes by name |

Addressing modes, `objMachine.addressing`: `immediate` (the operand is the value), `direct` (a memory address),
`indirect` (the address of a cell holding the address), `accumulator` (the operand is ignored).

Operations, `objMachine.operations`, each `function(objOperand_a, intEntry_a)` on its machine with the operand
already resolved: `load`, `store`, `add`, `subtract`, `multiply`, `divide`, `remainder`, `abs`, `negate`,
`sqrt`, `shiftTrits`, `tritAnd`, `tritOr`, `tritXor`, `tritNot`, `gate`, `jumpTo`, `call`, `return`,
`substitute`, `push`, `pop`, `halt`, and the proof operations (`claim`, `grant`, `assume`, `proofMode`,
`note`, the `axiom*` and `check*` lines). A new one is an assignment on the machine that gets it; the opcodes
are the sorted operation names, so programs stay integer matrices and a machine with an extra operation
numbers it where its name falls.

Tritwise operations are on JNumber as well: `tritAnd` (per-trit minimum), `tritOr` (maximum), `tritXor` (sum
without carry, balanced), `tritNot` (negation, which is also negating the number), `shiftTrits(k)` (times or
divided by 3^k).

### Files

- `jcontrol.js` - JControl; needs `jnumber.js` and `jmatrix.js`
- `jcontrol.min.js` - Closure output
- `tools/jnumbertest/jcontroltest.js` - its regression test

## Design notes and open points

Decisions and limits worth knowing before relying on the extensions, recorded here rather than in code.

### The interaction table

Each extension defines its own values; the cross cases are the library's. What holds now:

| Case | Rule |
|---|---|
| poison against anything, including an infinitesimal | poison |
| ghost against an infinitesimal under + and - | the infinitesimal, tier intact |
| ghost or poison in `compare` and its friends | throws (compare needs two real values) |
| `0...n / 0...m` (both bases zero) | the denominator's mark: poison, or ghost if marked (the paper's 0/0 seam) |
| real `x / 0...1` | throws: it is an infinite, and no infinite tier exists; a wrong answer that looks plausible is worse than a stop. `0...a / 0...b` still takes the denominator's mark |
| `remainder` with an infinitesimal operand | throws |

Anything not in the table throws. The table is meant to stay small and explicit.

### Infinitesimals on an integer base

The reference implementation is ULP-relative: ten elevations carry one unit in the last printed decimal place
of a float base. An arbitrary-size integer has no ULP, so here the unit is 1: ten elevations (the radix) carry
one into the base, and offset, elevation and nudge count are exact second components beside it. Every row of
the reference tests passes unchanged because they only ever used the unit. The nudge count is a JNumber, so it
is unbounded, which is the one property the paper says a float cannot give.

### Negative primes are an index structure

`isPrime`, `factorCount` and `primeSet` are about one value and belong on JNumber. `primeIndex` and `nthPrime`
are ordinal positions in a set, and the rest of the paper (shifts, every-2nd negP, invP, the Goldbach overlap
count, circle stepping) is traversal of that set. Their natural home is a JMatrix traversal, `primes` with
`{ set, from, count }`, with the flag deciding whether negP exists. The two ordinal functions will move there
when that traversal is built.

### invP's index at infinity

The negative-primes paper indexes negP from its far end, `negP(∞ - n + 1)`, and cites the hyperreals, where one
object H is both an infinite index and the reciprocal of an infinitesimal. The infinitesimal framework as
built has no infinite: `...9` is the largest elevation before a unit carry. The identification exists only once
the paper's two-tier split is built, an infinite tier whose unit is 1 / `...1`. When it is, invP's ∞ is that H
and Negative Primes depends on the infinitesimal flag. No second infinite will be invented for invP alone.

### Scaled probabilities are not exact

A cell at scale S truncates at every multiply (the scale is divided back out) and every normalise. The error
is one unit of the scale per cell per step, not only at the end, and across a chain it compounds: a
row-stochastic 3x3 at scale 1000 stepped 200 times lost 29% of the state's mass to truncation before `step`
was made to give the lost units back (largest remainders). `step` now keeps the total exact; each cell still
carries its per-step unit. The exact alternative is a ratio cell: numerator and
denominator both JNumbers, exact through any chain, with one truncation at output when a decimal is asked
for. Denominators grow, and the plan can size that. Ratios are the recommended probability cell when they are
built; the scale stays as an output form and as the fast option.

### Logarithms

No log has an exact integer value, so entropy and the information measures cannot be "all accurate" as
points. They can be exact as intervals: a scaled log is an integer log in a base near 1 (scale S in base b is
base b^(1/S)), which is how probability work has been done in integers since Napier's tables (radius 10^7),
Turing's decibans, decibels and cents, and integer log-probability decoders. In the log domain multiplying
probabilities is adding integers, which is exact; the error moves to conversion and to the log-of-sum step
that normalising needs. Base 3 comes free: the whole part of log₃ x is the trit length of x minus one, so only
the fraction is computed, to a stated number of trits with a known bound, and returned as an interval.

### The engines

- Plausibility: neutral counts in T (`N = T - S - C`), so neutral is not the ghost. "Status missing means
  assumed" is a silent default upstream of the mass vector; when the status table becomes a matrix, the absence
  policy replaces it. The paper's selector test (how unevenly a clue falls across hypotheses) is a per-column
  statistic the current engine does not have; it would be one more calculation.
- Probability Engine: the prior weight k = 8 is a pseudo-count, which is where a `0...n` nudge tally would go.

### Kept out of the number

Shapes (nonoid, cuboid and the like) belong to the map layer as traversals; discrepancy and occupancy tests
are calculations on the matrix. Neither belongs in JNumber: a number never knows what matrix or tree it is
in, and `jnumber.js` stands alone - the dependency runs one way.

## Trees: a matrix with pointers constrained, for probability analysis

A tree and a matrix are the same structure: a tree is a matrix whose rows are nodes `[value, count, left,
right]` and whose pointer cells (left, right) are constrained to index other rows, -1 for none.
A tree is `new JMatrix().pointers('tree')`, or `new JMatrix(objMachine).pointers('tree')` with a machine for
`verify()`; values go in with `add()`. Every matrix member is
there - `shape()` is `[nodes, 4]`, `cell([1, 0])` is node 1's value, `walk('column', { column: 1 })` is the
counts, `proof()` includes the order and the totals - and the tree members below are on it as well, guarded by
the constraint (`read` on a plain matrix throws). Values go in one at a time; the tree is built by the data and
read at any resolution afterwards. Not an exact match to a named structure: it is related to a counting binary
search tree (the store), a single-linkage dendrogram (one of its reads) and a context tree with back-off
(another), and it is kept as its own thing so that either the known forms or this one can be used as suits.

The one placement rule, left-loaded: a value equal to a node raises that node's count; otherwise it lands in
the gap between its two neighbours and becomes a child of the nearer one - under the left neighbour's right
branch or the right neighbour's left branch - and when equidistant it takes the left neighbour's right branch.
Whatever that branch held moves under the new node, so the in-order walk stays sorted. That is what stops it
being a number line and makes it a tree: every value has a parent.

Nothing is stored but values, counts and branches. No weight is kept anywhere; every weight is a read -
count over total, count over gap, counts rolled up to a cut, recency - computed when asked, exact, from the
same tree. Change the read and the same data is a different model with nothing retrained.

What depends on arrival order and what does not: the first value is the root and the branch shape records
arrival; the walk (values with counts), the gaps and every read made from them - level, bucket, dendrogram,
density, probability, entropy, next - are the same for any arrival order. The tests check this.

```js
var objTree = new JMatrix().pointers('tree').add(10).add(30).add(12).add(28).add(12).add(30).add(30);
objTree.toString();                       // 10:1 12:2 28:1 30:3
objTree.read('level', { n: 1 });          // [[10, 12, 3], [28, 30, 4]]: cut at the largest gap
objTree.read('probability', { from: 12, to: 28 });   // [3, 7, 0, 0]: an exact fraction, no failed observations
objTree.read('entropy', { scale: 1000000 });         // 1277034: H in nats, round(H * 10^6), through the exact log
```

Reads, entries of `objTree.reads`, each `fn(objParameters_a)` on its tree, called by `read(name, parameters,
fn)` (the callback, if given, may replace the result); a new read is an assignment on that tree:

| Read | Parameters | Gives |
|---|---|---|
| `walk` | | rows `[value, count]` in order |
| `gaps` | | the differences between consecutive distinct values |
| `level` | `{ n }` | the groups after cutting the n largest gaps (equal gaps: leftmost first): rows `[from, to, count]`, counts rolled up; fewer gaps than n gives every value alone - the level asked for, or the deepest the data reaches, whichever is lower |
| `bucket` | `{ width }` | the values grouped by an increment: `(k-1)·width < v <= k·width`, a boundary value to the bucket on its left; rows `[lower, upper, count]`. Tenths, hundredths, thousandths of the scale are this read with that width |
| `dendrogram` | | single-linkage hierarchy: one row per merge `[left group, right group, height, population]`, groups 0..n-1 the values in order, n onwards the merges; smallest gaps first, leftmost on ties. Derived from the gaps, not the branch shape, because heights along a branch need not be monotone |
| `density` | | rows `[value, count, span2]`, span2 the gap to the left plus the gap to the right (an edge counts its one gap twice); count / (span2 / 2) is the density as an exact fraction |
| `probability` | `{ from, to }` | `[count in range, total, poison, ghost]`: count / total is the lower bound of the probability, (count + poison + ghost) / total the upper; the truth is in between when observations failed |
| `entropy` | `{ scale, guard }` | round(H · scale) over the known values, H in nats, every log exact at scale · 10^guard, rounded once; the unknown share is `marks()` beside it, not folded in as one more outcome |
| `grid` | `{ widths: [wx, wy] }` | a tree of `[x, y]` tuples cut on both axes: rows `[x lower, y lower, count]` - a heat map at the increments chosen, left-loaded on both axes |
| `recency` | | rows `[value, count, last arrival ordinal]` |
| `next` | `{ context: [...] }` | for tuples: the outcomes seen after the context as rows `[value, count]`, a failed or half-failed outcome among them as `#` or `#'`, with `intDepth` on the result; an unseen context backs off by dropping its oldest element until something matches; a context may hold a mark (`[1, '#']`: what followed an unknown) |

Tuples: `add([v1, ..., vk, outcome])` puts v1 in this tree and the rest in the node's own tree of what
follows, so a context tree is the same object. Feed a stream by adding each window of k values and the value
after it; then `next` is the distribution of the following value given the last k - an order-k prediction as
exact fractions, with back-off falling out of the level clamp - and `under([...])` is the subtree itself.
There are no weights: the data is the model, a new value is one descent, and the prediction can be pointed at.

Poison and ghost: a `#` or `#'` added is an observation that failed or half-failed, and it keeps its position
- a node beside the order with a count and its own tree of what follows - and stays in every total, because
an unknown outcome is still part of the probability. `add([1, '#', 7, 8])` is "caught, face unread, landed
at (7, 8)": the landing goes in under the mark, `next { context: [1] }` shows `#` among the faces with its
count, `under([1, '#'])` is where the unread faces landed. The order reads (gaps, level, bucket, dendrogram,
density, recency) see real values only, since a mark has no place on the line. A value that is neither a
number nor a mark throws.

Seeding: a prior is counts. Four faces assumed equal is a tree with 1, 2, 3, 4 added once each; a strong belief is more of
each; from then on real observations are indistinguishable from seed and outweigh it in time. Keep the seed in
a second tree to read how much of a result is prior.

The knucklebones capture, one tuple per throw `[caught, face, x, y]`: `probability { from: 1, to: 1 }` on the
root is the catch rate, `next { context: [1] }` the face given a catch, `under([1, face]).read('grid', ...)`
the landings on the hand at any cell size - the same throws read at three resolutions, nothing re-thrown.

Also on a tree: `add(v)`, `total()` (values added, marks included; `count()` is the matrix's cell count),
`nodes()` (distinct real values), `marks()` (the two counts), `depth()`, `parents()` (the branch shape, for
looking at what the rule built), `inOrder()` (the real nodes in order), `node(v)` (a node, the mark nodes for
`'#'` and `"#'"`), `under([...])`, `ancestors(v)`.

## TODO

Everything on the earlier list of common base operations is built (JNumber: lcm, pow, root, log, factorial,
binomial, primorial, modInverse, isSquare, isPowerOf, the digit and trit counts, divmod, functions.random, jacobi,
isProbablePrime; the sets and calculations listed above). What remains is the design work, and each is a
decision before it is code:

- ratio cells: a cell holding an exact fraction, which would make `inverse` a true inverse, `normalise` exact
  and the Probability Engine's cells fractions without a scale; the open question is whether a ratio is a
  JNumber mode or a second value kind
- the infinite tier: the reciprocal of `0...1`; `x / 0...1` throws until it exists
- logarithms as scaled intervals (the exact `log` in `functions` is a point value at a scale; the interval
  form carries the rounding as a pair)
- `primeIndex` and `nthPrime` as a traversal rather than JNumber methods
- the mask semantics of a map read as a matrix, written down (trees, maps and matrices are now one class;
  the `pointers` constraint is the first of what could be several)
- proofs: the symbol node in the plan tree and the rewrite rules (`commute`, `associate`, `distribute`,
  `cancel`, `induction`) as machine operations, which is the search half of proving; and axioms for the
  calculations that declare none, so `proof(name, ...)` has fewer `assume` lines
- trees: `grid` past two axes; a read that returns the dendrogram cut at a height rather than a count of cuts
- JControl: fewer JNumber instances per step (the constructor is the cost; the sudoku solver is 8.4M steps at
  about 7.7 us each)
- factorisation past trial division (Pollard rho would be the honest next step, still exact, still able to
  say "not found")
- Knuth D normalisation in division: deliberately not adopted; the three-limb window is tighter

## How the arithmetic runs

The block is storage. All arithmetic is on the FPU: a 12-trit window of the block (3 bytes, a limb) is read
out as a double, worked on, and packed back. 12 trits (values -265720..265720) is the window size at which
every intermediate stays under 2^53 and so exact: a limb sum with carry, a limb product (7.1e10), and a
multiply column holding 100,000 products before a carry pass.

- add/subtract: limb at a time with a carry, no workspace
- multiply: schoolbook on limbs below 32768 bytes an operand; above that the number-theoretic transform
  described in the next section
- divide: limb at a time; each quotient limb is estimated on the FPU from the three leading limbs of the
  remainder and divisor, subtracted out, and the final remainder settled to `0 <= r < |b|`
- `toString()`: repeated division by 10^9 on limbs; `value('...')` is the reverse

Packing is table-driven per byte: 4 trits (values -40..40) to a byte code and back.

## Speed (this machine, Node 22)

| digits | parse string | square | `toString()` | divide square by n |
|---|---|---|---|---|
| 2,000 | 9 ms | 3 ms | 9 ms | 8 ms |
| 10,000 | 55 ms | 9 ms | 95 ms | 49 ms |
| 50,000 | 1.1 s | 89 ms | 2.2 s | 1.1 s |
| 300,000 | 85 s | 0.9 s (NTT) | 80 s | |
| 1,150,000 | | 7.9 s (NTT, two primes) | | |

Multiply is n log n. The decimal conversions and divide are still n^2: at a million digits the multiply
takes seconds and the conversion to decimal takes a quarter of an hour. So large values are kept and
combined in their trit blocks and only converted when something has to be read. A divide-and-conquer
decimal conversion is the next step if that is needed.

## The NTT multiply: construction

A multiply is a convolution of digit sequences. The schoolbook does it directly (every digit of a against
every digit of b, n^2 products). A transform does it in n log n: transform both sequences, multiply the
transforms pointwise, transform back. The usual transform is the FFT over complex floats, which brings
rounding error and a size ceiling. This library uses the number-theoretic transform (NTT) instead: the
same butterfly, but over the integers modulo a prime, so every value is an integer and the convolution is
exact. There are no floats anywhere in it; the doubles hold integers under 2^53.

### The coefficients

One coefficient per byte of the block: 4 trits, a value in -40..40. No limb assembly is needed, the bytes
are read straight out of the block through the unpack table. Negative values are fine: a residue mod p
stands for a whole class, and -3 is simply stored as p - 3.

### The primes

An NTT of length N needs a prime p with N dividing p - 1, and an element of order N (a power of a primitive
root). The two used are

- p1 = 2013265921 = 15 x 2^26 + 1, primitive root 31
- p2 = 1811939329 = 27 x 2^26 + 1, primitive root 13

so transforms up to 2^26 exist for both. A product of two residues under 2^31 would pass 2^53, so a
residue multiply is done in halves: `(a * bh mod p) * 65536 + a * bl`, with every intermediate under 2^48.

### How many primes

A convolution coefficient is a sum of products of coefficients: at most min(nA, nB) x 40 x 40 in magnitude,
so the bound is 1600 x min(nA, nB). The transform gives each coefficient modulo p, which pins it down only
if the true value is inside the symmetric range -(p-1)/2 .. (p-1)/2. One prime covers that up to about
566,000 bytes an operand (2.26 million trits). Beyond that the convolution is done modulo both primes and
the coefficient is rebuilt by the Chinese remainder theorem.

### Symmetric residues and the sign

Residues are usually written 0 .. p-1. Here the output residue is taken symmetric, -(p-1)/2 .. (p-1)/2,
because the coefficients are signed. With one prime, that symmetric residue is the coefficient. With two,

    c = r1 + p1 * t,  where  t = (r2 - r1) * p1^-1  mod p2, taken symmetric

Since |c| is far below p1 x p2, t is small (under 128 for anything this library can hold), and p1 x t is
exact in a double. The sign of the product falls out of the arithmetic: balanced digits carry it, no
separate sign handling exists.

### Carry and pack

The coefficients are then carried in base 81 (`carry = round(sum / 81)`, nearest, so the digit stays in
-40..40) and each digit packed to its byte through the pack table. The carry step is the only place the
coefficients are turned back into trits.

### Pieces

A transform is capped at 2^24 coefficients (128 MB of doubles). Longer operands are cut into pieces of 2^23
bytes and every pair of pieces is convolved and added into the coefficient array at its offset. Work grows
with the number of piece pairs; a gigabyte operand is 128 pieces.

### Worked example

a = 7 and b = -5. In balanced ternary 7 = 9 - 3 + 1, trits (1, -1, 1); -5 = -9 + 3 + 1, trits (-1, 1, 1).
Each is one byte of the block, so each is one coefficient: a = 7, b = -5. Convolution length 1, N = 1: the
transform is the identity and the pointwise product is 7 x (-5) = -35, held mod p1 as p1 - 35. Symmetric
residue: -35. Carry in base 81: sum = -35, carry = round(-35 / 81) = 0, digit = -35, packed as the byte for
-35, which is the trits (-1, -1, 0, 1) = -27 - 9 + 1. Result block: one byte, value -35. No float anywhere.

With longer operands the same happens coefficient by coefficient, the transform only being the fast way
to form all the sums of products at once.

## Files

- `jnumber.js` - JNumber, `g_objJNumberForm`, the pack tables and the sieve; stands alone
- `jnumber.min.js` - Closure output of the same
- `jmatrix.js`, `jmatrix.min.js` - JMatrix (see its section); needs `jnumber.js` loaded first
- `jcontrol.js`, `jcontrol.min.js` - JControl (see its section); needs `jnumber.js` and `jmatrix.js` loaded first
- `tools/jnumbertest/` - regression tests (see its README)
- `tools/sudoku/` - the sudoku solver control vector and its node runner (see its README)
- `demo/` - the demo index and `demo/jmaths/`, the demo page (below)
- `_resources/tools/` - `jsl.default.conf` and `jsl-runme.bat` (JavaScript Lint over every JS file here),
  `obfuscateminify-runme.bat` (obfuscate + Closure + copyright header into the `.min.js` files), the jars and
  `jsl.exe` they call, `copyright.txt`; `_resources/ai/codingstandards.txt` is the coding standard the code is held to

The globals are the three constructors (`JNumber`, `JMatrix`, `JControl`) and constant data
(`g_objJNumberForm`, the pack tables, the sieve and its limit). There are no factories, no registries and no
helper functions at file level, and no module plumbing: calculations, traversals, sets, reads, functions,
axioms and operations are objects on each instance, extended by assigning to them; the machine a value
verifies on is given to its constructor.

## Demo (demo/)

`demo/index.html` is the demo index; `demo/jmaths/jmathsDemo.html` runs the three libraries in the browser,
one section per capability, each with the usual way set against the JMaths way and live controls. Tables are
the CyborgDesigner List Renderer and long outputs its Text Editor; copies of both (`listRenderer.js`,
`textEditor.js`, their stylesheets and `3p/`) sit in the folder, with copies of the three libraries and
`sudoku.js`, so the folder runs on its own from a plain web server. The page makes one JControl at load and
gives it to the numbers and matrices it creates, so every `verify()` on the page runs there. `jmathsDemo.js` is the page's behaviour,
bound to `ge-` classes only; `jmathsDemo.css` holds every style. Every input the page limits says so: the range
in the label, the value used written back into the input, and a note saying what was cut and why.

The copies in `demo/jmaths/` are copies: after a change to a library at the root, copy it there again.

`demo/mlkem/mlkem.html` is the ML-KEM demonstration: the ring arithmetic of ML-KEM (FIPS 203) done as integer
multiplication on JNumber. Every polynomial, vector and matrix is packed into one number (a coefficient per
22-trit slot, 511 slots per polynomial block, a stride per vector index and per matrix row), so a matrix times a
vector is one multiply and adding noise is one add: key generation, encryption and decryption are nine arithmetic
operations, with packing and unpacking (the fold modulo x^256 + 1 and the reduction modulo 3329 are done as the
slots are read) counted separately. A schoolbook run checks every coefficient of t, u, v and w. It is the
arithmetic, not the standard: no SHAKE, no compression, no NTT domain, randomness from `Math.random()`. The
folder holds its own copy of `jnumber.js` and jQuery under `3p/`; `mlkem.js` binds to `ge-` classes only and
`mlkem.css` holds every style.

## Lint

Linted with JSHint (`esversion: 5, curly, eqeqeq, plusplus, undef, unused`) and the Closure compiler at
`--warning_level VERBOSE`: 0 errors, 0 warnings. `_resources/tools/jsl-runme.bat` runs JavaScript Lint over
the same files with `jsl.default.conf`.
