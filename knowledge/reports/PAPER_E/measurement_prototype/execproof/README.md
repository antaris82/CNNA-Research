# An executable contact trace for Paper E

This directory implements the ideal, zero-balance, unit-threshold protocol used
in Figure 1. Its binary evaluator is proved against the existing Lean definitions
for **every** block. The driver prints the six comparison bits, with
no lookup table, floating-point arithmetic, random draw or forced choice of arm.
Run the demo to recover the blank block and all twenty subsequent marks.

## Decimal arguments

[NativeDecimal.lean](NativeDecimal.lean) and [DriverArguments.lean](DriverArguments.lean) implement both argument parsers. [DecimalSpec.lean](DecimalSpec.lean) proves their character-level specifications. The [external comparison and replay](../../parser_reference/README.md) cover the standard parser and both isolated executable entry points. The seven original computational modules are unchanged.

## Reproduce

Use Lean 4.35.0. Run the package replay for a clean dependency build. The
following direct commands assume that `LEAN_PATH` already contains the
matching project and study objects, in particular `UniformGain.olean`, `Contacts.olean` and
`Phase3_0261/CL288NativeBinaryPhaseCounter.olean`. Start in this directory.

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
modules="NativeDecimal DriverArguments DecimalSpec BinaryDigits BinaryOrder BinaryPort BinaryRun BinaryTrace BinaryGates BinaryGain"
for name in $modules; do
  lean -j2 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
leanchecker --verbose $modules
lean -DwarningAsError=true --run io/Demo.lean > trace.csv
cmp trace.csv io/sample.csv
python3 io/check_contacts.py trace.csv
lean -DwarningAsError=true --run io/Demo.lean 64 > longer.csv
python3 io/check_contacts.py longer.csv
lean -DwarningAsError=true --run io/Gain.lean 20 202
lean -DwarningAsError=true --run io/Gain.lean 20 203
```

The optional argument to `Demo.lean` is the number of blocks starting at zero. The interpreter
is intended for short traces. Operand widths increase with the index. The
long-horizon lag tests elsewhere in the paper have their own implementation.

The six CSV bits give a mark at any time within the block, at the early
contact and at the late contact for A, followed by the same three for B. A is
`false` and B is `true` in the arm argument. The initial block has six zero
bits. Blocks 1 and 2 give late B, blocks 3 and 4 early A. The 21-row file has
eight early and twelve late marks. The following code is sufficient inside a
Lean file with the same import path.

```lean
import BinaryTrace
open CNNA.PaperEExact
#eval earlyBit (advance (advance (advance start))) false
#eval lateBit (advance start) true
```

Both expressions return `true`. The calls run the same transition as the CSV
driver. The driver uses Lean's `Nat` for row labels and loop control, as well as
`String` and `IO`. These operations are outside the mathematical modules. The
printer and the Lean compiler are outside the kernel proof of the bit equations.

## What runs and what is proved

Let the integer triple $(x,y,h)$ initially be $(1,0,1)$, with the second
physical coordinate represented in units of $\sqrt7$. The binary computation
iterates
\[
  (x',y',h')=(-3x-7y,\ x-3y,\ 4h),\qquad D=2h^2 .
\]
Thus $x/h,y/h$ are the two rational coefficients in `phaseOrbit`. An integer
pair $(a,b)$ denotes $a+b\sqrt7$. The two incident numerators are
$W_A=(h^2,2xy)$ and $W_B=(h^2,-2xy)$. Each arm starts with numerator $R=0$
and computes, using its own current balance and incident numerator,
\[
 f=[R+W\ge D],\qquad
 e=[337R+81W\ge337D],\qquad
 \ell=f\land\neg e,\qquad
 R'=16(R+W-fD).
\]
Here $D'=16D$. The early fraction $81/337$ follows from the existing
`splitQ_exact`. A bit is an output of the stipulated threshold comparison.
Independent evaluations do not imply statistically independent preparations.
Two equally prepared, zero-balance registers under identical stationary
half-inputs are a different experiment.

Every key theorem below is in `CNNA.PaperEExact`, with no Mathlib bridge.

| Module | Proof obligation |
|---|---|
| `BinaryDigits` | Little-endian lists of bits decode into `QStar`, with correct increment, addition, multiplication and comparison, including high zero padding. |
| `BinaryOrder` | Signed values are differences of two bit lists. `nzq_ok` proves the sign comparison for $a+b\sqrt7$ in `TreeR QStar`. Squaring is used only after signs decide its direction. |
| `BinaryPort` | `turn_good` refines `phaseStep`, and `input_ok` gives the scaled values of the two existing `feed` functions. |
| `BinaryRun` | `machine_valid` proves both balances equal $D$ times the exact existing `run` remainders for every block. `meet_ok` proves the threshold branch and subtraction, including equality. |
| `BinaryTrace` | `full_bit` identifies the total bit with `fires p ideal i n` for every base node. `early_one` and `late_one` identify the other bits with unit outputs of `Substep.first` and `Substep.second`, including block zero. `accept_bit` covers all contact masks. |
| `BinaryGates` | `visible_ideal` gives the existing `VisibleGate` on the initial and current Ω journey. `coincidence_ok` identifies masked pairs at arbitrary indices with `GateLedger.signals`, before background. `launch_window` transfers the result to all sufficiently refined long-window launches on each fixed finite horizon. |
| `BinaryGain` | `certified_iff` proves a finite exact test equivalent to `Spaced ideal (kappa g) n`. The normalized integer gain satisfies `kappa g * price = ofQ (val g)`. |

The decoder and the real-valued propositions are used to prove correctness.
The runtime path executes binary list operations. It never has to normalize a
large project rational, compute an arbitrary completed real, compare arbitrary
real numbers or search for the launch refinement. The finite-launch statement
has order $\forall n\ \exists K\ \forall j\ge K$ under the original
`LongWindow` hypothesis. No uniform or computed modulus is supplied here.

## Gain certificate for the active detector

`io/Gain.lean` takes the **last block index** $n$ and a nonnegative integer $g$.
It tests the native sufficient condition `Spaced` for the rational parameter
$K=g/(2\,\texttt{qGain})$. Here `price` is the project's positive
$2\,\texttt{qGain}$. For every block through $n$, on both arms and both
contacts, the condition includes
\[
  1\le K\,\mathrm{price}\,\rho=g\rho,
\]
where $\rho$ is the normalized balance **after** any subtraction at that
contact. The executable recomputes all four balances per block. Its proof
uses the existing `finite_gain` theorem only to recover the gain-independent
ledger specification. `margin_ok` supplies the new numerical inequalities
in both directions by exact binary arithmetic.

The driver returned `false` at $(20,202)$ and `true` at $(20,203)$ and
$(20,6000)$. For block zero alone it returned `false` at $(0,8)$ and `true`
at $(0,9)$. The first pair brackets the least admissible integer $g$ for this
sufficient condition through block 20, since all the residuals are positive.
The independent checker also computes the ceiling of each reciprocal by
quadratic conjugation and locates the first binding contact at B early in
block 19. Passing certifies the branch separation used by the active model.
Failing does not prove that the detector misses a mark. No uniform gain for
arbitrarily long runs is inferred. The decimal argument parsing and the
reported finite tests are outside the kernel proof of `certified_iff`.

## Cross-check and scope

`io/check_contacts.py` is an independent arithmetic check, outside the Lean
proof. It evolves both unscaled amplitudes starting from $(1,-1)$, squares
them, keeps cumulative inputs without resetting and obtains integer parts at
contact boundaries using Python's integer square root. Negative nonzero
multiples of $\sqrt7$ require the additional downward unit. Consecutive
differences check the six output bits without the binary evaluator's residual
recursion. A 21-block run and a 64-block run matched every bit. Flipping the
first total bit made the checker reject the file. The 21-block trace also
matches the twenty arm and contact marks in Figure 1.

The standalone seven-module replay found 353 declarations, including 157
theorem constants. The only reported axioms were `propext` and `Quot.sound`,
and `leanchecker` replayed all seven modules. Generated declarations may be
attributed differently when the import set changes. No trust in the Python
checker or the printed CSV enters the Lean theorems.

These calculations implement a particular response protocol. They supply
neither a derivation of the threshold from the bare dynamics nor an empirical
identification of a bit with a detector avalanche. A record theorem may use
`early_one` and `late_one` under its own detector hypotheses. Such a theorem
does not by itself calibrate a laboratory click, a herald or a detection time.
