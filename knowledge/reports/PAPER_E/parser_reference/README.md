# Decimal input for the Paper E executables

Unsealed technical comparison by ChatGPT for Lean 4.35.0, based on [Review 16](https://github.com/antaris82/CNNA-Research/commit/ddfb9de1801d4f095ef21cb7529acf0bd4a009a7). The [prototype](../measurement_prototype/README.md) contains the actual executable path. The file [CompareDecimal.lean](CompareDecimal.lean) is an external reference check. No driver or native proof imports it.

## What the proof covers

* [NativeDecimal](../measurement_prototype/execproof/NativeDecimal.lean) scans the UTF-8 bytes from left to right with a natural-number accumulator. The Boolean state says whether the preceding input was a digit. A single underscore can follow a digit, but only a digit can end a successful input. Empty strings, signs, whitespace and non-ASCII digits fail. The implementation uses no axioms.
* [DecimalSpec](../measurement_prototype/execproof/DecimalSpec.lean) validates Unicode characters first, then folds the value independently. The first byte of every multi-byte encoding is too large to encode an ASCII digit or underscore. For every character list, initial accumulator and incoming state, `bytes_spec` proves equality of the two algorithms. `ofList_spec` specializes this to a string built from any character list. `native_spec` covers every string by existence of such a list. No choice function selects a representation.
* [DriverArguments](../measurement_prototype/execproof/DriverArguments.lean) fixes the behavior for zero, one, two or more arguments. `demo_spec` and `gain_spec` cover arbitrary lists of encoded arguments, including default values, malformed strings and wrong argument counts. A zero block count still triggers the Demo usage error. Gain accepts a zero last index.
* The reference theorem `NativeDecimal.decimalUtf8_eq` proves `decimalUtf8? s = s.toNat?` for every Lean string, including failures. `demo_eq` and `gain_eq` specialize the equality to both argument parsers on all lists of strings. They concern parsing, not the operating system, output device or available memory.

## Axiom boundary

The transitive dependency of the old drivers includes `String.toNat?`, `String.Slice.toNat?`, the slice fold, the default iterator loop, `WellFounded.extrinsicFix` and `Classical.propDecidable`. There are other paths through the slice representation. This is a dependency of Lean definitions. It says nothing about a run-time operation making an arbitrary choice.

The literal reference equality names `String.toNat?` in its type. Lean's transitive axiom report therefore includes `Classical.choice` even for the statement. This external comparison is excluded from the native claim and reported in full. Each new driver imports only the argument parser and its existing binary engine. Both `main` declarations depend only on `propext`.

## Reproduction

Use the project and study objects specified by the [execution guide](../measurement_prototype/execproof/README.md) on an absolute `LEAN_PATH`. Include the dependencies of BinaryTrace and BinaryGain. From this directory run `python3 check.py`. The targeted check compiles all six changed or new modules separately in a fresh directory, replays each with `leanchecker`, checks every declaration and runs the two demonstrations. It fails on any unapproved axiom in the five native modules. The comparison allows and reports the extra dependency explicitly.

The [recorded run](replay.log) covered 81 declarations in the native modules and 20 in the external comparison, including eight with the reference dependency. It also checked 37,449 strings of length at most five over an eight-character alphabet, 12 additional cases, 19 command invocations, and all contact bits for 21 and 64 blocks. These finite checks complement the universal equalities. This targeted run reused compiled ancestors from the parent revision. It does not claim another full prototype replay.
