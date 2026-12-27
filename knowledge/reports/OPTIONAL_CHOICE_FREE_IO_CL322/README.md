# Optional choice-free command-line reproduction (CL-322)

This is the isolated Paper E R2 §8.8 IO layer, not a registered production
library, a detector event law, or a new numerical representation in CNNA.
The five independently accepted target source bodies and six remaining
technical support bodies preserve the pinned K9 revision. Only the two
stock import redirects (Contacts and UniformGain) change.

The two command-line entrypoints both define global main. They must be
translated, kernel-checked, audited and run in separate import environments.
The standard-parser CompareDecimal comparison is not part of this package.
The technical Nat, UInt8, String and CLI encodings are confined to the
accepted IO boundary. No Lakefile, production exporter or audit rule change.

After the canonical native prerequisites have actually been published,
reproduce with pinned Lean 4.35.0 from the repository root:

    lake --wfail build Phase3_0261.CL288NativeBinaryPhaseCounter Phase3_0270.Contacts Phase3_0271.UniformGain
    src="$(pwd)/knowledge/reports/OPTIONAL_CHOICE_FREE_IO_CL322"
    out="$(mktemp -d)"
    stock="$(pwd)/.lake/build/lib/lean"
    export LEAN_PATH="$out:$stock"
    cd "$src"
    for m in BinaryDigits NativeDecimal BinaryOrder DriverArguments BinaryPort DecimalSpec BinaryRun BinaryTrace BinaryGain Demo Gain; do
        lean -j1 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" || exit 1
    done
    leanchecker --verbose BinaryDigits NativeDecimal BinaryOrder DriverArguments BinaryPort DecimalSpec BinaryRun BinaryTrace BinaryGain
    leanchecker --verbose Demo
    leanchecker --verbose Gain
    lean --run Demo.lean 21
    lean --run Demo.lean 6_4
    lean --run Gain.lean 20 202
    lean --run Gain.lean 20 203
    lean --run Gain.lean 0 8
    lean --run Gain.lean 0 9

Use the original accepted candidate's separate parser/driver endpoint probes
and all-constant axiom audit in fresh environments. Invalid CLI examples must
fail, and the original independent runtime fixture must agree with the
native trace and the gain boundary. A result is not claimed until actual
targeted build, kernel replay, axioms and runtime results have been recorded
against the final canonical source and receipt.

Original candidate: candidates/CL-322/24e544d01ad64d81ac904e1f00ac1d20
Manifest SHA-256: afcbd14258a83eadc4eaeb2dbebd398f39e1ee651fcb2094fdd6449f54538522.
See the exact source mapping and final host evidence. These files are not
registered or imported by the native production graph. The optional ring
macro in CL-323 remains an independent isolated certificate front-end.
