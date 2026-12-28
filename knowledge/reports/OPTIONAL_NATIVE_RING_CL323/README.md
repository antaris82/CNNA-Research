# Optional native ring certificate tooling (CL-323)

This directory is an **isolated developer tool**, not a registered CNNA native
library and not a production macro-adoption decision. The three Lean files
are exactly the independently accepted CL-323 candidate source bodies:

- `NativeRingMacro.lean`: optional proof-producing front-end to the already
  integrated kernel-checked CL-27 certificate.
- `RingExamples.lean`: positive examples.
- `RingStress.lean`: prefix/valuation extension and larger controls.

The macro and its elaboration helpers are not imported by the production
libraries. The existing certificate-only production restriction and the
explicit certificate proofs in CL-320 remain unchanged. The tool constructs
checked proof terms; no completeness, termination or efficiency claim for
arbitrary expressions is made.

## Reproduce the isolated tool

Use the repository's pinned Lean 4.35.0 from the repository root. Build the
already registered certificate target, then translate the optional files
into a new temporary directory. Do not edit the project lakefile or exporter
and do not add the optional directory to a production library.

    lake --wfail build Phase3_0212.NativeRingCertificate
    out="$(mktemp -d)"
    src="knowledge/reports/OPTIONAL_NATIVE_RING_CL323"
    stock="$(pwd)/.lake/build/lib/lean"
    export LEAN_PATH="$out:$stock"
    lean -DwarningAsError=true -o "$out/NativeRingMacro.olean" "$src/NativeRingMacro.lean"
    lean -DwarningAsError=true -o "$out/RingExamples.olean" "$src/RingExamples.lean"
    lean -DwarningAsError=true -o "$out/RingStress.olean" "$src/RingStress.lean"
    leanchecker -v NativeRingMacro
    leanchecker -v RingExamples
    leanchecker -v RingStress

The precise accepted evidence, proof authorship and source pins are in
`candidates/CL-323/579b74784d3e46f28b3b123cf1c7d870/`; the manifest SHA-256
is `903c38f6a1d944f20543e8004399f5844a507aab61e29f1060f745dd8dd66a75`.
The original isolated and later exact-source replays are distinct from the
production gate. No global kernel export row or paper release is asserted.
