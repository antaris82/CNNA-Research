# Joint occupations on Ω

See [Joint.md](Joint.md) for the mathematical argument, counterexamples and scope. The parent revision is 1f8e980af7e0161a985d9ba4268fe44e89b67559. This is a separate comparison model. It does not change the earlier statement about energy on each optical rail.

## Reproduction

Use Lean 4.35.0 from the repository root.

```bash
set -eu
lake build +Phase3_0264.ContactTreeN:olean +Phase3_0173.GenesisLateralCaptureLaws:olean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
tmpdir=$(mktemp -d)
cp evidence/chatgpt/powered-detectors/Powered.lean "$tmpdir/"
cp evidence/chatgpt/single-source/Source.lean "$tmpdir/"
cp evidence/chatgpt/joint-occupations/* "$tmpdir/"
cd "$tmpdir"
export LEAN_PATH="$LEAN_PATH:$PWD"
lean -DwarningAsError=true -o Powered.olean Powered.lean
lean -DwarningAsError=true -o Source.olean Source.lean
bash verify.sh
python3 checks.py
bash mutate.sh
```

Local checks used cached native dependencies and fresh builds of missing dependencies and the three files above. No clean full repository build is claimed. Joint has 46 theorems. Of 87 named axiom profiles, 48 use propext and Quot.sound, 24 only Quot.sound, three only propext and twelve neither. Kernel replay relative to Source accepted 191/191 declarations with no exclusions. Three prefix mutations failed in the intended proofs. They change an exchange into a creation, omit one spectator configuration and try to apply the single-input conclusion to two inputs.

The exact rational calculation uses a four-bit representation and implicit elimination. It checks 216 triples of parameters, including general incident tables, reversibility, all grade weights, local order, B marginals, two inputs and recombination. It also checks 1,728 repeated single-input steps, and the earlier material and line offsets. No frequency samples are used.

## Proof map

* diag, cross, project and pairing establish orthonormality, observed update and ambient pairing preservation.
* stable, conserved, invariant, components and completeLabel establish sector preservation and connectivity by allowed edges. The grade counts the chosen occupations. It is not the earlier unbounded mode index.
* selfAdjoint, projection, jointZero and jointTwo concern an actual four-direction orthogonal projector. falseDouble gives a pairing-preserving counterexample outside the quiet class.
* signals, weight, coexist and exactlyStored distinguish total transfer from a selected alternative. The last theorem is an equality in the full energy completion.
* localVacuum and noJoint cover arbitrary quiet slice maps on the observed table for one passage. These are conditional statements about support.
* interferes, commute, remote, transfer and feedback establish the inverse optical check, the single-step Gram matrix identity and its repeated-passage limitation.

The earlier local bound was checked against QuantumCheck.lean at 6ec4c582006218921621c2812ff48602588f873a, which was rebuilt separately with warnings treated as errors. It is not an import of Joint. The earlier threshold discussion requires equal uptake to infer identical decisions at equal incident energies. A common threshold alone does not ensure full absorption. The fixed reflection in GenesisJointComposition is not a nonlinear selector. Here the actual native ambient rotations are used directly.
