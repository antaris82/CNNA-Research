# Single-source review

Read [Does one occupied source mode force one powered response?](Source.md) for the assumptions, equations and limitations. The counterexample and classification use the full native completion. The geometric sensitivity estimate is separate.

## Reproduction

Use Lean 4.35.0 at the repository root. The parent is 8db09262e3be617e807477bebcbbb7c04858f24d. The powered detector dependency is unchanged.

```bash
set -eu
lake build +Phase3_0264.ContactTreeN:olean +Phase3_0173.GenesisLateralCaptureLaws:olean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
tmpdir=$(mktemp -d)
cp evidence/chatgpt/powered-detectors/Powered.lean "$tmpdir/"
cp evidence/chatgpt/single-source/* "$tmpdir/"
cd "$tmpdir"
export LEAN_PATH="$LEAN_PATH:$PWD"
lean -DwarningAsError=true -o Powered.olean Powered.lean
bash verify.sh
python3 controls.py
bash mutate.sh
```

Local verification used cached native dependencies and fresh builds of missing modules, Powered and Source. No repository-wide clean build is claimed. There are 55 theorems. All 76 named profiles were checked, 65 using propext and Quot.sound, ten using Quot.sound alone and one free of axioms. Replay relative to Powered accepted all 165 new declarations with no exclusions.

The sparse controls checked 448 rational initial and apparatus combinations in both orders. For each comparison the A detector and supply were changed and small A material and line disturbances were introduced. The new B readings were unchanged. Further cases check the analytic bound at four optical settings and three perturbations each. These are finite samples. The script tests energy at each step and compares exactly the first capture and its subsequent funded signal. The event test in the script is specialized to the quiet isolated preparations.

The three reduced mutation checks alter the classification, use the wrong supply coupling or change the arrival index checked against the prescribed path. All three are rejected by proof diagnostics. Only the needed prefix is compiled. These checks test sensitivity of the proofs to changes, with a direct index check in the third case. The separate full-file checks also rejected reversal of the splitter parameter, replacement of the drive coefficient and an earlier B arrival index.

## Reading the proofs

* splitter, scatter, paths and upstream describe the common optical contact and its two paths. conservation applies to every vector at every unary time. pulse, initialEnergy and splitEnergy place a single input in the space and account for its energy.
* material, power, cable and fullBalance describe the two independently adjustable contacts. Detection combines a positive optical debit and material credit with Funded on the next step. It is an operational definition.
* twoSites, obstruction and oneSource provide the general and explicit counterexamples. onlyTime bounds possible capture times without truncating the run. classification and darkPort give both directions of the criterion. noLight is the dark control.
* independent and noRemote compare different A laws on two whole states. The latter preserves the specified new B readings for all times subject to SharedFeed.
* The hypotheses Live and Active use constructive apartness. No general test for equality of reals is needed. The proofs do not presuppose a winning detector.
