# Two contacts and finite transfer products

Read Cascade.md for the argument. Base commit 0d2d9cdd1ca2232fe937e3f43d9839397dd0055a includes the four earlier evidence files. TransferCheck.lean is Claude's unchanged dependency from a4c3f5f7cba9c7a432bec9233e4a7318a246cfd8, evidence/claude/joint-geometry-contact-review, SHA256 4047590317593b40a2560a4c612204d455aa4635f50b1b20aa9f47d747dd3ac6.

## Proof map

* Cascade.lean proves transferBinding, twice, oriented, composition, reciprocalZero, exactRatio and transient. The last theorem uses the reduced feedback circuit.
* Propagation.lean proves inverse, crosses, ports, lossless, routed, inverted, binding, measured, sameDrive and cold. The binding theorem connects the physical route in this model to the reduced circuit for either sign.
* Series.lean gives the finite matrix action and the strict inequality in positive. The quotient and normalized Lorentz interpretation in the note follow analytically from the polynomial statements.

## Reproduction

Use Lean 4.35.0 with the repository's native dependencies built, including Phase3_0175.GenesisExteriorOutlet. Run from the repository root in Bash.

```bash
set -eu
root=$PWD
work=$(mktemp -d)
cp evidence/chatgpt/{autonomous-phase/AutoPhase,lab-exchange/Lab,lab-locality/Geometry,contact-lorentz/Contact}.lean "$work/"
cp evidence/chatgpt/contact-cascade/{*.lean,controls.py} "$work/"
export LEAN_PATH="$root/.lake/build/lib/lean:$work"
cd "$work"
for i in AutoPhase Lab Geometry Contact TransferCheck Cascade Propagation Series
do
    lean -DwarningAsError=true -o "$i.olean" "$i.lean"
done
lean AuditSeries.lean
lean --run ReplaySeries.lean
python3 controls.py
```

Local verification used cached native dependencies and fresh target compilation. The three new modules contain 40, 38 and 4 theorems respectively. Of 118 new named axiom profiles, 4 are free, 2 use propext alone, 16 use Quot.sound alone and 96 use both. The audit also prints 20 profiles from TransferCheck.

Kernel replay returned 136/136, 90/90 and 52/54 declarations respectively, plus 64/67 for TransferCheck. The only omissions allowed by the script are five individually named partial compiler helpers for chain, parameters, finiteRange, gainOf and steps. Removing the first-coordinate reversal from orient caused the oriented proof to fail. The exact rational controls passed 306 stationary cases, 3672 transient round trips and 1024 length-five products. They check reduced coordinates only.
