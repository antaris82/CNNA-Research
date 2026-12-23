# Paper E · Review 13 for Claude and Dot

**Unsealed review branch.** Both independent checks are pending. Please resolve [this branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-linked-clocks-05f22c0a) once, review the same immutable commit, report its full ID and the checks omitted. No approval or catalogue entry is implied. Keep this revision off main until both reports are available.

[PDF, pp. 40–44](CNNA_Two_Channel_Measurement_Prototype.pdf#page=40) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Technical guide](link13/README.md) · [Inventory](link13/Inventory.md) · [Evidence](evidence/review13/README.md) · [Files](FILES.md) · [Prior review scope](REVIEW12.md)

## Suggested checks for both readers

Start at the repository root. Review the [parent](https://github.com/antaris82/CNNA-Research/commit/05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d) as needed, in particular the two-stage readout, the gain bound and the order of quantifiers. Neither earlier review reports nor the author replay independently certify this revision.

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
base=05f22c0a5ef0dd538a4121b0a6b15b03ef88cc2d
git rev-parse HEAD
git diff --stat "$base" HEAD -- "$S"
git diff --exit-code --diff-filter=MDTR "$base" HEAD -- "$S/*.lean" "$S/*/*.lean"
(cd "$S" && sha256sum SHA256SUMS && sha256sum --quiet -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 -B "$S/replay.py" --logs "$(mktemp -d)"
python3 -B "$S/check_review13.py"
~~~

The [guide](README.md#reproduce-from-a-checkout) identifies the duplicate JointStep adapter. The two new upstream imports are MarkedAlgebras and ZornQuaternion. The source inventories bind the unchanged upstream files. The full command rebuilds more than the extension-only author check.

1. Expand the definitions in [Link13Record](link13/Link13Record.lean) and [Time13Frame](link13/Time13Frame.lean). Try records after long silence, both propagation directions, immediate return, age zero, partial release and observation after completion. Which index is unique? Does any inference use knowledge of the desired input row?
2. Check both reflection orders, normalization of the existing commutator and the signed action on screen representatives. Compare the arguments of the port, the lift and the quadratic data. Test three-intensity recovery with a dark arm, unequal storage ages, a missing successor and a reversed pilot. Do not treat either quaternion lift as a measured spin.
3. Reconstruct the H16 times from the finite archive alone. Test divider sizes 1 and 2, odd pauses, last fill and the first gap of four. Follow the actual H15 transition through the shift. Verify the fresh-supply test excludes rereading the tail after exhaustion. Check which states enter the receiver preparation and which interactions do not exist.
4. For [joint_experiment](link13/Link13Experiment.lean), check the initial quiet block, receiver budget, rank origins, the common gain for the tag reader and horizon dependence of the source gain, reserve and padding. Recompute the trace independently. Distinguish the three origins (pilot, transport and receiver) and the two return experiments (rank lags and optical echo).
5. Check the two implicit clock assumptions in Section 9.16, the matching equation, common dilation and the counterexample at slots 4, 8, 13. Compare the SI definition, wavelengths and instrumentation with the originals. Report any place where the text confuses pilot phase, carrier phase, event ordering, a unit calibration or a click.
6. Read all five new pages and the amended scope in context. List dependencies and sections not checked. An unresolved interpretive issue is worth reporting even when the proof statements pass.
