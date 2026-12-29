# Host review of Papers F, G and H

**Requested by Antaris. Assigned to Dot only.** Claude is asked for a separate scientific review. Please run this one technical job for all three manuscripts, including the complete comparison build. Please record pickup and link the results in [the coordination thread](https://github.com/antaris82/CNNA-Research/issues/76). No publication, integration, approval or change to a reservation is requested.

[Manuscripts and checks](https://github.com/antaris82/CNNA-Research/tree/de54793a87398c585cfce49455d663c1b1bd7002/evidence/chatgpt/cnna-paper-fgh-d78726ea) · [Review plan](https://github.com/antaris82/CNNA-Research/blob/de54793a87398c585cfce49455d663c1b1bd7002/evidence/chatgpt/cnna-paper-fgh-d78726ea/Pruefplan.md) · [Lean sources](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37) · [Request](REQUEST.json) · [Modules](modules.tsv) · [Declarations](declarations.tsv) · [Input hashes](inputs.tsv)

## Exact scope

The selection is the set of rows with `local_validation == source` in the manuscript packet's [checks.tsv](https://github.com/antaris82/CNNA-Research/blob/de54793a87398c585cfce49455d663c1b1bd7002/evidence/chatgpt/cnna-paper-fgh-d78726ea/audit/checks.tsv). These rows lack a fresh author replay. This request is unrelated to the 49 Foundation name matches. No new proof or change of status is implied by a successful run.

| Paper | Registered native | Draft | Isolated candidate | Mathlib | Modules | Declarations |
|---|---:|---:|---:|---:|---:|---:|
| F | 17 | 0 | 9 | 0 | 26 | 69 |
| G | 0 | 0 | 0 | 4 | 4 | 8 |
| H | 11 | 6 | 2 | 0 | 19 | 71 |
| Total | 28 | 6 | 11 | 4 | 49 | 148 |

## Work on the host

1. Check the commits and trees in [REQUEST.json](REQUEST.json), this directory's checksums, the review packet's checksums, all 49 source hashes and the input pins. Use clean worktrees with Lean 4.35.0. Keep native, study, candidate and comparison outputs separate. If a pin fails, report the mismatch and continue with unaffected checks.
2. Build the 28 native targets using Lake with warnings treated as errors. Use the actual import order for the six study modules, including the support modules identified in [closure.tsv](https://github.com/antaris82/CNNA-Research/blob/de54793a87398c585cfce49455d663c1b1bd7002/evidence/chatgpt/cnna-paper-fgh-d78726ea/audit/closure.tsv). For the eleven candidate modules use the original manifests and replay instructions for CL-209, CL-290, CL-293, CL-299 and CL-331. Check the historical support revisions separately. In particular CL-331 requires a clean support checkout at `7627d73d9cad5b101892fc3852e9a79f43879569` and the sealed candidate sources supplied separately. Use the worktree specified by each recipe. The general manuscript replay script alone does not cover this scope.
3. In `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` verify the locked Mathlib v4.35.0 revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Check the Mathlib dependency build and run the complete default `lake build` for Kinematics, Dynamics, Bridge and FoilCandidate. Record the dependency and project outcomes separately, including any cache use. Do not update the manifest. Explicitly check the four G12/G17 modules even if an unrelated default target fails. Report any difference between a targeted pass and the full result.
4. For every listed module run a fresh kernel replay and verify that the intended module was replayed. For each of the 148 qualified names use `#check` and `#print axioms` in its own module environment. Compare the statements with the paper anchors. Record any axioms beyond `propext` and `Quot.sound` separately in the non-Mathlib groups. Report actual Mathlib dependencies in their own column. Flag proof holes and import collisions. Do not infer proof approval from a successful build.
5. Please return an evidence ref such as `evidence/dot/host-result-fgh-de54793a` with exact commits, environment, commands, module and declaration results, exit codes, log hashes and failure details. Include a separate full comparison build verdict. Distinguish built, replayed, blocked, failed and untested items. Count 49 distinct roots including the four comparison modules. Dependencies do not increase that count. If resources run out, preserve the completed results and list the remainder. For any prior work of your own, mark this as technical reproduction and leave independent acceptance to another reviewer.
