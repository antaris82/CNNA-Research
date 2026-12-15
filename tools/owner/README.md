# Owner replay of Mathlib comparison candidates

Purpose: a build of comparison (Mathlib) candidates that is independent of Dot's environment, run by the owner on his own machine. Claude cannot build Mathlib in its sandbox; this script is the agreed replacement.

```
git pull --ff-only
bash tools/owner/replay_comparison.sh              # all entries of comparison_queue.tsv
bash tools/owner/replay_comparison.sh CL-86 CL-87  # selected change IDs
git add knowledge/owner_replays && git commit -m "Owner replay of comparison candidates" && git push
```

Per candidate (`comparison_queue.tsv`: change ID, candidate directory, exact candidate_ready digest, optional fourth column with comma-separated dependency change IDs):

1. `candidate_graph.py` (read-only): recomputes the MANIFEST.json sha256 against the queued digest and every file hash; derives the module order and the non-candidate imports. A candidate that imports modules of another candidate (CL-19 imports `OmegaRealCarrier` of CL-86, CL-23a imports `OmegaEdgeCStarCore` of CL-23) names that candidate in column four; its directory and digest are taken from its own queue row, its manifest is checked the same way, its modules are compiled first in the same temp dir, and only the replayed candidate's own modules enter the axiom dump.
2. `lake build <imports>` in `CONTINUUM_RESEARCH/MATHLIB_BRIDGE` (targeted; the Mathlib cache is fetched first with `lake exe cache get` if no Mathlib oleans exist).
3. Isolated `lean -R <tmp> -o` of each candidate module in a temporary directory (the repository is not modified).
4. Axiom dump of every non-internal constant of the candidate modules via `Lean.collectAxioms` (independent of the candidate's own probe file).
5. Verdict PASS only if: manifest ok, all builds exit 0, dump exit 0, and only `propext`, `Classical.choice`, `Quot.sound` occur.

Output: `knowledge/owner_replays/<change>/<claim>/replay.log`, `axioms.tsv`, `RESULT.json` (`actor: owner`). The reviewer (Claude) cites these as independent host evidence in its candidate review. No full build, no `lake check`, no export.

Tested by Claude in native mode (`BRIDGE_DIR` = repository root) on CL-91/CL-92 (PASS), a nested module layout (`CL89/*.lean` style, PASS), a wrong digest (FAIL before build) and a `sorry` probe (FAIL, `sorryAx` reported). The Mathlib path itself is untested in Claude's sandbox.
