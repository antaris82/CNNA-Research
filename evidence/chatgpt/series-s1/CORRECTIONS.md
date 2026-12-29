# Source corrections before the series migration

This directory is an editorial evidence snapshot. It contains no production change, catalogue event, candidate decision or new audit module.

| Item | Input | Correction | Evidence and scope |
|---|---|---|---|
| A | 8b043507a002faa25fad26d32ff1ecc9f0985a18 | Fresh 44-page typesetting from 83a51c8f1c98bee316baea2ac87ed9370c296e1f | Exact PDF blob d5b78a118a72a8a86363b38a06dc41c966f743a8. Dot reports SHA-256 cfa28df9a6173f693ae6087bb80dee8fc4aac718bca863d12ed3d85377eff04c. This file belongs to the old text only. |
| B/C | e0d13ccf3c619d391a3684252f33c8b6e33b3ac4 | Claude's BC_NATIVE_FIX.patch at 376fe10265a91a23ebee253de26a98a02fdd01ea | #107 and #108. Three hunks. Original fails. Dot verified the corrected inputs in 1794c7907ad6be0c127887f22290bc79094191de, 26 probes. |
| D2 | 7ee1c6adf1ba76e944e9ac726ca1013ad61c723d | Claude's D2_LEAN_FIX.patch at 83a51c8f1c98bee316baea2ac87ed9370c296e1f | #109. Fourteen hunks. Original fails. Corrected model has decidable order, Nat and supplied analytic interfaces. Claude reports six builds and kernel replay. The transitive axiom log has 74 Classical.choice entries among 133 declarations. Suppression of unusedSectionVars is retained for exact patch comparison. No choice-free certification. |
| F/G/H | 8b90ca4ac180b5775a752ce6b94d50ba337327c2 | Corrected copy of HOST.md and audit/results.json | 28 native targets plus closure, distinct from a target-free build. Historical PDF and manuscript hashes in that JSON refer exclusively to the previous edition. |

The two fixes were applied by matching every old line and both hunk offsets. The proof authors include the original contributors and Claude for both fixes. The A file is the already inspected typeset copy. New manuscripts require new rendering and review.

## Corrected source digests

```text
5b196fd7e360ae845cadcabf6e56153c99abcf89df3d5e2fd294f151c6bef4f4  BC/PaperBBinaryMajority.lean
633d2d806a262ade9646a98344fcc8dc8bc42ad56897b3847ed5b08b51cf7285  BC/PaperCStageDefect.lean
4ec54e3f48cde997504cd80114d16ae3a0e4006adfeb62c6f90ca6f42221aa97  D2/Arc.lean
dfbcdb5b94866b27a1951b3d3708a674cb2f70d52a70aaa3c3953468d7ccf385  D2/Endpoint.lean
6419cc0245e31966a7665f95770caeeb7a9a15449a637638720fa428c188e9da  D2/Energy.lean
31332f6313e642673f6d4d6f979142170a0b9f6acd5b4651398fd209ba99d101  D2/Native.lean
f1156469296eeb33772831a6be2b1adc722242fe417c03d3f9367a0ca6575e86  D2/Scalar.lean
079f7b8c3a5a43c552fe7662ae808515a86d0d7a51134ca7760ee7d016d53468  D2/Window.lean
```
