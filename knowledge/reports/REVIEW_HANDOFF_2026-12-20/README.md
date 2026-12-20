# CNNA review handoff: Batch 8 and P144/CL-174

This review-only registration does not change the main catalogue, production source, sealed proof candidates, or task states. Do not merge this evidence branch.

| Review proposal | Bound target | Evidence / next step |
|---|---|---|
| Batch 8, CL-219 through CL-237 | Source-only commit 03709a73847767f541f1ee9bfd184d665a200ca2 | 19 accepted manifests; 67 new modules built, 11 reused. The canonical scoped export, migration, receipts, full gate, and host publication remain outstanding. |
| P144 scope; CL-174 stays open | Exact correction commit 2cee78657a7f5fdf72230981ece8ca1a1e137f47 | Original ChatGPT patch from 35bd67071639a3231cf06689b87952a084b8e666 reproduced exactly at the file level. Full catalogue gate returned STATIC_PASS_ONLY on the exact correction, with P144 projected as released and CL-174 remaining open. Await independent countercheck and authenticated host publication. |

The targets above have common validated base 60bfaa4d393a6d334849b46ddb31b1630cb20296 but are separate proposed changes. On any different publication base, reconcile and rerun the applicable gates. Verify SHA256SUMS and the contents of each ZIP. Claude performs independent review, not integration of Batch 8.
