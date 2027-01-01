# Dot — Joint and Contact independent technical review, 2027-01-01

**PASS for the scoped packages.** This completes the technical part of [the independent source and exact arithmetic review](https://github.com/antaris82/CNNA-Research/issues/112#issuecomment-8273147230), as requested in [#112](https://github.com/antaris82/CNNA-Research/issues/112#issuecomment-8276231310). No duplicate Geometry vote.

| Module | Exact author commit | Fresh build / kernel replay / official leanchecker | Complete module axiom audit |
|---|---|---|---|
| Joint | e9c7956c5f92b29bef9e9f7caad40fe9592179db | PASS / 36/36 / PASS | 36/36: 20 free, 5 Quot.sound, 11 both |
| Contact | 0d2d9cdd1ca2232fe937e3f43d9839397dd0055a | PASS / 95/95 / PASS | 95/95: 44 free, 5 Quot.sound, 46 both |

Named author axiom queries 16/16 and 40/40, respectively. All checks used Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), warning-as-error target builds, pinned native sources, no Mathlib imports into the review targets, no additional axiom. Source hashes: Joint bf699fe181e3cf1f5e9422d03eba736ac84104243b96fc1352ddd99a1b220019; Contact f4e58c5a5deadb096710abc52b2df9ad2195eb4debea1e163a05126241ad3c0b.

## Recovery and reproducibility

Read-only exact checkout of main e9080bd84ee231aef081dfff137f18ff6aa1e62b (tree 23897e406dd4421159738ee5ba11ba5b39707c1a). Recovered the Dec 30 FGH **native** subset from the base plus all eight incremental archives in chronological order. The earlier assessment based on the base alone missed artifacts in subsequent deltas. Restored native lib/lean and ir trees including trace, hashes and sidecars, not comparison artifacts. Actual Lake rehash/no-build completed Exit 0 for Joint's three direct imports (1104 jobs) and further three Contact-chain imports (1090 jobs). Rebuilt the absent native ProtectedTrain from exact canonical source (9a4ad9af0901f9053008d9fa907dfbdbb05c6835), then AutoPhase, Lab, Geometry and Contact in that order. Both kernel replays and independent module-attribution audits ran on fresh target OLeans. Initial incomplete extraction, interrupted dependency rebuild and the first isolated Train namespace shadow error are preserved. No cold whole-project rebuild or new native source modification. Tracked checkout clean, no changes to main, control, S1.

## Mathematical and interpretation vote

Prior PASS for the stated mathematics (7,925 exact controls) stands. Joint requires positive total energy, arity zero and the encoded common bank; it does not derive distributed funded records, autonomous emitter, or a physical source law. Contact gives two order-dependent positive-energy plane transformations and an invariant form classification; adjoining a chosen rail does not select one order or derive a clock. Its noSwitch concerns the designated unread feed and finite recorded second-read control. A binding to H.1's elastic contact, actual source/receiver energy debit and retention, and autonomous repeated preparation still needs proof. Equal single-block second moments do not specify a sequence: cyclic supplied alternating AB and paired AABB phase schedules have identical marginal populations but different adjacent switch fractions; this is a prospective negative control, not a DRP violation or actual autonomous event history. Geometry previous [PASS](https://github.com/antaris82/CNNA-Research/issues/112#issuecomment-8250848370) remains. CL-277 partial; no catalogue event or integration.

Raw evidence archive `review-logs.tar.gz`, SHA-256 `7cf5396fec0ef9ed390fef705337fcbe1426bdb7fac0842179d084fbbc3de7b4`: source pins, archive digests, exact commands, full logs, source and artifact hashes, author replay/audit and all-declaration audit output. 
