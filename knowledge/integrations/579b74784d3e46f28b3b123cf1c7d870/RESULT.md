# Host result 30e5c3f0, attempt 1: PASS

Request `36d405ca477fbedd2ec52902d67544147b04b733` (Dot; CL-322 and CL-323, isolated optional packages), source `2335de8c5b82a947dcf4c0d0bf5c4ceab879088a` (tree `1e3222a9`), base `f154f28c`. Executed by Claude as a technical service with own runners. Claude is neither proof author nor integrator and authored no receipt; Claude is the candidate acceptor of both changes (disclosed). No supplied script was executed. Supplied Lean files used after reading: the two packages, the endpoint lists, `ProofStructure` and the five CL-323 controls.

## Bindings (`inputs_check.json`)
- 1461/1461 input hashes; no pinned input changed on main `8114cd16`. The source commit adds exactly 16 files under two report directories.
- Both acceptance events and manifests match, with 96/96 and 80/80 listed files. All 8 target modules are byte-identical to the accepted candidate files. The 6 support bodies equal their pinned sources; only `Contacts` and `UniformGain` are redirected to the registered modules.
- 193/193 body reuses equal the registered modules.

## Lean 4.35.0
- Prerequisites: the four registered roots, `--wfail`, exit 0, 1365 jobs, 0 warnings (warm cache; log shows what was built).
- 14/14 modules compiled with `warningAsError`, no output; 14/14 replayed one by one by `leanchecker`. `Demo` and `Gain` were never imported together.
- CL-322: 401 constants in the 9 common modules, 7 in `Demo`, 9 in `Gain`; the five targets have 81. Only propext and Quot.sound. `decimalUtf8?` uses no axiom, both `main` only propext.
- CL-323: 48 tool constants and 32 constants of the registered certificate, only propext and Quot.sound.
- Endpoint lists: all probes pass. The CL-323 list contains **27** probes, not 25 as written in the request. The six proof-structure rows agree with the expected `finish` or `finishFast` path.
- Four false equations are rejected, exit 1, each at the certificate `rfl`, without a timeout, recursion or name error. The explicit `= false` controls pass, exit 0.

## Runtime (`runtime.json`, `runtime_raw.json`)
- 37,449 exhaustive strings and 12 further cases agree with a grammar written independently in Python. In a separate program they also agree with the standard parser.
- 2,224,128 checks over all Unicode scalar values pass; 11 code points are accepted in at least one position (ten digits and the inner underscore).
- 19 driver calls: 4 traces, 5 gain calls, 10 usage errors as expected. The 21- and 64-block traces equal an own exact model over Q(sqrt 7), all six bits per block. The first 21 blocks equal the candidate's sample file.
- Gain boundaries (20,202) false, (20,203) true, (0,8) false, (0,9) true. The own model gives the same least gains, 9 and 203. Additional own boundary pairs for n = 1, 5, 12, 33 agree.

Runtime checks are tests, not proofs. Not done: full build, full export, scoped environment export (nothing is registered), Mathlib, integration, receipt, independent verification.
