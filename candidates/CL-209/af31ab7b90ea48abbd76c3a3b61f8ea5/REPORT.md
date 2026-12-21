## Statement and scope

CL-209, claim af31ab7b90ea48abbd76c3a3b61f8ea5. Claim base d3f5424a72139dc0764b702caf77a52db88ff4fd, verified build source 4fa15645903043c2c6c48a1da8196c8db9839ecc, tree a7e56be38418ae91c2ea85816d515f47a01346e8. Pinned Lean 4.35.0. On the actual named Ω Haar energy completion write d for the metric, N for the norm, B for the signed pairing and U for an elementary-reflection word. For any index type, and any ε≥0, the uniform one-sided bound B(Ux,u_i)−B(x,v_i) ≤ N(x)ε for all i and all test states x is equivalent to d(u_i,Uv_i) ≤ ε for all i. An approximate evolution T with d(Tx,Ux) ≤ N(x)δ and N(u_i) ≤ M permits inference of d(u_i,Uv_i) ≤ ε+δM from the approximate readings. Conversely a uniform probe budget η with the same state and size bounds implies both signed read bounds N(x)(δM+η). No assumption of linearity on T.

## Reuse and dependencies

The sealed previous MovingReadBudget gives the scalar read error, exact agreement criterion and reverse-word witness, but not the positive-tolerance converse or a simultaneous two-sided transfer with approximate state motion. CommonModulus addresses a different fixed-probe scenario; CommonCompression and the whole-carrier transport work do not supply this norm-scaled converse on moving readouts. Checked CLOCKS.md for existing analytical limits and moving comparison choices. Direct imported module and relevant canonical sources pinned by support.tsv.

## Derivation and countercheck

Dot is sole author including the reused sealed MovingReadBudget proof. The reverse word applied to the probe discrepancy is an allowed test state. Its read defect is the squared discrepancy norm and its norm equals that discrepancy norm. If the norm exceeds the nonnegative budget, it is strictly positive and native strict order cancels it, contradicting the all-state bound. This proof does not require selecting a normalized vector or deciding whether a real equals zero. The direct inequality is Cauchy–Schwarz. Approximate state uncertainty adds δM by the same pairing estimate; the bound persists over arbitrary probe index types without a count factor. This concerns the pointwise uniform bound, not a sum of probe errors. A guarantee on a single prepared state cannot be used with the inverse-word witness and is not the theorem.

## Primary sources

Canonical repo definitions r86C_haarDist and r85D_energyNorm and the primitive-word isometry and inverse, plus the sealed MovingReadBudget lemmas. The mathematical implication is internal; no external physical premise or claim about primary literature is made.

## Implementation and build evidence

UniformProbeBridge.lean is unregistered and isolated. Its direct sealed predecessor's checked olean and the canonical production import caches were reused (no cold rebuild). Commands: lean -o UniformProbeBridge.olean UniformProbeBridge.lean, leanchecker -v UniformProbeBridge, and lean ScanBridge.lean (temporary audit-only file importing Lean). All declarations in the new module, including private auxiliaries, are in axioms.log. See build.log for this run, and the pinned predecessor manifest for its isolated replay.

## Result and remaining obligations

Partial. Any family of prescribed moving probes and an approximate action with an actual carrier-wide error bound satisfy the native implications above. Does not derive δ or η from refinement, select a canonical physical probe or clock, or establish boost covariance, spectral convergence, or closure of CL-209.

## Integration and paper placement

Paper H, shared clock modulus and moving-probe comparison after the signed single-read identity. This is native mathematical error control on the Response carrier, not a physical-time determination.
