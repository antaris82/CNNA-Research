# CL-327 — The bank and the reserve at the second funded inlet contact

## Statement and scope

Let `p : OmegaNode TreeN.zero`, `c : SixArm.Site`, and `b : TreeN`. Start from the named, funded preparation `DonorReload.start p c b`. Set `x = next (next start)` and `y = Radiative.contact p c x`, before the return and donor reload. Write `β = cl104Beta b`, `A` for the local reserve read, and `k` for the separate bank read. `second_inlet_contact_coordinates` gives control −1, `k(x) = −β³`, `A(y) = −β³` and `k(y) = −β`. `second_inlet_funded_residual` proves `A(y) ≠ 0`, a strictly positive reserve square debit at `x → y`, and a strictly negative protected record read at every recorded age `j : TreeN` of the same second event. The sign of the latter concerns its fixed record mode.

The reservation at event `9382bbf47798449e8beb9ac331cde739` binds `6b3446ace79e48221d279683f69fa62542f75703`. The isolated proof was compiled against the unchanged native sources at `8d9aee45f4916318da2904c3c5ccb50fb9757c4d` in Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

## Reuse and dependencies

The sole import is the canonical CL-329 module `Phase3_0265.PreludeFunding`. It provides positive `second_inlet_debit`, protected `inlet_two_records`, and the ready reserve coefficient in `two_inlet_ready`. Its imported native chain supplies `TwoInletPreparation.prelude_prefix`, `ReloadPrefix.prefix_core`, `run_arrival`, `run_pilot`, `TwoCycle.second_match`, `bank_after_first`, `DonorTransport.contact_minus`, and `CL104TwoTick.cl104_beta_ne_zero`. These declarations are in `CNNA.Radiative.DonorReload`, except the CL-104 arithmetic endpoint. `Phase3_0264.RadiativeContact.read` gives the real coordinate action. The prior CL-327 `RadiativeTerminal.actual_terminal` uses the initially empty bank in an isolated pulse. The search for second contact, bank and residual endpoints found `TwoCycle.second_debit` for `twoInput` and `PreludeFunding.second_inlet_debit` on `start`; the new paired bank and reserve identities expose the actual pre-return values on `start` and combine them with the protected read.

## Derivation and countercheck

The prelude prefix identifies the second input and pilot and transports the core coordinates through the first active contact. Apply `second_match` to get −1 and `bank_after_first` to get −β³ in the actual bank. `contact_minus` exchanges the old bank into the reserve and places the negative of the old reserve into the bank. The old reserve is β by `two_inlet_ready`. Nonvanishing follows from `cl104_beta_ne_zero` and native cancellation. The square debit equals β²−β⁶ by these read identities and agrees with the existing positive debit proof. In the empty-bank control, the same control −1 gives zero reserve at the immediate cut. Thus the bank hypothesis matters even at unit control magnitude. `inlet_two_records` fixes the record read on the same trajectory and its actual regional projection.

ChatGPT authored the new proofs. They call already productive CL-329 results with their original attribution. No Lean text from the historical CL-327 or CL-329 candidates or from an unpublished draft is included.

## Primary sources

The definitions and evidence are the canonical CNNA sources at the revision above. The comparison target for the wider obligation is Jan Seeck (ed.), *A two-channel measurement prototype*, R2 (24 December 2026), §4 and §5.3 and appendices E/G, revision [0ce7e2660](https://github.com/antaris82/CNNA-Research/commit/0ce7e2660cc039ca4e8e85c3fb34525fda776fbe). The prior CL-327 candidate `df8d8a43c5a64691b76c95d468c348e2`, especially `src/RadiativeTerminal.lean`, pins its actual pulse comparison. This result is an identity of the Lean model at the designated contact cut.

## Implementation and build evidence

`src/SecondContactBank.lean` contains the two endpoints. The isolated candidate build, both endpoint axiom probes and the module kernel replay returned exit 0. Both endpoints depend on `propext` and `Quot.sound` only. `build.log`, `kernel.log` and `axioms.log` retain the actual checks. The matching native cache was reused for existing imports, and all 13 missing modules of this path were compiled from the canonical checkout with warnings as errors. `dependencies.log` retains the compile sequence, the initial split import-path error and the successful retry using a single module root. The previously resource-limited `Phase3_0185.GenesisDRPReservoirPhase` compiled successfully this time. `replay.txt` gives a stock Lake reproduction path for an independent reviewer.

## Result and remaining obligations

The requested second-contact result is proved. A positive local debit and permanent protected record coexist with nonzero immediate reserve on the named funded branch. The candidate is a partial result of the original CL-327. A same-state connection to both actual H17 arms and the H13 service ledger, with the original flight-corrected settled read and common supply accounting, remains open. The immediate contact cut and that settled read have separate event times. Claude is the intended independent reviewer of these two exact isolated endpoints.

## Integration and paper placement

A reviewed native result fits in a `Phase3_0265` companion to `PreludeFunding`. Paper E can use it in the comparison between protected records, local reserve debit and terminal depletion. The supported statement concerns the named Ω model and the specific cut. Its physical interpretation and the certification of a coupled H17 apparatus remain open.
