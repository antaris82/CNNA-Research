# Native distributed contact on the named Ω carrier

**Status:** unsealed ChatGPT research, not independently accepted, integrated, or released. No catalogue or task events are submitted here. Source base: `c56a57cb2c7340ded29bef8c3f899813a51c3967` (canonical main read 21 December 2026). Source: `ContactTreeN.lean`; theorem namespace `CNNA.ContactTreeN`. It extends ChatGPT's prior `knowledge/reports/PAPER_H/autonomous_collision/src/Contact.lean` and the existing native port in `knowledge/reports/PAPER_H/relational_motion/src/`. All substantive derivations here belong to ChatGPT; no other actor's proof is represented as independently verified.

## Construction and hypotheses

Reuse the six-arm named Ω energy frame (`SixArm`), native integer addresses (`TreeCellCoordinates`), native shift and finite-window orbit (`OmegaCellTreeN`), and the native scalar rotor (`JointStep`). A site is still the specified `Site` of `SixArm`; this is not a site derived from all of Ω. The amplitude field is `TreeR QStar`; the scalar product is `omegaHaarCompletion_pair`. All lattice addresses and time/window counts in the new source are `TreeZ` and `TreeN`, respectively; finite layers are explicit `List TreeZ`, used only for structural recursion, not for casting to built-in numbers.

For arbitrary center `a : TreeZ`, two directional reads at `a` fix the strength `k = R(a)L(a)`. Rotate the two right tags at `a+1,a+2` and the two left tags at the same indices through the unit coordinate

`((1-k²)/(1+k²), 2k/(1+k²))`.

This realizes a state-dependent reversible map. The control is not changed by its own rotation, so the inverse reconstructs the coefficient from the output without a supplied collision time. The rational parameter denominator is proved positive; the norm identity is proved with the project's checked polynomial normalization. For a finite list `L` of centers `3*i`, the tag subspaces are disjoint between distinct centers and no tag is a control coordinate. `hits` performs all selected local contacts; `step` then makes three free native lattice steps. A `Nodup` assumption is needed for exactly one rotation at each listed center, not for energy preservation, inversion, or preservation of control reads.

For an arbitrary initial Ω state `x` and native horizon `n`, if `absN(3*j)+3*n ≤ₚ w` (where the native radius uses `TreeZ.absN`), then

`cell(run(w,L,x,n),3*j) = (R_x(3*(j-n)), L_x(3*(j+n)))`.

Consequently the center strength at that time is exactly the product of those two initial incoming reads, independently of every contact coefficient and of the other components of the initial state. This is a finite-window causal cone theorem, not an infinite-time convergence theorem.

## Theorem groups (49 public statements)

- Rotor and denominator: `q_sq`, `recip_spec`, `turn_unit`, `turn_zero`, `turn_one`.
- Native distinct tags/orthogonal frames: `next_ne_next2`, `center_ne_next`, `two_ne_zero`, `center_ne_next2`, `rframe`, `lframe`, `fixed_right`, `fixed_left`.
- Single contact: `mix_pair`, `unmix_mix`, `mix_unmix`, `mix_off`, `read_r`, `read_l`, `strength_mix`, `strength_unmix`, `hit_inverse`, `quiet`, `single`, `direction_balance`, `hit_energy`, `hit_off`.
- Distributed contact: `stride_ne_next`, `stride_ne_next2`, `hits_inverse`, `hits_energy`, `hits_control`, `hits_quiet`, `stride_injective`, `hit_other1`, `hit_other2`, `hits_off`, `hits_on`, `hits_direction`.
- Autonomous repeated step and exact causal reads: `fly_inverse`, `step_inverse`, `step_energy`, `run_energy`, `run_add`, `shift_read`, `stride_prev`, `stride_next`, `run_control`, `trigger`.

Negative controls formalized: if either incoming control factor vanishes, `single` gives the identity; if all active controls vanish, `hits_quiet` gives the identity; `turn_zero` and `turn_one` give the identity and quarter-turn reference respectively. `hits_off` fixes the reads of all tags at a nonlisted center; `hits_direction` proves separate directional tag energies do not exchange in this gate. Therefore this construction cannot itself be a donor-to-target energy transfer law; its marked outputs need not form persistent localized bodies. The designed residue grid, three-step block, selection of centers, contact amplitude function and marker identification are inputs, not derived from rootless Ω alone. Even if the grid layer is supplied by the existing native `window`, a global update or carrier-selected grid does not follow. No restoration theorem for arbitrary packet shapes after separation is asserted beyond the native read cone and the stated tag balances.

## Proof-obligation binding

- CL-291: reuses, rather than replaces, the existing native `OmegaCellTreeN` indexing and finite window update. No claim to resolve the outstanding dynamical or physical parts of CL-291.
- CL-295: supplies the native replacement of this earlier contact's built-in labels and counters, exact reversible control-product contact, a finite family of spatially distributed triggers with native center separation, direction balances, and exact finite-cone arbitrary input read. The derivation/selection of the grid and the protected localization of a body remain unresolved.
- CL-297: the single-carrier native addressed step and two-sided control read are available as building blocks. The actual *product* carrier, both relative parity sectors, boundary reflection for packets, asymptotic scattering, delay/tail bounds, and physical composition have not been proved here.

## Replay and provenance

Lean 4.35.0, x86_64-unknown-linux-gnu, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` Release. The source checkout `stoss/verified` was exactly `c56a57cb2c7340ded29bef8c3f899813a51c3967`. Existing registered project `.olean` files were reused from `stoss/live` at `eb7fea2672abdc191ae76f7333fd23ca7dedfbed`; `git diff --name-only eb7fea2672abdc191ae76f7333fd23ca7dedfbed c56a57cb2c7340ded29bef8c3f899813a51c3967 -- '*.lean' lakefile.toml lean-toolchain` produced no file changes. The five draft modules were rebuilt from source in an isolated output directory. Commands (where `lean`/`leanchecker` refer to the pinned binary directory and `BUILT` to the existing registered build directory):

```sh
export LEAN_PATH="$PWD:$BUILT"
for mod in SixArm JointStep TreeCellCoordinates OmegaCellTreeN ContactTreeN; do
    lean -DwarningAsError=true -j2 -o "$mod.olean" "$mod.lean" || exit 1
    leanchecker -v "$mod" || exit 1
done
lean Audit.lean
```

The audit lists all 49 public theorem endpoints. `#print axioms`: 9 without axioms, 4 only `Quot.sound`, 36 `propext, Quot.sound`; no classical axioms. Source scan `grep -nE '\b(Nat|Int|native_decide|Classical|sorry|admit|axiom)\b' ContactTreeN.lean` returned no matches. Source hashes (SHA256):

| Source | SHA256 |
|---|---|
| `ContactTreeN.lean` | `bb0c9713c26aac4a6dae25242e2d90f264ecefc751e2450def55813770dd10dc` |
| `SixArm.lean` | `e3745a7fd37970271abe2e6060eb92babebfc4e8ff61e06c47dc1416b1d93154` |
| `JointStep.lean` | `5f2ca46c3ae99d4585f6c1f3659a7db2957c1616e5cbecce32f3b3d4887d09c1` |
| `TreeCellCoordinates.lean` | `d9e79e0996c542c7181c6c98912cbf52ae9059a1ec059f9063bb0b5dcea69149` |
| `OmegaCellTreeN.lean` | `d5a157658ec018a5e129b81a94224fa8829cc1aa5fc9078e8b05759885fbf9b1` |
| Original comparison `Contact.lean` | `9c804408c03cdcce71aebb5f2d19ce77b8d9396362d56740d846b7d0b7725150` |

Evidence files `replay.txt`, `Audit.lean`, `axioms.txt`, `leanchecker.txt`. Only the compiled draft modules and endpoint replay are asserted; no full `lake build`, global export, native module registration, independent verification, empirical interpretation or closure is claimed. This work needs an actual eligible reservation and scoped task adoption under the regular queue; the unsealed study itself is not a candidate receipt.
