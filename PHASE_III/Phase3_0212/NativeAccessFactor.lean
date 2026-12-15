import Phase3_0118.RegionalAccess
-- CL-96 (claim 9591ad5e697e478da99aeb9227709428): accepted candidate NativeAccessFactor.lean, body verbatim.

/-!
# CL-96 (Paper E, EW-L1): native locality as an order of exact access

On the actual named Haar energy completion `H p` with the actual reminimization projections
`P p a`, `P p r` (anchor reads) and native zero `Z p`:

* `ff_loc_anchor_read_factor_iff`: an arbitrary decoder (any function, not necessarily linear or
  continuous) with `P a = f ∘ P r` exists iff `OmegaHaarAnchorLE a r`; the canonical decoder is
  `P a` itself (nested-down identity).
* `ff_loc_anchor_read_factor_iff_kill`: the same condition is equivalent to the existing
  exterior-kill criterion `p3acc_exterior_kill_iff`.
* `ff_loc_coarsened_read_factor`: any coarsening `read = g ∘ P r` from which `P a` can be recovered
  forces `OmegaHaarAnchorLE a r`.
* `ff_loc_two_reads_no_inverse`: for any two anchors, the joint snapshot `(P a x, P r x)` has no
  global left inverse on `H p` (common nonzero exterior vector).

Scope: native operational inclusion of exact reads only. No physical region or spacetime
identification, no all-history or all-dynamics inaccessibility claim.
Adopted from ChatGPT's staged draft `NativeAccessDraft.lean` (PR #13); the forward direction now
reuses `p3acc_exterior_kill_iff` instead of re-deriving it from the witness.
-/

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

/-- A read decoder forces the exterior-kill property. -/
private theorem ff_loc_factor_kill (p : N) (a r : OmegaHaarAnchorIndex)
    (h : ∃ f : H p → H p, ∀ x, P p a x = f (P p r x)) :
    ∀ x : H p, P p r x = Z p → P p a x = Z p := by
  obtain ⟨f, hf⟩ := h
  intro x hx
  have h0 := hf (Z p)
  rw [omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_reminimize_zero] at h0
  rw [hf x, hx, ← h0]

theorem ff_loc_anchor_read_factor_iff (p : N) (a r : OmegaHaarAnchorIndex) :
    (∃ f : H p → H p, ∀ x, P p a x = f (P p r x)) ↔ OmegaHaarAnchorLE a r := by
  constructor
  · intro h
    exact (p3acc_exterior_kill_iff p a r).mp (ff_loc_factor_kill p a r h)
  · intro h
    exact ⟨P p a, fun x => (omegaHaarCompletion_reminimize_nested_down p a r h x).symm⟩

theorem ff_loc_anchor_read_factor_iff_kill (p : N) (a r : OmegaHaarAnchorIndex) :
    (∃ f : H p → H p, ∀ x, P p a x = f (P p r x)) ↔
      (∀ x : H p, P p r x = Z p → P p a x = Z p) :=
  ⟨ff_loc_factor_kill p a r,
    fun h => (ff_loc_anchor_read_factor_iff p a r).mpr ((p3acc_exterior_kill_iff p a r).mp h)⟩

theorem ff_loc_coarsened_read_factor (p : N) (a r : OmegaHaarAnchorIndex)
    {Y : Type} (read : H p → Y) (g : H p → Y)
    (hg : ∀ x, read x = g (P p r x))
    (f : Y → H p) (hf : ∀ x, P p a x = f (read x)) :
    OmegaHaarAnchorLE a r :=
  (ff_loc_anchor_read_factor_iff p a r).mp
    ⟨fun z => f (g z), fun x => (hf x).trans (congrArg f (hg x))⟩

theorem ff_loc_two_reads_no_inverse (p : N) (a r : OmegaHaarAnchorIndex) :
    ¬ ∃ f : H p × H p → H p, ∀ x, f (P p a x, P p r x) = x := by
  intro h
  obtain ⟨f, hf⟩ := h
  obtain ⟨x, ha, hr, hx⟩ := p3acc_common_exterior p a r
  have h0 := hf (Z p)
  rw [omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_reminimize_zero] at h0
  have h1 := hf x
  rw [ha, hr] at h1
  exact hx (h1.symm.trans h0)

end LocalStar.Rootless
