import Phase3_0118.RegionalAccess

namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem ff_loc_anchor_read_factor_iff (p : N) (a r : OmegaHaarAnchorIndex) :
    (∃ f : H p → H p, ∀ x, P p a x = f (P p r x)) ↔ OmegaHaarAnchorLE a r := by
    constructor
    · intro h
      obtain ⟨f,hf⟩ := h
      cases r251_anchor_le_or_not a r with
      | inl ha => exact ha
      | inr hn =>
        obtain ⟨x,ha,hr,hx⟩ := p3acc_nonlocal_witness p a r hn
        have h0 := hf (Z p)
        rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero] at h0
        have h1 := hf x
        rw [ha,hr,← h0] at h1
        exact (hx h1).elim
    · intro h
      exact ⟨P p a,fun x => (omegaHaarCompletion_reminimize_nested_down p a r h x).symm⟩

theorem ff_loc_coarsened_read_factor (p : N) (a r : OmegaHaarAnchorIndex)
    {Y : Type} (read : H p → Y) (g : H p → Y)
    (hg : ∀ x, read x = g (P p r x))
    (f : Y → H p) (hf : ∀ x, P p a x = f (read x)) :
    OmegaHaarAnchorLE a r := by
    apply (ff_loc_anchor_read_factor_iff p a r).mp
    exact ⟨fun z => f (g z),fun x => (hf x).trans (congrArg f (hg x))⟩

theorem ff_loc_two_reads_no_inverse (p : N) (a r : OmegaHaarAnchorIndex) :
    ¬ ∃ f : H p × H p → H p, ∀ x, f (P p a x,P p r x) = x := by
    intro h
    obtain ⟨f,hf⟩ := h
    obtain ⟨x,ha,hr,hx⟩ := p3acc_common_exterior p a r
    have h0 := hf (Z p)
    rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero] at h0
    have h1 := hf x
    rw [ha,hr] at h1
    exact hx (h1.symm.trans h0)

end LocalStar.Rootless
