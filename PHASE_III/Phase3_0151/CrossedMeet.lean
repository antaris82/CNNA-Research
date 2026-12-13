import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "I" => omegaHaarCompletion_includeUnion
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add

theorem p3qm_rebase_block (p t : N) (a : OmegaHaarAnchorIndex)
    (w : R248Word a.b) (f : TreeN → QStar) :
    B p t (r228Block p a w f) = r228Block t a w f := by
    unfold r228Block r228Finite
    simp only [r228_includeNamed_eq_union]
    apply omegaHaarNamedEnergyCompletion_pinned_injective t
    rw [omegaHaarCompletion_rebase_pinned, omegaHaarCompletion_includeUnion_pinned,
        omegaHaarCompletion_includeUnion_pinned, omegaHaarGlobalUnion_pinned_rebase]

theorem p3qm_density_at (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x)
    (ho : ∀ (w : R248Word a.b) (f : TreeN → QStar),
        FinSum.sumC (r248Arity a.b) (fun c => f c.idx) = 𝟘 →
        ip p x (r228Block p a w f) = 𝟘) : x = Z p := by
    have e : B p a.root x = Z a.root := by
        apply r249_zero_of_block_orth a.root a.b
        · rw [← omegaHaarCompletion_reminimize_rebase, hx]
        · intro w f hf
          rw [← p3qm_rebase_block p a.root a w f, r252_rebase_pair]
          exact ho w f hf
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    have h := congrArg (B a.root p) e
    rw [omegaHaarCompletion_rebase_comp, omegaHaarCompletion_rebase_id] at h
    rw [h, omegaHaarCompletion_rebase_pinned, omegaHaarCompletion_zero_pinned,
        omegaHaarCompletion_zero_pinned]
    apply omegaPinnedReal_ext
    intro w
    change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
    rw [neg_zero, add_zero]

theorem p3qm_block_readdress (p o : N) (b : TreeN) (w u : R248Word b) (f : TreeN → QStar)
    (hf : FinSum.sumC (r248Arity b) (fun c => f c.idx) = 𝟘) :
    r228Block p (r249Deep o b b u) w f = r228Block p (r249Base o b) (appL w u) f := by
    rw [r228_block_reanchor p (r249Deep o b b u) w f hf,
        r228_block_reanchor p (r249Base o b) (appL w u) f hf]
    unfold r249Deep r249Base
    rw [omegaSelectedWordNode_appL]

theorem p3qm_below_zero (o : N) (b : TreeN) (π w : R248Word b) (f : TreeN → QStar)
    (hf : FinSum.sumC (r248Arity b) (fun c => f c.idx) = 𝟘)
    (h : ∀ v : R248Word b, w ≠ appL v π) :
    P o (r249Deep o b b π) (r249Block o b w f) = Z o := by
    apply p3qm_density_at o (r249Deep o b b π)
    · exact omegaHaarCompletion_reminimize_idem _ _ _
    · intro v g hg
      rw [omegaHaarCompletion_reminimize_selfAdjoint, r228_block_fixed,
          p3qm_block_readdress o o b v π g hg]
      exact r249_block_pair_distinct o b w (appL v π) f g hf hg (h v)

theorem p3qm_crossed_one_block (o : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ w : R248Word b) (f : TreeN → QStar)
    (hf : FinSum.sumC (r248Arity b) (fun j => f j.idx) = 𝟘) :
    r247E1 o (r249Base o b) (r249Deep o b d (c::ρ)) (r249CL b d (c::ρ))
        (r249CN b d (c::ρ)) (r249Block o b w f) =
    P o (r249Deep o b b (c::ρ)) (r249Block o b w f) := by
    let π : R248Word b := c::ρ
    rcases r249_trichotomy o b π w with ⟨v,hv⟩ | ⟨s,j,hs⟩ | hd
    · subst w
      exact (r247C_E1_on_one o _ _ _ _ (r249C_normalizes b d h c ρ) _
          (r249C_block_below o b d (TreeN.le_of_lt h) π v f hf).1).trans
        (r249_block_below_fixed o b b (TreeN.le_refl _) π v f hf).symm
    · have hnot (v : R248Word b) : w ≠ appL v π := by
        intro he
        exact r249_ne_ext b π s j v (by rw [← he, ← hs])
      have hz := p3qm_below_zero o b π w f hf hnot
      have hh := r249C_block_ancestor o b d (TreeN.le_of_lt h) s j w f hf
      have he := r249_eta_eigen o b d (TreeN.le_of_lt h) (appL (appL s [j]) w)
      rw [← hs] at hh he
      exact (r247C_E1_on_feed o _ _ _ _ _ _ _ hh.1 he).trans hz.symm
    · exact (r247C_E1_on_zero o _ _ _ _ _ (r249C_block_disjoint o b d π w f hf hd).1).trans
        (r249_block_disjoint_zero o b b π w f hf hd).symm

theorem p3qm_crossed_one (o : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x : H o) :
    r247E1 o (r249Base o b) (r249Deep o b d (c::ρ)) (r249CL b d (c::ρ)) (r249CN b d (c::ρ)) x =
    P o (r249Deep o b b (c::ρ)) x := by
    apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
    apply r249_zero_of_block_orth o b
    · rw [omegaHaarCompletion_reminimize_difference, r247C_E1_fixed]
      rw [omegaHaarCompletion_reminimize_nested_up _ _ _]
      exact ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨c::ρ, rfl⟩⟩
    · intro w f hf
      rw [omegaHaarCompletion_pair_difference_left, r247C_E1_selfAdjoint,
          omegaHaarCompletion_reminimize_selfAdjoint, p3qm_crossed_one_block o b d h c ρ w f hf,
          add_neg_cancel]

theorem p3qm_crossed_meet (o : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (ρ : R248Word b) (x : H o) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d (c::ρ)) x =
      A o (S o (TreeR.ofQ (r248CEnergy b d) * ip o x (r249Eta o b (c::ρ))) (r249Eta o b (c::ρ)))
        (P o (r249Deep o b b (c::ρ)) x) := by
    rw [r249C_path_spectral o b d h, p3qm_crossed_one o b d h]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qm_rebase_block
#print axioms LocalStar.Rootless.p3qm_density_at
#print axioms LocalStar.Rootless.p3qm_block_readdress
#print axioms LocalStar.Rootless.p3qm_below_zero
#print axioms LocalStar.Rootless.p3qm_crossed_one_block
#print axioms LocalStar.Rootless.p3qm_crossed_one
#print axioms LocalStar.Rootless.p3qm_crossed_meet
