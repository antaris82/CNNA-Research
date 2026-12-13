import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero

theorem ff_cross_same_arity_subanchor (o : N) (b : TreeN) (π : R248Word b) :
    OmegaHaarAnchorLE (r249Deep o b b π) (r249Base o b) :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨π,rfl⟩⟩

theorem ff_cross_same_arity_ancestor_zero (o : N) (b : TreeN)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b)
    (a : TreeN → QStar) (ha : FinSum.sumC (r248Arity b) (fun j => a j.idx) = 𝟘) :
    P o (r249Deep o b b (appL (appL s [c]) w)) (r249Block o b w a) = Z o := by
    have hz := r249C_ancestor_action_diag o b s c w a ha
    unfold omegaHaarAngle at hz
    rw [r228_block_fixed,omegaHaarCompletion_reminimize_nested_up o _ _
        (ff_cross_same_arity_subanchor o b _)] at hz
    exact hz

theorem ff_cross_project_block (o : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (π w : R248Word b) (a : TreeN → QStar)
    (ha : FinSum.sumC (r248Arity b) (fun j => a j.idx) = 𝟘) :
    P o (r249Deep o b f π) (r249Block o b w a) =
      A o (P o (r249Deep o b b π) (r249Block o b w a))
        (S o (B o (r249Eta o b π) (r249Block o b w a)) (r249Profile o b f h π)) := by
    rcases r249_trichotomy o b π w with ⟨t,ht⟩ | ⟨s,c,hs⟩ | hd
    · have hna : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b),
            π = appL (appL s [c]) w := by
          intro hcontra
          obtain ⟨s,c,hh⟩ := hcontra
          rw [ht] at hh
          exact r249_ne_ext b _ s c t hh.symm
      rw [r249_eta_pair_off o b π w a ha hna,omegaHaarCompletion_scale_zero,
          omegaHaarCompletion_add_zero,ht,r249_block_below_fixed o b f h π t a ha,
          r249_block_below_fixed o b b (TreeN.le_refl _) π t a ha]
    · rw [hs,r249_Q_ancestor o b f h s c w a ha,
          ff_cross_same_arity_ancestor_zero o b s c w a ha,
          r249_eta_pair_anc o b s c w a ha,omegaHaarCompletion_zero_add]
    · have hna : ¬ ∃ s : R248Word b, ∃ c : Child (r248Arity b),
            π = appL (appL s [c]) w := by
          intro hcontra
          obtain ⟨s,c,hh⟩ := hcontra
          exact hd _ ⟨[],rfl⟩ ((omegaSelectedCone_iff_suffix TreeN.zero o w _).mpr
              ⟨appL s [c],hh⟩)
      rw [r249_block_disjoint_zero o b f π w a ha hd,
          r249_block_disjoint_zero o b b π w a ha hd,r249_eta_pair_off o b π w a ha hna,
          omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_cross_adjoint (o : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (π : R248Word b) (y : H o) :
    P o (r249Base o b) (P o (r249Deep o b f π) y) =
      A o (P o (r249Deep o b b π) y)
        (S o (B o y (r249Profile o b f h π)) (r249Eta o b π)) := by
    let j := r249Base o b
    let q := r249Deep o b f π
    let k := r249Deep o b b π
    let e := r249Eta o b π
    let v := r249Profile o b f h π
    let left := P o j (P o q y)
    let right := A o (P o k y) (S o (B o y v) e)
    change left = right
    apply (omegaHaarCompletion_difference_zero_iff o left right).mp
    apply r249_zero_of_block_orth o b
    · change P o j (D o left right) = D o left right
      dsimp only [left,right]
      rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
          omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_nested_up o k j
              (ff_cross_same_arity_subanchor o b π),omegaHaarCompletion_reminimize_scale]
      rw [show P o j e = e from r249_eta_fixed o b π]
    · intro w a ha
      let g := r249Block o b w a
      change B o (D o left right) g = 𝟘
      have hg : P o j g = g := r228_block_fixed o (r249Base o b) w a
      have hq : P o q g = A o (P o k g) (S o (B o e g) v) :=
          ff_cross_project_block o b f h π w a ha
      have hl : B o left g = B o y (P o q g) := by
          dsimp only [left]
          rw [omegaHaarCompletion_reminimize_selfAdjoint,hg,
              omegaHaarCompletion_reminimize_selfAdjoint]
      have hr : B o right g = B o y (P o q g) := by
          dsimp only [right]
          rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
              omegaHaarCompletion_reminimize_selfAdjoint,hq,omegaHaarCompletion_pair_add_right,
              omegaHaarCompletion_pair_scale_right,mul_comm (B o y v)]
      rw [omegaHaarCompletion_pair_difference_left,hl,hr,add_neg_cancel]

theorem ff_cross_project_on_base (o : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (π : R248Word b) (x : H o) (hx : P o (r249Base o b) x = x) :
    P o (r249Deep o b f π) x =
      A o (P o (r249Deep o b b π) x)
        (S o (B o (r249Eta o b π) x) (r249Profile o b f h π)) := by
    apply omegaHaarCompletion_pair_ext o
    intro y
    have hl : B o y (P o (r249Deep o b f π) x) =
        B o (P o (r249Base o b) (P o (r249Deep o b f π) y)) x := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint,hx,
            omegaHaarCompletion_reminimize_selfAdjoint]
    rw [hl,ff_cross_adjoint o b f h π y,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,mul_comm (B o y (r249Profile o b f h π))]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_same_arity_subanchor
#print axioms LocalStar.Rootless.ff_cross_same_arity_ancestor_zero
#print axioms LocalStar.Rootless.ff_cross_project_block
#print axioms LocalStar.Rootless.ff_cross_adjoint
#print axioms LocalStar.Rootless.ff_cross_project_on_base
