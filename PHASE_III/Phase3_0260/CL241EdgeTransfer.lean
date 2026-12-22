import Phase3_0231.CL229OtherRoot
import Phase3_0220.CL218StarOverlap

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.EdgeTransfer
open StarCompression StarResonance OtherRoot Energy FTree Ground

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "t" => omegaRealTwo
local notation "Y" => omegaSelectedWordNode o
local notation "V" => r249Eval
local notation "J" n => Child (r248Arity n)

def rho (n : TreeN) : QStar := 𝟙 + -inv (r249P n)

def tailWeight (n h : TreeN) : QStar := rho n * (rho n * omegaNoteDecay (s n) h)

theorem weight_pos (n h : TreeN) : 𝟘 < tailWeight n h := by
    have hq : (𝟙 : QStar) < r249P n := by
      rw [← TOField.natCast_one]
      exact TOField.natCast_lt (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ n)))
    have hd := TOField.inv_lt_inv TOField.zero_lt_one hq
    rw [TOField.inv_one] at hd
    have hr : 𝟘 < rho n := by
      have ha := TOField.add_lt_add_left (-inv (r249P n)) hd
      rw [neg_add_cancel,add_comm] at ha
      exact ha
    have hp : 𝟘 < omegaNoteDecay (s n) h := by
      induction h with
      | nil => exact TOField.zero_lt_one
      | cons a h ih =>
        exact TOField.mul_pos (TOField.inv_pos (omegaNoteArity_positive (s n))) ih
    exact TOField.mul_pos hr (TOField.mul_pos hr hp)

theorem potential (u : N) (n : TreeN) (i : J n) (w : R248Word n) :
    (omegaHaarNamedEnergyCompletion_pinned u (V u n [] i)).potential (Y u (appL w [i])) =
      ofQ (𝟙 + -omegaNoteDecay (s n) (Word.depth (appL w [i]))) := by
    change (omegaHaarNamedEnergyCompletion_pinned u
      (r228Block u ⟨u,n⟩ [] (r249Amplitude n i))).potential _ = _
    rw [r248_root_pinned n u _ _ (r249_amp_balanced n i)]
    have hh := r248_mode_path n u (r249Amplitude n i) i w []
    change r248Mode n u (r249Amplitude n i) (Y u (appL w [i])) =
      r249Amplitude n i i.idx * (𝟙 + -omegaNoteDecay (s n) (Word.depth (appL w [i]) + o)) at hh
    rw [TreeN.add_zero,r249_amp_selected,one_mul] at hh
    rw [hh]

theorem profile (u : N) (n : TreeN) (i j : J n) (w : R248Word n) :
    B u (V u n [] i) (U u (Y u (appL w [i]),j.idx)) =
      -ofQ (rho n * omegaNoteDecay (s n) (Word.depth (appL w [i]))) := by
    rw [r163EdgeUnit_pair]
    unfold omegaRealEdgeDrop
    change _ + -(omegaHaarNamedEnergyCompletion_pinned u
      (V u n [] i)).potential (Y u (appL (j::w) [i])) = _
    rw [potential,potential,← ofQ_neg,← ofQ_add,neg_add,neg_neg,add_add_add_comm,
        add_neg_cancel,zero_add,← ofQ_neg]
    let z := omegaNoteDecay (s n) (Word.depth (appL w [i]))
    change ofQ (-z + inv (r249P n) * z) = ofQ (-((𝟙 + -inv (r249P n)) * z))
    rw [right_distrib,one_mul,neg_mul,neg_add,neg_neg]

theorem column (u : N) (n m : TreeN) (i : J n) (x : H u) :
    B u (turn u n m (U u (u,i.idx))) x =
      t * -B u x (omegaHaarCompletion_reminimize u (r249Base u n) (U u (u,i.idx))) +
      B u (U u (u,i.idx)) x := by
    rw [omegaHaarCompletion_pair_comm u _ x]
    change B u x (omegaHaarCompletion_reflection u (r249Base u n)
      (childMirror u n m (U u (u,i.idx)))) = _
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      child_read,RootLayer.star_root,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_reminimize_selfAdjoint,child_read,RootLayer.star_root,
      omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,neg_neg,
      omegaHaarCompletion_pair_comm u x (U u _)]

theorem row (u : N) (n m : TreeN) (i : J n) (x : H u) :
    B u (turn u n m (U u (u,i.idx))) x =
      t * (ofQ (rho n) * B u (V u n [] i) x) + B u (U u (u,i.idx)) x := by
    rw [column,StarOverlap.edge_projection,omegaHaarCompletion_pair_scale_right,
      neg_mul,neg_neg,omegaHaarCompletion_pair_comm u x (V u n [] i)]
    rfl

theorem sibling (p u : N) (n m : TreeN) (i j : J n) (hj : j ≠ i) :
    B p (move p u n m (U p (u,i.idx))) (U p (u,j.idx)) =
      let z := rho n * inv (r249P n)
      ofQ (z+z) := by
    have hh : j.idx ≠ i.idx := fun h => hj (Child.ext h)
    have ne : (u,j.idx) ≠ (u,i.idx) := fun h => hh (congrArg Prod.snd h)
    unfold move
    rw [RootLayer.rebase_unit,← RootLayer.rebase_unit u p (u,j.idx),
      r73_haarPair_rebase,column,r163EdgeUnit_pair_distinct _ _ _ ne,add_zero]
    have hr := r183RootProjectorEntry u u n j i
    rw [pt_ne hh,zero_add,mul_neg,ofQ_neg] at hr
    rw [hr,neg_neg,omegaRealTwo_mul_eq_add,← ofQ_add]
    rfl

theorem distinct (u : N) (n : TreeN) (i j : J n) (w : R248Word n) :
    (Y u (appL w [i]),j.idx) ≠ (u,i.idx) := by
    intro he
    have h : Y u (appL w [i]) = u := congrArg Prod.fst he
    have hc := (omegaSelectedCone_iff_suffix o u [i] (appL w [i])).mpr ⟨w,rfl⟩
    rw [h] at hc
    exact omega_not_inCone_child_parent o u i.idx hc

theorem descendant (p u : N) (n m : TreeN) (i j : J n) (w : R248Word n) :
    B p (move p u n m (U p (u,i.idx))) (U p (Y u (appL w [i]),j.idx)) =
      let z := tailWeight n (Word.depth (appL w [i]))
      ofQ (-(z+z)) := by
    have ne := distinct u n i j w
    unfold move
    rw [RootLayer.rebase_unit,← RootLayer.rebase_unit u p (Y u (appL w [i]),j.idx),
      r73_haarPair_rebase,row,profile,r163EdgeUnit_pair_distinct _ _ _ ne,
      add_zero,mul_neg,← ofQ_mul,omegaRealTwo_mul_eq_add,← neg_add,← ofQ_add,← ofQ_neg]
    rfl

theorem strict (p u : N) (n m : TreeN) (i j : J n) (w : R248Word n) :
    B p (move p u n m (U p (u,i.idx))) (U p (Y u (appL w [i]),j.idx)) < 𝟘 := by
    rw [descendant]
    have h := weight_pos n (Word.depth (appL w [i]))
    have h' := TreeR.ofQ_lt_ofQ (TOField.neg_lt_neg
      (TOField.lt_trans h (TOField.lt_add_of_pos_right h)))
    rw [neg_zero,ofQ_zero] at h'
    exact h'

theorem adjacent (p u : N) (n m : TreeN) (i j : J n) :
    B p (move p u n m (U p (u,i.idx))) (U p (omegaStep o u i.idx,j.idx)) =
      let z := rho n * (rho n * inv (r249P n))
      ofQ (-(z+z)) := by
    have h := descendant p u n m i j []
    unfold tailWeight at h
    change _ = ofQ (-((rho n * (rho n * (inv (r249P n)*𝟙))) +
      (rho n * (rho n * (inv (r249P n)*𝟙))))) at h
    rw [mul_one] at h
    exact h

theorem target_gain (p u : N) (n m : TreeN) (i j : J n) (w : R248Word n) :
    let f := U p (Y u (appL w [i]),j.idx)
    let e := U p (u,i.idx)
    let a := B p (move p u n m e) f
    B p e f = 𝟘 ∧ 𝟘 < a*a := by
    have ne := distinct u n i j w
    refine ⟨r163EdgeUnit_pair_distinct p _ _ ne,?_⟩
    rw [descendant,ofQ_neg,neg_mul_neg]
    have h := weight_pos n (Word.depth (appL w [i]))
    have h' := TreeR.ofQ_lt_ofQ (TOField.lt_trans h (TOField.lt_add_of_pos_right h))
    rw [ofQ_zero] at h'
    exact TreeR.mul_pos h' h'

theorem every_depth (p u : N) (n m h : TreeN) (i j : J n) :
    ∃ w : R248Word n, Word.depth (appL w [i]) = s h ∧
      B p (move p u n m (U p (u,i.idx))) (U p (Y u (appL w [i]),j.idx)) < 𝟘 := by
    have hx : ∃ w : R248Word n, Word.depth (appL w [i]) = s h := by
      induction h with
      | nil => exact ⟨[],rfl⟩
      | cons a h ih =>
        cases a
        obtain ⟨w,hw⟩ := ih
        exact ⟨j::w,congrArg TreeN.succ hw⟩
    obtain ⟨w,hxw⟩ := hx
    exact ⟨w,hxw,strict p u n m i j w⟩

end LocalStar.Rootless.EdgeTransfer
