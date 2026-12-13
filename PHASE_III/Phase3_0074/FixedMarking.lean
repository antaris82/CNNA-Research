import Phase3_0073.UnrestrictedVariation
import Rootless_Global.G230CofiniteSiblingPinning
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => p3boMarkedNormal p
local notation "C" => r164EdgeCoord p

theorem p3bx_marked_pair_formula (v : OmegaNode TreeN.zero) (cs : List TreeN) (X : H) :
    E X (N v cs) = -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
      SComplex.sumRL (omegaMarkedStarEdges v cs) (C X) := by
  unfold p3boMarkedNormal r164ShellNormal
  rw [r164EdgeSum_pair_right]
  change r164MarkedShellSign v (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) *
    C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    SComplex.sumRL (omegaMarkedStarEdges v cs) (fun f => r164MarkedShellSign v f * C X f) = _
  rw [show r164MarkedShellSign v (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) = -𝟙 from ite_eq_left rfl,neg_mul,one_mul]
  apply congrArg (fun z => -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) + z)
  apply SComplex.sumRL_congr
  intro f hf
  obtain ⟨d,_,he⟩ := inL_mapL_inv hf
  have hn : f ≠ (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) := by
    intro h
    exact omega_parent_ne_self TreeN.zero v ((congrArg Prod.fst h).symm.trans (congrArg Prod.fst he))
  rw [r164MarkedShellSign,ite_eq_right hn,one_mul]

theorem p3bx_equal_child_coordinates (v : OmegaNode TreeN.zero) (X : H) (q : TreeN)
    (h : ∀ cs : List TreeN, NodupL cs → countL cs = TreeN.succ q → E X (N v cs) = 𝟘)
    (c d : TreeN) : C X (v,c) = C X (v,d) := by
  let rest := omegaFreshChildFamily [c,d] q
  have hr : NodupL rest := omegaFreshChildFamily_nodup [c,d] q
  have hc : ¬ InL c rest := fun hi => omegaFreshChildFamily_disjoint [c,d] q c hi (Or.inl rfl)
  have hd : ¬ InL d rest := fun hi => omegaFreshChildFamily_disjoint [c,d] q d hi (Or.inr (Or.inl rfl))
  have hcount : countL rest = q := omegaFreshChildFamily_count [c,d] q
  have ha := h (c::rest) ⟨hc,hr⟩ (congrArg TreeN.succ hcount)
  have hb := h (d::rest) ⟨hd,hr⟩ (congrArg TreeN.succ hcount)
  rw [p3bx_marked_pair_formula] at ha hb
  change -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    (C X (v,c) + SComplex.sumRL (omegaMarkedStarEdges v rest) (C X)) = 𝟘 at ha
  change -C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) +
    (C X (v,d) + SComplex.sumRL (omegaMarkedStarEdges v rest) (C X)) = 𝟘 at hb
  exact CRing.add_right_cancel (CRing.add_left_cancel (ha.trans hb.symm))

theorem p3bx_constant_children_zero (v : OmegaNode TreeN.zero) (X : H) (a : TreeR QStar)
    (h : ∀ d : TreeN, C X (v,d) = a) : a = 𝟘 := by
  apply (omegaReal_square_eq_zero_iff a).mp
  apply TreeR.le_antisymm _ (omegaReal_square_nonneg a)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨F,_,ht⟩ := omegaHaarCompletion_tailTight p X k
  let c := omegaFreshChildLabel (mapL Prod.snd F)
  have hc : ¬ InL (v,c) F := fun hf => omegaFreshChildLabel_not_mem (mapL Prod.snd F) (inL_mapL Prod.snd hf)
  have hs := ht [(v,c)] ⟨fun hh => hh.elim,trivial⟩
  rw [SComplex.sumRL_single] at hs
  unfold omegaRealPrimitiveExteriorCost at hs
  rw [memB_false hc] at hs
  change omegaRealEdgeCost (omegaHaarNamedEnergyCompletion_pinned p X).potential (v,c) ≤ TreeR.ofQ (eps (K := QStar) k) at hs
  unfold omegaRealEdgeCost at hs
  rw [← r164EdgeCoord_drop p X (v,c),h c] at hs
  rw [zero_add]
  exact hs

theorem p3bx_fixed_positive_marking_annihilator (X : H) (q : TreeN)
    (h : ∀ v cs, NodupL cs → countL cs = TreeN.succ q → E X (N v cs) = 𝟘) :
    X = omegaHaarCompletion_zero p := by
  apply r164EdgeCoord_ext p
  intro e
  rcases e with ⟨v,c⟩
  have hz : C (omegaHaarCompletion_zero p) (v,c) = 𝟘 := by
    unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_zero_left]
  rw [hz]
  exact p3bx_constant_children_zero p v X (C X (v,c)) (fun d => p3bx_equal_child_coordinates p v X q (h v) d c)

theorem p3bx_disjoint_marked_pair (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : ∀ i, InL i ds → ¬ InL i cs) : E (N v cs) (N v ds) = 𝟙 := by
  rw [p3bx_marked_pair_formula p v ds (N v cs)]
  have he : C (N v cs) (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) = -𝟙 := by
    rw [p3bo_marked_normal_coord_in p v cs hc _ (Or.inl rfl)]
    exact ite_eq_left rfl
  have hz : ∀ f, InL f (omegaMarkedStarEdges v ds) → C (N v cs) f = 𝟘 := by
    intro f hf
    obtain ⟨i,hi,heq⟩ := inL_mapL_inv hf
    apply p3bo_marked_normal_coord_out p v cs hc f
    intro hF
    cases hF with
    | inl hp => exact omega_parent_ne_self TreeN.zero v ((congrArg Prod.fst hp).symm.trans (congrArg Prod.fst heq))
    | inr ho =>
      obtain ⟨j,hj,hj'⟩ := inL_mapL_inv ho
      have hij : i = j := (congrArg Prod.snd heq).symm.trans (congrArg Prod.snd hj')
      exact hd i hi (hij.symm ▸ hj)
  rw [he,neg_neg,SComplex.sumRL_eq_zero _ hz,add_zero]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bx_marked_pair_formula
#print axioms LocalStar.Rootless.p3bx_equal_child_coordinates
#print axioms LocalStar.Rootless.p3bx_constant_children_zero
#print axioms LocalStar.Rootless.p3bx_fixed_positive_marking_annihilator
#print axioms LocalStar.Rootless.p3bx_disjoint_marked_pair
