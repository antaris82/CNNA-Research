import Rootless_Global.G687HaarBoundaryUltrametric
import Rootless_Global.G227GreenDipoleAnchorInvariance
import Rootless_Global.G48ComputedDistanceCovariance
import Phase3_0002.Approximation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem cnnaDepth_green_translate (t : TreeZ) (a x y : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a (omegaTranslate TreeN.zero t x) (omegaTranslate TreeN.zero t y) =
      omegaGreenDipoleQuadratic a x y := by
  rw [omegaGreenDipoleQuadratic_eq_distance,omegaComputedDistance_translate,omegaGreenDipoleQuadratic_eq_distance]

theorem cnnaDepth_forward_height (a : TreeN) (v : OmegaNode a) (c : TreeN) :
    omegaHeight a (omegaStep a v c) = omegaHeight a v + TreeZ.oneZ :=
  omegaHeight_step a v c

private theorem cnnaDepth_snoc_injective {q : TreeN} (c : Child q) (a b : Word (Child q))
    (h : Word.depth a = Word.depth b) (he : appL a [c] = appL b [c]) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases h
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      have hh := List.cons.inj he
      rw [hh.1, ih b (TreeN.succ_injective h) hh.2]

private theorem cnnaDepth_snoc_depth {α : Type} (a : Word α) (c : α) :
    Word.depth (appL a [c]) = TreeN.succ (Word.depth a) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change TreeN.succ (Word.depth (appL a [c])) = TreeN.succ (TreeN.succ (Word.depth a))
    rw [ih]

theorem cnnaDepth_prefix_into_child {q : TreeN} (c : Child q) (a b : Word (Child q))
    (h : Word.depth a = Word.depth b) :
    r165CommonPrefixDepth (appL a [c]) (appL b [c]) = TreeN.succ (r165CommonPrefixDepth a b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rw [r165CommonPrefixDepth_self]; rfl
    | cons y b => cases h
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      by_cases he : x::a = y::b
      · rw [← he,r165CommonPrefixDepth_self,r165CommonPrefixDepth_self,cnnaDepth_snoc_depth]
      · have hne : x::appL a [c] ≠ y::appL b [c] :=
          fun e => he (cnnaDepth_snoc_injective c (x::a) (y::b) h e)
        change r165CommonPrefixDepth (x::appL a [c]) (y::appL b [c]) = _
        rw [r165CommonPrefixDepth_step _ _ _ _ hne,r165CommonPrefixDepth_step _ _ _ _ he]
        exact ih b (TreeN.succ_injective h)

theorem cnnaDepth_weight_succ (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    natCast q * omegaSectorCylinderWeight q (TreeN.succ n) = omegaSectorCylinderWeight q n := by
  let w := omegaWordLevelCount q n
  have hw : (𝟘 : QStar) < w := omegaCylinderLevelCount_pos q n hq
  change natCast q * inv (natCast q*w) = inv w
  apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos hw)
  rw [← mul_assoc, mul_comm w (natCast q),TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos (mul_pos hq hw)),
    TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos hw)]

theorem cnnaDepth_distance_into_child {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (c : Child q) (a b : Word (Child q)) (h : Word.depth a = Word.depth b) :
    natCast q * r181CylinderDistance (appL a [c]) (appL b [c]) = r181CylinderDistance a b := by
  by_cases he : a = b
  · subst b
    rw [(r181CylinderDistance_zero_iff hq _ _).mpr rfl,(r181CylinderDistance_zero_iff hq _ _).mpr rfl,mul_zero]
  · have hn : appL a [c] ≠ appL b [c] := fun e => he (cnnaDepth_snoc_injective c a b h e)
    unfold r181CylinderDistance
    rw [ite_eq_right he, ite_eq_right hn, cnnaDepth_prefix_into_child c a b h, cnnaDepth_weight_succ q _ hq]

theorem cnnaDepth_distance_extend_endpoint {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (c : Child q) (a b : Word (Child q)) :
    r181CylinderDistance (c::a) (c::b) = r181CylinderDistance a b := by
  by_cases h : a = b
  · subst b
    rw [(r181CylinderDistance_zero_iff hq _ _).mpr rfl,(r181CylinderDistance_zero_iff hq _ _).mpr rfl]
  · have hn : c::a ≠ c::b := fun e => h (List.cons.inj e).2
    unfold r181CylinderDistance
    rw [ite_eq_right hn,ite_eq_right h,r165CommonPrefixDepth_step _ _ _ _ hn]

theorem cnnaDepth_sector_nonexpansive (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a X) ≤ omegaHaarCompletion_energy p X :=
  p3b_projection_contraction p _ (omegaHaarCompletion_reminimize_selfAdjoint p a)
    (omegaHaarCompletion_reminimize_idem p a) X

theorem cnnaDepth_sector_fixed_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    let Y := omegaHaarCompletion_reminimize p a X
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a Y) = omegaHaarCompletion_energy p Y := by
  dsimp only
  rw [omegaHaarCompletion_reminimize_idem]

private theorem cnnaDepth_energy_on_eq (A B : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (h : ∀ e, InL e F → omegaRealEdgeDrop A e = omegaRealEdgeDrop B e) :
    omegaRealEnergyOn A F = omegaRealEnergyOn B F := by
  induction F with
  | nil => rfl
  | cons e rest ih =>
    change omegaRealEdgeCost A e + omegaRealEnergyOn A rest =
      omegaRealEdgeCost B e + omegaRealEnergyOn B rest
    unfold omegaRealEdgeCost
    rw [h e (Or.inl rfl),ih (fun f hf => h f (Or.inr hf))]

theorem cnnaDepth_sector_tail_probe (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) (F : List (OmegaOrientedEdge TreeN.zero)) (hn : NodupL F)
    (hout : ∀ e, InL e F → ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a X) +
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p X).potential F ≤ omegaHaarCompletion_energy p X := by
  let R := omegaHaarCompletion_residual p a X
  have he : omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p R).potential F =
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p X).potential F := by
    apply cnnaDepth_energy_on_eq
    intro e hf
    rw [omegaHaarCompletion_residual_pinned,omegaRealEdgeDrop_sub,
      omegaHaarCompletion_reminimize_omittedEdge_zero p a X e (hout e hf),neg_zero,add_zero]
  have h : omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p X).potential F ≤
      omegaHaarCompletion_energy p R := by
    rw [← he]
    exact (omegaHaarCompletion_energy_exact p R).1 _ ⟨F,hn,rfl⟩
  rw [omegaHaarCompletion_reminimize_pythagoras p a X]
  exact TreeR.add_le_add_left _ h

private def ctrRoot : OmegaNode TreeN.zero := OmegaNode.spine (𝟘 : TreeZ)
private def ctrLeft : OmegaNode TreeN.zero := omegaStep TreeN.zero ctrRoot TreeN.one
private def ctrRight : OmegaNode TreeN.zero := omegaStep TreeN.zero ctrRoot TreeN.two

theorem cnnaDepth_forward_separated_example :
    omegaComputedDistance ctrLeft ctrRight = TreeN.two ∧
    omegaComputedDistance (omegaStep TreeN.zero ctrLeft TreeN.one) (omegaStep TreeN.zero ctrRight TreeN.one) =
      TreeN.succ (TreeN.succ TreeN.two) := by
  constructor <;> decide +kernel

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaDepth_green_translate
#print axioms LocalStar.Rootless.cnnaDepth_forward_height
#print axioms LocalStar.Rootless.cnnaDepth_prefix_into_child
#print axioms LocalStar.Rootless.cnnaDepth_weight_succ
#print axioms LocalStar.Rootless.cnnaDepth_distance_into_child
#print axioms LocalStar.Rootless.cnnaDepth_sector_nonexpansive
#print axioms LocalStar.Rootless.cnnaDepth_sector_fixed_energy
#print axioms LocalStar.Rootless.cnnaDepth_forward_separated_example
#print axioms LocalStar.Rootless.cnnaDepth_sector_tail_probe
#print axioms LocalStar.Rootless.cnnaDepth_distance_extend_endpoint
