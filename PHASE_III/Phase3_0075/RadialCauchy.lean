import Phase3_0074.RadialEnergyTransfer

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

section
local notation "two" => (𝟙 + 𝟙 : QStar)

theorem p3by_selected_midpoint (root : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root cs U) (hV : OmegaFiniteSelectedVariation root cs V) :
    OmegaFiniteSelectedVariation root cs (fun x => inv two * (U x + V x)) := by
  obtain ⟨hu,hsu,us,hus,hzu⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hc U).mp hU
  obtain ⟨hv,hsv,vs,hvs,hzv⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hc V).mp hV
  apply (omegaFiniteCoMoving_intrinsic_iff root cs hc _).mpr
  refine ⟨?_,?_,appL us vs,?_,?_⟩
  · intro x hx
    rw [hu x hx,hv x hx,add_zero,mul_zero]
  · intro v h c hn x hx
    change inv two * (U x + V x) = inv two * (U v + V v)
    rw [hsu v h c hn x hx,hsv v h c hn x hx]
  · intro x hx
    cases inL_appL_cases us vs hx with
    | inl h => exact hus x h
    | inr h => exact hvs x h
  · intro x hx hn
    rw [hzu x hx (fun h => hn (inL_appL_left vs h)),hzv x hx (fun h => hn (inL_appL_right us h)),add_zero,mul_zero]

private theorem squarePara (a b : QStar) :
    (a + -b)*(a + -b)+(a+b)*(a+b) = (a*a+a*a)+(b*b+b*b) := by
  rw [LocalStar.add_mul_self a (-b),LocalStar.add_mul_self a b,mul_neg a b,mul_neg two (a*b),neg_mul_neg,
    add_add_add_comm (a*a + -(two*(a*b))) (b*b) (a*a+two*(a*b)) (b*b),
    add_add_add_comm (a*a) (-(two*(a*b))) (a*a) (two*(a*b)),neg_add_cancel,add_zero]

private theorem dropAdd (axis : TreeN) (U V : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun x => U x + V x) e = omegaEdgeDrop axis U e + omegaEdgeDrop axis V e := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [neg_add,add_add_add_comm]

theorem p3by_energy_parallelogram (axis : TreeN) (U V : OmegaNode axis → QStar) (F : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis (fun x => U x + -V x) F + omegaEnergyOn axis (fun x => U x + V x) F =
      (omegaEnergyOn axis U F + omegaEnergyOn axis U F) + (omegaEnergyOn axis V F + omegaEnergyOn axis V F) := by
  unfold omegaEnergyOn
  rw [← sumL_add,← sumL_add F (omegaEdgeCost axis U) (omegaEdgeCost axis U),
    ← sumL_add F (omegaEdgeCost axis V) (omegaEdgeCost axis V),← sumL_add]
  apply sumL_congr
  intro e he
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_sub_potentials,dropAdd]
  exact squarePara _ _

theorem p3by_midpoint_energy_bound (root : OmegaNode TreeN.zero) (b : TreeN)
    (U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) U)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) V)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hcover : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero (fun x => omegaRootConeIndicator root x + -U x) e = 𝟘 ∧
      omegaEdgeDrop TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) e = 𝟘)
    (a d : QStar)
    (ha : omegaEnergyBound TreeN.zero (fun x => omegaRootConeIndicator root x + -U x) ((𝟙 + -inv (omegaNoteArity b))+a))
    (hd : omegaEnergyBound TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) ((𝟙 + -inv (omegaNoteArity b))+d)) :
    omegaEnergyBound TreeN.zero (fun x => U x + -V x) ((a+a)+(d+d)) := by
  let C := omegaRootConeIndicator root
  let A := fun x => C x + -V x
  let B := fun x => C x + -U x
  let W := fun x => inv two * (U x + V x)
  let M := fun x => C x + -W x
  let L : QStar := 𝟙 + -inv (omegaNoteArity b)
  have hW : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) W :=
    p3by_selected_midpoint root _ (omegaSelectedChildIndices_nodup b) U V hU hV
  have hdiff : (fun x => A x + -B x) = (fun x => U x + -V x) := by
    funext x
    change (C x + -V x) + -(C x + -U x) = _
    rw [neg_add,neg_neg,add_add_add_comm (C x) (-V x) (-C x) (U x),add_neg_cancel,zero_add,add_comm]
  have hsum : (fun x => A x + B x) = omegaScale TreeN.zero two M := by
    funext x
    change (C x + -V x)+(C x + -U x) = two*(C x + -(inv two * (U x+V x)))
    rw [LocalStar.sub_add_sub_comm,mul_sub,LocalStar.two_mul' (C x),← mul_assoc,mul_inv_cancel' (LocalStar.two_ne_zero' (K := QStar)),one_mul,add_comm (V x) (U x)]
  have hmout : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero M e = 𝟘 := by
    intro e he
    have hz : omegaEdgeDrop TreeN.zero (fun x => A x+B x) e = 𝟘 := by
      rw [dropAdd]
      exact (congrArg (fun z => z + omegaEdgeDrop TreeN.zero B e) (hcover e he).2).trans (by rw [show omegaEdgeDrop TreeN.zero B e = 𝟘 from (hcover e he).1,add_zero])
    rw [hsum,omegaEdgeDrop_scale] at hz
    exact TField.mul_left_cancel' (LocalStar.two_ne_zero' (K := QStar)) (hz.trans (mul_zero two).symm)
  have hmE := omegaExactPrimitiveEnergy_of_carrier TreeN.zero M F hF hmout
  have hl := omegaFiniteVariation_cone_distance_lower root b W hW _ hmE.1
  have hcap : (natCast (TreeN.succ b) + -𝟙)*inv (natCast (TreeN.succ b)) = L := by
    change (omegaNoteArity b + -𝟙)*inv (omegaNoteArity b) = _
    rw [sub_mul,LocalStar.mul_inv_self (omegaNoteArity_ne_zero b),one_mul]
  rw [hcap] at hl
  have hp := p3by_energy_parallelogram TreeN.zero A B F
  rw [hdiff,hsum,omegaEnergyOn_scale] at hp
  have hb : (two*two)*L ≤ (two*two)*omegaEnergyOn TreeN.zero M F := mul_le_mul_of_nonneg_left (mul_self_nonneg two) hl
  have h := le_trans (add_le_add_left (omegaEnergyOn TreeN.zero (fun x => U x + -V x) F) hb) (le_trans (le_of_eq hp)
    (add_le_add (add_le_add (hd F hF) (hd F hF)) (add_le_add (ha F hF) (ha F hF))))
  rw [mul_assoc,LocalStar.two_mul' (two*L),LocalStar.two_mul' L,add_add_add_comm L d L d,add_add_add_comm L a L a,
    add_add_add_comm (L+L) (d+d) (L+L) (a+a),add_comm (d+d) (a+a)] at h
  rw [add_comm ((L+L)+(L+L)) ((a+a)+(d+d))] at h
  have he := le_of_add_le_add_right h
  have hout : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero (fun x => U x + -V x) e = 𝟘 := by
    intro e hn
    rw [← hdiff,omegaEdgeDrop_sub_potentials]
    change omegaEdgeDrop TreeN.zero A e + -omegaEdgeDrop TreeN.zero B e = 𝟘
    rw [show omegaEdgeDrop TreeN.zero A e = 𝟘 from (hcover e hn).2,show omegaEdgeDrop TreeN.zero B e = 𝟘 from (hcover e hn).1,neg_zero,add_zero]
  exact fun G hG => le_trans ((omegaExactPrimitiveEnergy_of_carrier TreeN.zero _ F hF hout).1 G hG) he

theorem p3by_radial_cauchy (root : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaGeneralEnergyCauchy (fun H => omegaRadialVariation root (TreeN.succ b) H (omegaGeometricVariationProfile (TreeN.succ b))) (fun k => k) := by
  intro k H K hH hK
  let j := TreeN.succ b
  let V := fun H => omegaRadialVariation root j H (omegaGeometricVariationProfile j)
  let S := appL (omegaRadialCarrier root j H) (omegaRadialCarrier root j K)
  let F := FTree.dedupL S
  have hcover : ∀ e, ¬ InL e F →
      omegaEdgeDrop TreeN.zero (fun x => omegaRootConeIndicator root x + -V H x) e = 𝟘 ∧
      omegaEdgeDrop TreeN.zero (fun x => omegaRootConeIndicator root x + -V K x) e = 𝟘 := by
    intro e he
    have heS : ¬ InL e S := fun hs => he ((FTree.mem_dedupL S e).mpr hs)
    have heH : ¬ InL e (omegaRadialCarrier root j H) := fun hh => heS (inL_appL_left _ hh)
    have heK : ¬ InL e (omegaRadialCarrier root j K) := fun hk => heS (inL_appL_right _ hk)
    have hn : e ≠ (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) := fun h => heH (Or.inl h)
    have hz := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙 e hn
    change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) e = 𝟘 at hz
    constructor
    · rw [omegaEdgeDrop_sub_potentials,hz,omegaRadialVariation_drop_off_carrier root j H _ e heH,neg_zero,add_zero]
    · rw [omegaEdgeDrop_sub_potentials,hz,omegaRadialVariation_drop_off_carrier root j K _ e heK,neg_zero,add_zero]
  have he := p3by_midpoint_energy_bound root j (V H) (V K)
    (omegaRadialVariation_valid root j H _) (omegaRadialVariation_valid root j K _) F (FTree.nodup_dedupL S) hcover
    _ _ (omegaGeometricVariation_energy_exact root j H).1 (omegaGeometricVariation_energy_exact root j K).1
  have h1 := le_trans (omegaNoteBranching_decay_le_eps b (TreeN.succ (TreeN.succ H)))
    (eps_le_eps (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hH)) : eps (K := QStar) (TreeN.succ (TreeN.succ H)) ≤ eps (TreeN.succ (TreeN.succ k)))
  have h2 := le_trans (omegaNoteBranching_decay_le_eps b (TreeN.succ (TreeN.succ K)))
    (eps_le_eps (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hK)) : eps (K := QStar) (TreeN.succ (TreeN.succ K)) ≤ eps (TreeN.succ (TreeN.succ k)))
  intro G hG
  refine le_trans (he G hG) ?_
  calc
    _ ≤ (eps (K := QStar) (TreeN.succ (TreeN.succ k))+eps (TreeN.succ (TreeN.succ k))) +
      (eps (TreeN.succ (TreeN.succ k))+eps (TreeN.succ (TreeN.succ k))) := add_le_add (add_le_add h1 h1) (add_le_add h2 h2)
    _ = _ := by rw [eps_succ_add,eps_succ_add]

theorem p3by_radial_named_cauchy (p root : OmegaNode TreeN.zero) (b k H K : TreeN)
    (hH : TreeN.PathLE k H) (hK : TreeN.PathLE k K) :
    let D := omegaHaarCompletion_difference p (p3bxRadialVector p root (TreeN.succ b) H) (p3bxRadialVector p root (TreeN.succ b) K)
    omegaHaarCompletion_pair p D D ≤ TreeR.ofQ (eps (K := QStar) k) :=
  p3bx_radial_named_cauchy p root (TreeN.succ b) (fun n => n) (p3by_radial_cauchy root b) k H K hH hK

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3by_selected_midpoint
#print axioms LocalStar.Rootless.p3by_energy_parallelogram
#print axioms LocalStar.Rootless.p3by_midpoint_energy_bound

#print axioms LocalStar.Rootless.p3by_radial_cauchy
#print axioms LocalStar.Rootless.p3by_radial_named_cauchy
