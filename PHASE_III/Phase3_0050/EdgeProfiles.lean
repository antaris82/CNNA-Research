import Phase3_0049.CarrierTail
import Phase3_0004.ProfileScale

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3az_stage_zero (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    p3dStage o b π TreeN.zero = omegaHaarCompletion_zero o := by
  change p3bPathProjection o b (b+TreeN.zero) π = _
  rw [TreeN.add_zero,p3c_equal_arity_zero]

theorem p3az_selected_edge_profile (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hd : TreeN.PathLE b d) (π : R248Word b) (w : R248Word d) (c : Child (r248Arity d)) :
    r164EdgeCoord o (p3bPathProjection o b d π)
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) w,c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((r248Input b (ArityEmbedding.wordOmega w) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w)) +
          -(r248Input b (ArityEmbedding.wordOmega (c::w)) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth (c::w))))) := by
  rw [r164EdgeCoord_drop]
  unfold omegaRealEdgeDrop
  change (omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d π)).potential
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) w) +
    -(omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b d π)).potential
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (c::w)) = _
  rw [p3d_projection_pinned_profile o b d hd π (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) w),
    p3d_projection_pinned_profile o b d hd π (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (c::w))]
  have hf := r248C_liftFormula (omegaSelectedWordNode TreeN.zero o π) b d hd
  rw [hf.1 w,hf.1 (c::w),← mul_neg,← left_distrib,neg_add,neg_neg,add_add_add_comm,neg_add_cancel,add_zero,
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem p3az_profile_factor (b d : TreeN) :
    r248Constant b d + -(r248Constant b d * inv (natCast (r248Arity d))) =
      (natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv (natCast (r248Arity d)) := by
  let q : QStar := natCast (r248Arity d)
  let m : QStar := natCast (TreeN.succ d)
  have hq : q ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ d)
  have hm : m ≠ 𝟘 := TField.natCast_succ_ne_zero d
  have hsum : inv q + m * inv q = 𝟙 := by
    calc
      _ = (𝟙 + m) * inv q := by rw [right_distrib,one_mul]
      _ = 𝟙 := TField.mul_inv_cancel' hq
  have hdiff : 𝟙 + -inv q = m * inv q := by
    calc
      _ = (inv q + m * inv q) + -inv q := congrArg (fun z : QStar => z + -inv q) hsum.symm
      _ = _ := by rw [add_right_comm,add_neg_cancel,zero_add]
  change r248Constant b d + -(r248Constant b d * inv q) = _
  calc
    _ = r248Constant b d * (𝟙 + -inv q) := by rw [left_distrib,mul_one,mul_neg]
    _ = r248Constant b d * (m * inv q) := congrArg (fun z => r248Constant b d * z) hdiff
    _ = _ := by
      unfold r248Constant
      change ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv m) * (m * inv q) = _
      rw [mul_assoc,← mul_assoc (inv m),TField.inv_mul_cancel' hm,one_mul]

theorem p3az_root_extra_edge (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hd : TreeN.PathLE b d) (π : R248Word b) (c : Child (r248Arity d))
    (hc : ¬ TreeN.PathLT c.idx (r248Arity b)) :
    r164EdgeCoord o (p3bPathProjection o b d π) (omegaSelectedWordNode TreeN.zero o π,c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) * inv (natCast (r248Arity d)))) := by
  have he := p3az_selected_edge_profile o b d hd π [] c
  change r164EdgeCoord o (p3bPathProjection o b d π) (omegaSelectedWordNode TreeN.zero o π,c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((r248Input b [] + r248Constant b d * 𝟙) +
          -(r248Input b [c.idx] + r248Constant b d * (inv (natCast (r248Arity d)) * 𝟙)))) at he
  have h0 : r248Input b [] = 𝟘 := by
    change inv (natCast (r248Arity b)) * (𝟙 + -𝟙) = 𝟘
    rw [add_neg_cancel,mul_zero]
  have h1 : r248Input b [c.idx] = 𝟘 := by
    unfold r248Input r248Scan
    rw [omegaSectorScan_exit _ _ [] hc]
    change inv (natCast (r248Arity b)) * (𝟙 + -𝟙) = 𝟘
    rw [add_neg_cancel,mul_zero]
  rw [h0,h1] at he
  simp only [mul_one,zero_add] at he
  rw [p3az_profile_factor] at he
  exact he

theorem p3az_pure_edge_profile (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hd : TreeN.PathLE b d) (π w : R248Word b) (c : Child (r248Arity b)) :
    r164EdgeCoord o (p3bPathProjection o b d π)
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (r248WordIncl b d hd w),c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((inv (natCast (r248Arity b))*(𝟙 + -omegaNoteDecay (TreeN.succ b) (Word.depth w)) +
          r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w)) +
        -(inv (natCast (r248Arity b))*(𝟙 + -omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w))) +
          r248Constant b d * omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth w))))) := by
  have he := p3az_selected_edge_profile o b d hd π (r248WordIncl b d hd w) (omegaHaarStageChildIncl b d hd c)
  change _ = TreeR.ofQ (r249NormSq b (Word.depth π) *
    ((r248Input b (ArityEmbedding.wordOmega (r248WordIncl b d hd w)) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth (r248WordIncl b d hd w))) +
      -(r248Input b (ArityEmbedding.wordOmega (r248WordIncl b d hd (c::w))) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth (r248WordIncl b d hd (c::w)))))) at he
  unfold r248Input at he
  rw [r248C_scan_incl b d hd w,r248C_scan_incl b d hd (c::w),r248_word_depth b d hd w,r248_word_depth b d hd (c::w)] at he
  exact he


theorem p3az_root_omitted (o : OmegaNode TreeN.zero) (b d : TreeN) (π : R248Word b)
    (c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity d)) :
    r164EdgeCoord o (p3bPathProjection o b d π) (omegaSelectedWordNode TreeN.zero o π,c) = 𝟘 := by
  rw [r164EdgeCoord_drop]
  unfold p3bPathProjection
  apply omegaHaarCompletion_reminimize_omittedEdge_zero o (r249Deep o b d π) (r249Eta o b π)
  intro n hn
  obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero (omegaSelectedWordNode TreeN.zero o π)
    (r248Arity d) n _ hn
  have hidx : c = j.idx := congrArg Prod.snd he
  exact hc (by rw [hidx]; exact j.lt)

theorem p3az_root_support_bound (o t : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (X : R174Vector o) (hF : r178FiniteSupported o F X) (c : TreeN)
    (hc : TreeN.PathLE (ArityEmbedding.bound (mapL Prod.snd F)) c) :
    r164EdgeCoord o X (t,c) = 𝟘 := by
  apply hF
  intro hmem
  have hl := ArityEmbedding.lt_bound (inL_mapL Prod.snd hmem)
  exact TreeN.lt_irrefl c (TreeN.lt_of_lt_of_le hl hc)

theorem p3az_deep_support_bound (o t : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (X : R174Vector o) (hF : r178FiniteSupported o F X) (q : TreeN) (w : Word (Child q))
    (c : Child q) (hw : TreeN.PathLE (omegaFiniteGradientCylinderDepth t F) (Word.depth w)) :
    r164EdgeCoord o X (omegaSelectedWordNode TreeN.zero t w,c.idx) = 𝟘 :=
  hF _ (omegaFiniteGradientCylinder_edge_outside q t F w c hw)

theorem p3az_weighted_decay_drop (b d n : TreeN) :
    r248Constant b d * omegaNoteDecay (TreeN.succ d) n +
      -(r248Constant b d * omegaNoteDecay (TreeN.succ d) (TreeN.succ n)) =
      (natCast (TreeN.succ b) * inv (natCast (r248Arity b))) *
        omegaNoteDecay (TreeN.succ d) (TreeN.succ n) := by
  let a : QStar := natCast (TreeN.succ b) * inv (natCast (r248Arity b))
  let m : QStar := natCast (TreeN.succ d)
  let D := r248Constant b d
  let s := omegaNoteDecay (TreeN.succ d) (TreeN.succ n)
  have hDm : D * m = a := by
    change (a * inv m) * m = a
    rw [mul_assoc,TField.inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) d),mul_one]
  have hDq : D * omegaNoteArity (TreeN.succ d) = a + D := by
    change D * (𝟙 + m) = a + D
    rw [left_distrib,mul_one,hDm,add_comm]
  change D * omegaNoteDecay (TreeN.succ d) n + -(D * s) = a * s
  rw [← omegaNoteDecay_subdivision (TreeN.succ d) n]
  change D * (omegaNoteArity (TreeN.succ d) * s) + -(D * s) = a * s
  rw [← mul_assoc,hDq,right_distrib,add_assoc,add_neg_cancel,add_zero]

theorem p3az_base_constant (b : TreeN) : r248Constant b b = inv (natCast (r248Arity b)) := by
  unfold r248Constant
  rw [mul_right_comm,TField.mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) b),one_mul]

theorem p3az_pure_edge_closed (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hd : TreeN.PathLE b d) (π w : R248Word b) (c : Child (r248Arity b)) :
    r164EdgeCoord o (p3bPathProjection o b d π)
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (r248WordIncl b d hd w),c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) *
          (omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth w)) +
            -omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w))))) := by
  rw [p3az_pure_edge_profile o b d hd π w c]
  apply congrArg TreeR.ofQ
  apply congrArg (fun z => r249NormSq b (Word.depth π) * z)
  let P : QStar := inv (natCast (r248Arity b))
  let a : QStar := natCast (TreeN.succ b) * P
  let r := omegaNoteDecay (TreeN.succ b) (Word.depth w)
  let s := omegaNoteDecay (TreeN.succ b) (TreeN.succ (Word.depth w))
  have hp : P*r + -(P*s) = a*s := by
    have he := p3az_weighted_decay_drop b b (Word.depth w)
    rw [p3az_base_constant] at he
    exact he
  have hin : P*(𝟙 + -r) + -(P*(𝟙 + -s)) = -(a*s) := by
    calc
      _ = -(P*r + -(P*s)) := by
        simp only [left_distrib,mul_one,mul_neg,neg_add,neg_neg]
        rw [add_add_add_comm,add_neg_cancel,zero_add]
      _ = _ := congrArg (fun z : QStar => -z) hp
  change (P*(𝟙 + -r) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w)) +
      -(P*(𝟙 + -s) + r248Constant b d * omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth w))) = _
  rw [neg_add,add_add_add_comm,hin,p3az_weighted_decay_drop,add_comm,← mul_neg,← left_distrib]

theorem p3az_exit_edge_closed (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hd : TreeN.PathLE b d) (π : R248Word b) (w : R248Word d) (c : Child (r248Arity d))
    (hf : (omegaSectorScan (r248Arity b) (ArityEmbedding.wordOmega w)).1 = false) :
    r164EdgeCoord o (p3bPathProjection o b d π)
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o π) w,c.idx) =
      TreeR.ofQ (r249NormSq b (Word.depth π) *
        ((natCast (TreeN.succ b) * inv (natCast (r248Arity b))) *
          omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth w)))) := by
  rw [p3az_selected_edge_profile o b d hd π w c]
  have hi : r248Input b (ArityEmbedding.wordOmega (c::w)) = r248Input b (ArityEmbedding.wordOmega w) := by
    unfold r248Input r248Scan
    change inv (natCast (r248Arity b)) * (𝟙 + -omegaNoteDecay (TreeN.succ b)
        (omegaSectorScan (r248Arity b) (c.idx::ArityEmbedding.wordOmega w)).2) = _
    rw [omegaSectorScan_frozen _ _ _ hf]
  rw [hi,neg_add,add_add_add_comm,add_neg_cancel,zero_add]
  change TreeR.ofQ (r249NormSq b (Word.depth π) *
    (r248Constant b d * omegaNoteDecay (TreeN.succ d) (Word.depth w) +
      -(r248Constant b d * omegaNoteDecay (TreeN.succ d) (TreeN.succ (Word.depth w))))) = _
  rw [p3az_weighted_decay_drop]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3az_stage_zero
#print axioms LocalStar.Rootless.p3az_selected_edge_profile
#print axioms LocalStar.Rootless.p3az_profile_factor
#print axioms LocalStar.Rootless.p3az_root_extra_edge
#print axioms LocalStar.Rootless.p3az_pure_edge_profile

#print axioms LocalStar.Rootless.p3az_root_omitted
#print axioms LocalStar.Rootless.p3az_root_support_bound
#print axioms LocalStar.Rootless.p3az_deep_support_bound
#print axioms LocalStar.Rootless.p3az_weighted_decay_drop
#print axioms LocalStar.Rootless.p3az_base_constant
#print axioms LocalStar.Rootless.p3az_pure_edge_closed
#print axioms LocalStar.Rootless.p3az_exit_edge_closed
