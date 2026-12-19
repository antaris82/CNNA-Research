import Phase3_0220.CL218StarOverlap
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source candidates/CL-218/38478761abf844c7b46ccdbe631ab090/CrossCouplingDraft.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218CrossCoupling; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.CrossCoupling
open Energy FTree Ground StarOverlap

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "C" => r164EdgeCoord

theorem pair_zero (o : N) (b : TreeN) (c : Child (r248Arity b)) (y : H o)
    (hy : ∀ w : R248Word b, ∀ j : Child (r248Arity b),
      C o y (omegaSelectedWordNode TreeN.zero o w,j.idx) = 𝟘) :
    B o (r249Eta o b [c]) y = 𝟘 := by
    let x := r249Eta o b [c]
    let u := (omegaHaarNamedEnergyCompletion_pinned o x).potential
    let v := (omegaHaarNamedEnergyCompletion_pinned o y).potential
    have hz : ∀ l, omegaRealPrimitiveCross l u v = 𝟘 := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        change omegaRealEdgeDrop u e * omegaRealEdgeDrop v e + omegaRealPrimitiveCross l u v = 𝟘
        rw [ih,add_zero]
        have hh (hn : omegaRealEdgeDrop u e * omegaRealEdgeDrop v e ≠ 𝟘) : False := by
          have he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero o (r248Arity b) n) := by
            intro n he
            obtain ⟨w,j,_,rfl⟩ := omegaSectorEdgeCut_member _ _ _ _ _ he
            apply hn
            change _ * omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned o y).potential
              (omegaSelectedWordNode TreeN.zero o w,j.idx) = _
            rw [← r164EdgeCoord_drop o y,hy,mul_zero]
          apply hn
          have hs := omegaHaarCompletion_reminimize_omittedEdge_zero o (r249Base o b)
            (r249Eta o b [c]) e he
          rw [r249_eta_fixed] at hs
          exact (congrArg (fun z => z * omegaRealEdgeDrop v e) hs).trans (zero_mul _)
        apply TreeR.le_antisymm
        · exact TreeR.le_of_not_lt (fun h => hh (fun e => TreeR.lt_irrefl _ (e ▸ h)))
        · exact TreeR.le_of_not_lt (fun h => hh (fun e => TreeR.lt_irrefl _ (e ▸ h)))
    have hc := omegaHaarCompletion_pair_converges o x y
    change TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) u v) _ at hc
    rw [show (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) u v) = fun _ : TreeN => 𝟘 from
      funext (fun n => hz (omegaEdgeExhaustion n))] at hc
    exact TreeR.limit_unique hc (omegaRealConverges_constant 𝟘)

abbrev rho (b : TreeN) := r249M b * inv (r249P b)

theorem pure (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (i : Child (r248Arity b)) (t w : R248Word b) (j : Child (r248Arity b)) :
    C o (r249Profile o b d hd (i::t))
      (omegaSelectedWordNode TreeN.zero (omegaSelectedWordNode TreeN.zero o (i::t)) w,j.idx) =
      ofQ (rho b * (omegaNoteDecay d.succ (Word.depth w).succ + -omegaNoteDecay b.succ (Word.depth w).succ)) := by
    have hh := p3az_pure_edge_closed o b d hd (i::t) w j
    rw [p3d_actual_projection_profile o b d hd,r164EdgeCoord,omegaHaarCompletion_pair_scale_left,
      TreeR.ofQ_mul] at hh
    have hv := congrArg (fun z => r249CK b (i::t) * z) hh
    rw [← mul_assoc,← mul_assoc (r249CK b (i::t)),r249C_kappa,one_mul,one_mul] at hv
    unfold omegaSelectedWordNode at hv
    rw [r248C_wordOmega_incl] at hv
    exact hv

theorem off (o : N) (b d : TreeN) (hd : TreeN.PathLE b d) (t : R248Word b) (z : N) (j : TreeN)
    (hz : ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o t) z) :
    C o (r249Profile o b d hd t) (z,j) = 𝟘 := by
    rw [← r249_profile_fixed o b d hd t,r164EdgeCoord_drop]
    apply omegaHaarCompletion_reminimize_omittedEdge_zero
    intro n hn
    exact hz (r227_cut_parent_in_cone _ _ n _ hn)

def cut (o : N) (b d m : TreeN) (c : Child (r248Arity b)) (i : Child (r248Arity d)) :=
    (⟨omegaStep TreeN.zero (omegaStep TreeN.zero o c.idx) i.idx,m⟩ : OmegaHaarAnchorIndex)

theorem projected (o : N) (b d m : TreeN) (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m)
    (c : Child (r248Arity b)) (i : Child (r248Arity d)) :
    P o (cut o b d m c i) (childMode o b d c i) =
      r249Profile o d m hm [i,liftChild b d hd c] := by
    have he := r248C_project_ancestor o (omegaStep TreeN.zero o c.idx) d m hm (r249Amplitude d i)
      (r249_amp_balanced d i) i []
    rw [r249_coeff_normalized,r249_coeff_nil,r249_amp_selected,ofQ_one,omegaHaarCompletion_scale_one] at he
    exact he

theorem ancestor (o : N) (b m : TreeN) (hm : TreeN.PathLE b m)
    (c i : Child (r248Arity b)) :
    B o (r249Eta o b [c]) (r249Profile o b m hm [i,c]) =
        ofQ (inv (r249P b)) * ofQ (r248CEnergy b m) := by
    have he := r249_profile_ancestor_pair o b m hm [i] c [] (r249Amplitude b c) (r249_amp_balanced b c)
    unfold r249Coeff at he
    rw [r249_amp_selected,one_mul] at he
    change _ = ofQ (inv (r249P b) * 𝟙) * _ at he
    rw [mul_one] at he
    rw [omegaHaarCompletion_pair_comm,r249_eta_cons]
    change B o _ (omegaHaarCompletion_add o (S o _ (omegaHaarCompletion_zero o)) _) = _
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    exact he

theorem old (o : N) (b d m : TreeN) (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m)
    (c i : Child (r248Arity b)) :
    ofQ (rho b) * B o (r249Eta o b [c])
      (P o (cut o b d m c (liftChild b d hd i)) (childMode o b d c (liftChild b d hd i))) =
      ofQ (rho d) * (ofQ (inv (r249P b)) * ofQ (r248CEnergy b m) +
        -(ofQ (inv (r249P b)) * ofQ (r248CEnergy b d))) := by
    let h := TreeN.le_trans hd hm
    let a := liftChild b d hd i
    let k := liftChild b d hd c
    let y := D o (S o (ofQ (rho b)) (r249Profile o d m hm [a,k]))
        (S o (ofQ (rho d)) (D o (r249Profile o b m h [i,c]) (r249Profile o b d hd [i,c])))
    have hy : B o (r249Eta o b [c]) y = 𝟘 := by
      apply pair_zero
      intro w j
      let z := omegaSelectedWordNode TreeN.zero o w
      let t := omegaSelectedWordNode TreeN.zero o [i,c]
      letI := omegaConeDecidable t z
      unfold y r164EdgeCoord
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_difference_left]
      change ofQ (rho b) * C o (r249Profile o d m hm [a,k]) (z,j.idx) +
        -(ofQ (rho d) * (C o (r249Profile o b m h [i,c]) (z,j.idx) +
         -C o (r249Profile o b d hd [i,c]) (z,j.idx))) = 𝟘
      by_cases hz : OmegaInCone TreeN.zero t z
      · obtain ⟨l,hl⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o [i,c] w).mp hz
        have hx : z = omegaSelectedWordNode TreeN.zero t l := by
          unfold z t
          rw [hl,omegaSelectedWordNode_appL]
        have e := pure o d m hm a [k] (r248WordIncl b d hd l) (liftChild b d hd j)
        rw [r248_word_depth] at e
        unfold omegaSelectedWordNode at e
        rw [r248C_wordOmega_incl] at e
        change C o (r249Profile o d m hm [a,k]) (omegaSelectedWordNode TreeN.zero t l,j.idx) = _ at e
        rw [hx,e,pure o b m h i [c] l j,pure o b d hd i [c] l j,← ofQ_neg,← ofQ_add,
          ← mul_neg (rho b),← left_distrib,← ofQ_mul,← ofQ_mul]
        rw [neg_add,neg_neg,add_add_add_comm,neg_add_cancel,add_zero,mul_left_comm,add_neg_cancel]
      · rw [off o d m hm [a,k] z j.idx hz,off o b m h [i,c] z j.idx hz,
          off o b d hd [i,c] z j.idx hz,mul_zero,neg_zero,add_zero,mul_zero,neg_zero,add_zero]
    unfold y at hy
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        ancestor,ancestor] at hy
    rw [projected o b d m hd hm]
    exact eq_of_add_neg_eq_zero hy

theorem member (b d : TreeN) (hd : TreeN.PathLE b d)
    (i : Child (r248Arity d)) (w : R248Word b)
    (hw : InL i (r248WordIncl b d hd w)) : TreeN.PathLT i.idx (r248Arity b) := by
    induction w with
    | nil => cases hw
    | cons j w ih =>
      change i = liftChild b d hd j ∨ InL i (r248WordIncl b d hd w) at hw
      rcases hw with rfl | hh
      · exact j.lt
      · exact ih hh

theorem fresh (o : N) (b d m : TreeN) (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m)
    (c : Child (r248Arity b)) (i : Child (r248Arity d)) (hi : ¬ TreeN.PathLT i.idx (r248Arity b)) :
    B o (r249Eta o b [c]) (P o (cut o b d m c i) (childMode o b d c i)) = 𝟘 := by
    rw [projected o b d m hd hm]
    apply pair_zero
    intro w j
    apply off
    intro h
    have hh : omegaSelectedWordNode TreeN.zero o (r248WordIncl b d hd w) =
        omegaSelectedWordNode TreeN.zero o w := by
      unfold omegaSelectedWordNode
      rw [r248C_wordOmega_incl]
    rw [← hh] at h
    obtain ⟨l,hl⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o [i,liftChild b d hd c]
      (r248WordIncl b d hd w)).mp h
    apply hi
    apply member b d hd i w
    rw [hl]
    exact inL_appL_right l (Or.inl rfl)

theorem split (b d : TreeN) :
    r248CEnergy b d = rho b * inv (r249P b) * (𝟙 + -(r249M b * inv (r249M d))) := by
    have hm : r249M d ≠ 𝟘 := TField.natCast_succ_ne_zero d
    have he : r249P d + -r249P b = r249M d + -r249M b := by
      rw [← r249_p_minus_one,← r249_p_minus_one,neg_add,neg_neg,add_add_add_comm,
        neg_add_cancel,add_zero]
    rw [gap_factor,he]
    change rho b * inv (r249M d) * _ = _
    rw [mul_comm (r249M d + -r249M b),mul_mul_mul_comm,mul_comm (inv (r249M d)),right_distrib,neg_mul,TField.mul_inv_cancel' hm]

theorem delta (b d m : TreeN) :
    r248CEnergy b m + -r248CEnergy b d =
      rho b * rho b * (inv (r249M d) + -inv (r249M m)) := by
    rw [split,split,← mul_neg (rho b * inv (r249P b)),← left_distrib,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,
      add_comm (-(r249M b * inv (r249M m))),← mul_neg,← left_distrib,← mul_assoc,
      mul_assoc (rho b),mul_comm (inv (r249P b)) (r249M b)]

theorem scalar (b d m : TreeN) :
    rho d * (inv (r249P b) * r248CEnergy b m + -(inv (r249P b) * r248CEnergy b d)) =
      rho b * (rho b * inv (r249P b) * (inv (r249P d) * (𝟙 + -(r249M d * inv (r249M m))))) := by
    have hm : r249M d ≠ 𝟘 := TField.natCast_succ_ne_zero d
    have hh : rho d * (inv (r249M d) + -inv (r249M m)) =
        inv (r249P d) * (𝟙 + -(r249M d * inv (r249M m))) := by
      unfold rho
      rw [mul_comm (r249M d),mul_assoc,left_distrib (r249M d),TField.mul_inv_cancel' hm,mul_neg]
    rw [← mul_neg,← left_distrib,delta,← hh,mul_left_comm,mul_left_comm (rho d),
      mul_left_comm (inv (r249P b)),mul_assoc (rho b) (rho b),mul_assoc (rho b) (inv (r249P b))]

theorem old_closed (o : N) (b d m : TreeN) (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m)
    (c i : Child (r248Arity b)) :
    B o (r249Eta o b [c])
      (P o (cut o b d m c (liftChild b d hd i)) (childMode o b d c (liftChild b d hd i))) =
      ofQ (rho b * inv (r249P b) * (inv (r249P d) * (𝟙 + -(r249M d * inv (r249M m))))) := by
    have hn : ofQ (rho b) ≠ 𝟘 := by
      intro he
      rw [← ofQ_zero] at he
      exact TField.mul_ne_zero' (TField.natCast_succ_ne_zero (K := QStar) b)
        (TOField.inv_ne_zero (TField.natCast_succ_ne_zero (K := QStar) b.succ)) (ofQ_injective he)
    apply TreeR.mul_left_cancel_of_ne hn
    rw [old o b d m hd hm,← ofQ_mul,← ofQ_mul,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_mul,scalar]

end LocalStar.Rootless.CrossCoupling
