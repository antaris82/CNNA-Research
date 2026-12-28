import ActualEvenDistance
import Phase3_0231.CL229RootLayer
import Phase3_0220.CL218StarOverlap

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ActualQuarterEdge
open SComplex PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "J" k => Child (r248Arity k)
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => r163EdgeUnit
local notation "V" => StarCompression.visible
local notation "E" => StarCompression.star
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def basis {k : TreeN} (j : (J k)) : (J k) → F := fun i => ofQ (pt j i)

def fresh (k : TreeN) : J (s k) := ⟨r248Arity k, TreeN.lt_succ_self _⟩
def freshEdge (p : N) (k : TreeN) (j : (J k)) : OmegaOrientedEdge o :=
    (omegaStep o p j.idx,(fresh k).idx)

theorem eval_visible (p : N) (k : TreeN) (j : (J k)) : V p k (basis j) = r249Eval p k [] j := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold basis StarCompression.visible
    rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j)]

theorem eval_eta (p : N) (k : TreeN) (j : (J k)) : r249Eta p k [j] = r249Eval p k [] j := by
    rw [r249_eta_cons]
    change omegaHaarCompletion_add p (S p _ (Z p)) _ = _
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem fresh_omitted (p : N) (k : TreeN) (j : (J k)) :
    ∀ n, ¬ InL (freshEdge p k j) (omegaSectorEdgeCut o p (r248Arity k) n) := by
    intro n h
    obtain ⟨w,c,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ h
    have hi : r248Arity k = c.idx := congrArg Prod.snd he
    exact TreeN.lt_irrefl _ (hi.symm ▸ c.lt)

theorem fresh_base (p : N) (k : TreeN) (j : (J k)) :
    B p (V p k (basis j)) (U p (freshEdge p k j)) = 𝟘 := by
    rw [← StarCompression.visible_fixed p k (basis j),omegaHaarCompletion_reminimize_selfAdjoint,
      p3dr_omitted_edge_unit p _ _ (fresh_omitted p k j),omegaHaarCompletion_pair_zero_right]

theorem fresh_cut (p : N) (k : TreeN) (j : (J k)) :
    InL (freshEdge p k j) (omegaSectorEdgeCut o (omegaStep o p j.idx) (r248Arity (s k)) TreeN.one) :=
    omegaSectorEdgeCut_contains o (omegaStep o p j.idx) _ _ [] (fresh k) (TreeN.lt_succ_self _)

theorem other_cut_zero (p : N) (k : TreeN) (j i : (J k)) (h : i ≠ j) :
    P p (StarCompression.cut p k (s k) i) (U p (freshEdge p k j)) = Z p := by
    apply p3dr_omitted_edge_unit
    have hd := p3gp_sibling_disjoint p (s k) (s k) i.idx j.idx (fun e => h (Child.ext e))
    rcases hd (freshEdge p k j) with hl | hr
    · exact hl
    · exact False.elim (hr TreeN.one (fresh_cut p k j))

theorem star_fresh (p : N) (k : TreeN) (j : (J k)) :
    E p k (s k) (U p (freshEdge p k j)) = P p (StarCompression.cut p k (s k) j) (U p (freshEdge p k j)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold StarCompression.star StarCompression.family
    rw [p3b_finite_linear_sum_pair]
    have he : (fun i : J k => 𝟙 * B p w (P p (StarCompression.cut p k (s k) i) (U p (freshEdge p k j)))) =
        (fun i : J k => ofQ (pt j i) * B p w (P p (StarCompression.cut p k (s k) j) (U p (freshEdge p k j)))) := by
      funext i
      by_cases h : i = j
      · subst i
        rw [pt_self,ofQ_one]
      · rw [other_cut_zero p k j i h,omegaHaarCompletion_pair_zero_right,mul_zero,pt_ne h,ofQ_zero,zero_mul]
    rw [he,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j)]

theorem star_fresh_read (p : N) (k : TreeN) (j : (J k)) :
    B p (E p k (s k) (V p k (basis j))) (U p (freshEdge p k j)) =
      ofQ ((r249M k*inv (r249P k))*inv (r249P (s k))) := by
    rw [StarCompression.star_pair,star_fresh,← omegaHaarCompletion_reminimize_selfAdjoint,eval_visible,← eval_eta]
    change r164EdgeCoord p (p3bPathProjection p k (s k) [j]) (omegaSelectedWordNode o p [j],(fresh k).idx) = _
    have h := p3az_root_extra_edge p k (s k) (TreeN.le_succ k) [j] (fresh k) (TreeN.lt_irrefl _)
    rw [StarOverlap.one_norm,one_mul] at h
    exact h

theorem eta_fresh (p : N) (k : TreeN) (j : (J k)) :
    B p (ActualEvenDistance.eta p k (s k) (basis j)) (U p (freshEdge p k j)) =
      StarCompression.normalizer k (s k) * ofQ ((r249M k*inv (r249P k))*inv (r249P (s k))) := by
    unfold ActualEvenDistance.eta StarCompression.transfer StarCompression.detail
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      fresh_base,star_fresh_read,mul_zero,zero_add,mul_neg,neg_mul,one_mul,neg_neg]

theorem root_pair (p : N) (k : TreeN) (j : (J k)) :
    B p (V p k (basis j)) (G p (U p (p,j.idx))) = ofQ (𝟙 + -inv (r249P k)) := by
    rw [eval_visible,omegaHaarCompletion_pair_neg_right]
    change -r164EdgeCoord p (r249Block p k [] (r249Amplitude k j)) (p,j.idx) = _
    rw [StarOverlap.block_root p k j _ (r249_amp_balanced k j),r249_amp_selected,one_mul,neg_neg]


theorem normalizer_lower (k : TreeN) : ofQ (r249P k) ≤ StarCompression.normalizer k (s k) := by
    let q := r249P k
    let d := StarCompression.defect k (s k)
    have hp : (𝟘 : Q) < q := TOField.natCast_pos (TreeN.zero_lt_succ _)
    obtain ⟨hu,hv⟩ := StarCompression.strict_gain k (s k) (TreeN.lt_succ_self k)
    have hg : (𝟘 : Q) < 𝟙 + -StarCompression.gain k (s k) := RationalQuarterCrossing.gap_pos _ hv
    have hd : (𝟘 : Q) < d := TOField.mul_pos hu hg
    have hd' : d ≤ StarCompression.gain k (s k) := by
      have hh := TOField.neg_le_neg (TOField.le_of_lt hu)
      rw [neg_zero] at hh
      have hh := TOField.add_le_add_left (𝟙 : Q) hh
      rw [add_zero] at hh
      have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hu) hh
      rw [mul_one] at h
      exact h
    have h := TOField.inv_le_inv hd hd'
    rw [ActualEvenMode.adjacent_gain,AdjacentEvenQuarter.gain,
      TOField.inv_inv' (TOField.ne_of_lt (TOField.mul_pos hp hp)).symm] at h
    have hr := TreeR.ofQ_le_ofQ h
    have hq : (𝟘 : F) ≤ ofQ (q*q) := by rw [← ofQ_zero]; exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.mul_pos hp hp))
    have hq' : (𝟘 : F) ≤ ofQ q := by rw [← ofQ_zero]; exact TreeR.ofQ_le_ofQ (TOField.le_of_lt hp)
    have hs := r84C_sqrtR_unique (ofQ (q*q)) (ofQ q) hq hq' (ofQ_mul q q).symm
    unfold StarCompression.normalizer
    rw [hs]
    exact r85D_sqrt_mono _ _ hq (TreeR.le_trans hq hr) hr

theorem overlap_lower (p : N) (k : TreeN) (j : (J k)) :
    ofQ (r249M k*inv (r249P (s k))) ≤ B p (ActualEvenDistance.eta p k (s k) (basis j)) (U p (freshEdge p k j)) := by
    rw [eta_fresh]
    let q := r249P k
    let r := r249P (s k)
    have hq : (𝟘 : Q) < q := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hr : (𝟘 : Q) < r := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h := TreeR.ofQ_le_ofQ (TOField.mul_nonneg (TOField.mul_nonneg (TOField.natCast_nonneg (s k)) (TOField.le_of_lt (TOField.inv_pos hq))) (TOField.le_of_lt (TOField.inv_pos hr)))
    rw [ofQ_zero] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left h (normalizer_lower k)
    rw [mul_comm _ (ofQ q),mul_comm _ (StarCompression.normalizer k (s k)),← ofQ_mul] at hh
    have he : q*(r249M k*inv q*inv r) = r249M k*inv r := by
      rw [← mul_assoc,mul_left_comm q,← mul_assoc, mul_assoc (r249M k),mul_inv_cancel' (TOField.ne_of_lt hq).symm,mul_one]
    rw [he] at hh
    exact hh

theorem unit_sqdist (p : N) (x y : H p) (hx : B p x x = 𝟙) (hy : B p y y = 𝟙) :
    r73HaarSqDist p x y = (𝟙+𝟙) + -(B p x y+B p x y) := by
    unfold r73HaarSqDist
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hx,hy,
      omegaHaarCompletion_pair_comm p y x]
    let X := PE.var o
    have hc : polyCheck ((PE.one + -X) + -(X + -PE.one)) ((PE.one+PE.one)+ -(X+X)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p x y]) hc

theorem root_sqdist (p : N) (k : TreeN) (j : (J k)) :
    r73HaarSqDist p (V p k (basis j)) (G p (U p (p,j.idx))) = ofQ (inv (r249P k)+inv (r249P k)) := by
    have hx : B p (V p k (basis j)) (V p k (basis j)) = 𝟙 := by rw [eval_visible,r249_eval_unit]
    have hy : B p (G p (U p (p,j.idx))) (G p (U p (p,j.idx))) = 𝟙 := by
      rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,r163EdgeUnit_pair_self]
    rw [unit_sqdist p _ _ hx hy,root_pair,ofQ_add,ofQ_add,ofQ_one,ofQ_neg]
    let X := PE.var o
    have hc : polyCheck ((PE.one+PE.one)+ -((PE.one+-X)+(PE.one+-X))) (X+X) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (inv (r249P k))]) hc

theorem fresh_sqdist (p : N) (k : TreeN) (j : (J k)) :
    r73HaarSqDist p (ActualEvenDistance.eta p k (s k) (basis j)) (U p (freshEdge p k j)) ≤
      ofQ (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (inv (r249P (s k))))) := by
    have hx : B p (ActualEvenDistance.eta p k (s k) (basis j)) (ActualEvenDistance.eta p k (s k) (basis j)) = 𝟙 := by
      rw [(ActualEvenDistance.eta_pair p k (s k) (TreeN.lt_succ_self k) (basis j)).2,eval_visible,r249_eval_unit]
    have hy := r163EdgeUnit_pair_self p (freshEdge p k j)
    rw [unit_sqdist p _ _ hx hy]
    have h := TreeR.add_le_add (overlap_lower p k j) (overlap_lower p k j)
    have hn : -(B p (ActualEvenDistance.eta p k (s k) (basis j)) (U p (freshEdge p k j))+
      B p (ActualEvenDistance.eta p k (s k) (basis j)) (U p (freshEdge p k j))) ≤
      -(ofQ (r249M k*inv (r249P (s k)))+ofQ (r249M k*inv (r249P (s k)))) := by
      change TreeR.RNonneg (_ + -_)
      rw [neg_neg,add_comm]
      exact h
    apply TreeR.le_trans (TreeR.add_le_add_left (𝟙+𝟙) hn)
    let q := r249P (s k)
    have he : r249M k = q + -(𝟙+𝟙) := by
      change r249M k = (𝟙+(𝟙+r249M k)) + -(𝟙+𝟙)
      rw [← add_assoc,add_comm (𝟙+𝟙),add_sub_cancel_right]
    have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (s (s k))
    have hm : r249M k*inv q = 𝟙 + -(inv q+inv q) := by
      rw [he,right_distrib,mul_inv_cancel' hq,neg_mul,right_distrib,one_mul]
    change (𝟙+𝟙) + -(ofQ (r249M k*inv q)+ofQ (r249M k*inv q)) ≤ _
    rw [hm,ofQ_add,ofQ_neg,ofQ_add,ofQ_one]
    unfold AdjacentEvenQuarter.twice
    rw [ofQ_add,ofQ_add]
    have hc : polyCheck ((PE.one+PE.one)+ -((PE.one + -(PE.var o+PE.var o))+(PE.one + -(PE.var o+PE.var o))))
      ((PE.var o+PE.var o)+(PE.var o+PE.var o)) = true := by decide +kernel
    have hpol : (𝟙+𝟙) + -(𝟙 + -(ofQ (inv q)+ofQ (inv q)) + (𝟙 + -(ofQ (inv q)+ofQ (inv q)))) = (ofQ (inv q)+ofQ (inv q))+(ofQ (inv q)+ofQ (inv q)) :=
      polyCheck_sound (ρ := lookup [ofQ (inv q)]) hc
    rw [hpol]
    exact TreeR.le_refl _

end LocalStar.Rootless.ActualQuarterEdge
