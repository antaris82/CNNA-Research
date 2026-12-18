import NativeEventWindowDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFEventWindow
namespace CNNA.PaperFSharpThreshold

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half

def splitPhase (l r : F) : C :=
  (r84C_sqrtR (l * H) + r84C_sqrtR (r * H),
   r84C_sqrtR (l * H) + -r84C_sqrtR (r * H))

theorem double_half (a : F) : (a + a) * H = a := by
  rw [right_distrib,← left_distrib,c109_half_double,mul_one]

theorem doubled_root_weight (l : F) (hl : 𝟘 ≤ l) :
    (r84C_sqrtR (l*H) + r84C_sqrtR (l*H)) * (r84C_sqrtR (l*H) + r84C_sqrtR (l*H)) * H = l := by
  let a := r84C_sqrtR (l*H)
  have he : a*a = l*H := r84C_sqrtR_square _ (c109_mul_nonneg hl (TreeR.le_of_lt c109_half_pos))
  change (a+a)*(a+a)*H = l
  rw [right_distrib a a (a+a),double_half,left_distrib,he,← left_distrib,c109_half_double,mul_one]

theorem splitPhase_weights (l r : F) (hl : 𝟘 ≤ l) (hr : 𝟘 ≤ r) (hs : l + r = 𝟙) :
    r173RotationUnit (splitPhase l r) ∧ responseWeight (splitPhase l r) = l ∧
    complementaryWeight (splitPhase l r) = r := by
  let a := r84C_sqrtR (l*H)
  let d := r84C_sqrtR (r*H)
  let x := splitPhase l r
  have he : x.1+x.2 = a+a := by
    change (a+d)+(a+ -d) = _
    rw [add_add_add_comm,add_neg_cancel,add_zero]
  have hf : x.1+ -x.2 = d+d := by
    change (a+d)+ -(a+ -d) = _
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
  have hl' : ((x.1+x.2)*(x.1+x.2))*H = l := by
    rw [he]
    exact doubled_root_weight l hl
  have hr' : ((x.1+ -x.2)*(x.1+ -x.2))*H = r := by
    rw [hf]
    exact doubled_root_weight r hr
  have hu : r173RotationUnit x := by
    change x.1*x.1 + x.2*x.2 = 𝟙
    rw [← register_quadratic_pythagoras,hl',hr',hs]
  exact ⟨hu,(rotating_register_weight x hu).trans hl',(rotating_complementary_weight x hu).trans hr'⟩

theorem frozen_moment (b : TreeN) : MomentSpec (R b) U U := by
  unfold MomentSpec momentDenominator csq
  rw [r173Rotation_mul_one,r173Rotation_mul_one,r173Rotation_mul_one]
  change (𝟙 + -R b,𝟘 + -(𝟘 : F)) = (𝟙 + -R b,𝟘)
  rw [neg_zero,zero_add]

theorem frozen_register_limits (b : TreeN) (x : C) :
    ConvergesTo (leftSum b x U) (responseWeight x) ∧
    ConvergesTo (rightSum b x U) (complementaryWeight x) := by
  have hr := fixed_register_limit b x U U r173Rotation_one_unit (frozen_moment b)
  rw [r173Rotation_mul_one] at hr
  exact hr

theorem eventual_strict (f : TreeN → F) (t L : F) (ht : t < L) (hf : ConvergesTo f L) :
    ∃ B, ∀ n, TreeN.PathLE B n → t < f n := by
  have hp : 𝟘 < L + -t := (TreeR.pos_iff _).2 ht
  obtain ⟨q,hq1,hq2⟩ := TreeR.exists_rat_between hp
  have hq : (𝟘 : QStar) < q := TreeR.lt_of_ofQ_lt hq1
  obtain ⟨k,hk⟩ := TOField.exists_eps_lt hq
  have ha := TreeR.add_lt_add_right t (TreeR.lt_trans (ofQ_lt_ofQ hk) hq2)
  rw [add_assoc,neg_add_cancel,add_zero,add_comm (ofQ (eps k))] at ha
  obtain ⟨B,hB⟩ := hf k
  refine ⟨B,?_⟩
  intro n hn
  have hh := TreeR.add_lt_add_right (-ofQ (eps k)) (TreeR.lt_of_lt_of_le ha (hB n hn).2)
  rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
  exact hh

theorem simultaneous_frozen_crossing (b : TreeN) (t u : F) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u)
    (hs : t + u < 𝟙) :
    ∃ x : C, r173RotationUnit x ∧ ∃ B, ∀ n, TreeN.PathLE B n →
      t < leftSum b x U n ∧ u < rightSum b x U n := by
  let d := (𝟙 + -(t+u)) * H
  have hgap : 𝟘 < 𝟙 + -(t+u) := (TreeR.pos_iff _).2 hs
  have hd : 𝟘 < d := TreeR.mul_pos hgap c109_half_pos
  have hl := TreeR.add_lt_add_right t hd
  have hr := TreeR.add_lt_add_right u hd
  rw [zero_add] at hl hr
  have hsum : d+t + (d+u) = 𝟙 := by
    rw [add_add_add_comm]
    unfold d
    rw [← left_distrib,c109_half_double,mul_one,add_assoc,neg_add_cancel,add_zero]
  let x := splitPhase (d+t) (d+u)
  obtain ⟨hx,hL,hR⟩ := splitPhase_weights _ _ (TreeR.le_of_lt (TreeR.lt_of_le_of_lt ht hl))
    (TreeR.le_of_lt (TreeR.lt_of_le_of_lt hu hr)) hsum
  obtain ⟨hlc,hrc⟩ := frozen_register_limits b (splitPhase (d+t) (d+u))
  rw [hL] at hlc
  rw [hR] at hrc
  obtain ⟨A,hA⟩ := eventual_strict _ _ _ hl hlc
  obtain ⟨B,hB⟩ := eventual_strict _ _ _ hr hrc
  exact ⟨x,hx,TreeN.maxN A B,fun n hn =>
    ⟨hA n (TreeN.le_of_maxN_le_left hn),hB n (TreeN.le_of_maxN_le_right hn)⟩⟩

theorem no_double_iff (b : TreeN) (t u : F) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    (∀ x z : C, r173RotationUnit x → r173RotationUnit z →
      ¬ (Reached (leftSum b x z) t ∧ Reached (rightSum b x z) u)) ↔ 𝟙 ≤ t + u := by
  constructor
  · intro hn
    apply TreeR.le_of_not_lt
    intro hs
    obtain ⟨x,hx,B,hB⟩ := simultaneous_frozen_crossing b t u ht hu hs
    obtain ⟨hl,hr⟩ := hB B (TreeN.le_refl B)
    exact hn x U hx r173Rotation_one_unit ⟨⟨B,TreeR.le_of_lt hl⟩,⟨B,TreeR.le_of_lt hr⟩⟩
  · intro hs x z hx hz
    exact no_double b x z hx hz t u hs

theorem frozen_phase (x : C) (k : TreeN) : outletPhase x U k = x := by
  have hh : r240Powers U k = U := by
    induction k with
    | nil => rfl
    | cons d n ih =>
      cases d
      change r240Powers U (TreeN.succ n) = U
      rw [r240_power_succ,ih,r173Rotation_mul_one]
  rw [outletPhase,hh,r173Rotation_mul_one]

theorem frozen_weight_finite (b : TreeN) (x : C) (weight : C → F) (n : TreeN) :
    LocalStar.SComplex.sumRL (omegaChildPrefix n)
      (fun k => outletMass (R b) k * weight (outletPhase x U k)) =
        weight x * (𝟙 + -cl104Pow (R b) n) := by
  have he : ∀ k, outletMass (R b) k * weight (outletPhase x U k) = weight x * outletMass (R b) k := by
    intro k
    rw [frozen_phase,mul_comm]
  rw [LocalStar.SComplex.sumRL_congr _ (fun k _ => he k),LocalStar.SComplex.sumRL_mul_left,outlet_mass_prefix]

theorem frozen_strict_below (b : TreeN) (x : C) (weight : C → F) (hp : 𝟘 < weight x) (n : TreeN) :
    LocalStar.SComplex.sumRL (omegaChildPrefix n)
      (fun k => outletMass (R b) k * weight (outletPhase x U k)) < weight x := by
  have htail : 𝟘 < cl104Pow (R b) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons d n ih =>
      cases d
      exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih
  have hd := TreeR.mul_pos hp htail
  have hh := TreeR.add_lt_add_right (-(weight x * cl104Pow (R b) n)) hd
  rw [zero_add,add_neg_cancel] at hh
  have hr := TreeR.add_lt_add_right (weight x) hh
  rw [zero_add,add_comm] at hr
  rw [frozen_weight_finite,left_distrib,mul_one,mul_neg]
  exact hr

theorem frozen_matched_misses (b : TreeN) (t u : F) (ht : 𝟘 < t) (hu : 𝟘 < u) (hs : t + u = 𝟙) :
    let x := splitPhase t u
    r173RotationUnit x ∧ responseWeight x = t ∧ complementaryWeight x = u ∧
    ConvergesTo (leftSum b x U) t ∧ ConvergesTo (rightSum b x U) u ∧
    (∀ n, leftSum b x U n < t ∧ rightSum b x U n < u) ∧
    ¬ Reached (leftSum b x U) t ∧ ¬ Reached (rightSum b x U) u := by
  let x := splitPhase t u
  obtain ⟨hx,hL,hR⟩ := splitPhase_weights t u (TreeR.le_of_lt ht) (TreeR.le_of_lt hu) hs
  have hlim := frozen_register_limits b (splitPhase t u)
  rw [hL,hR] at hlim
  have hleft : 𝟘 < responseWeight x := by rw [hL]; exact ht
  have hright : 𝟘 < complementaryWeight x := by rw [hR]; exact hu
  have hfull : ∀ n, leftSum b x U n < t ∧ rightSum b x U n < u := by
    intro n
    have hl := frozen_strict_below b (splitPhase t u) responseWeight hleft n
    have hr := frozen_strict_below b (splitPhase t u) complementaryWeight hright n
    rw [hL] at hl
    rw [hR] at hr
    exact ⟨hl,hr⟩
  refine ⟨hx,hL,hR,hlim.1,hlim.2,hfull,?_,?_⟩
  · rintro ⟨n,hn⟩
    exact TreeR.not_lt_of_le hn (hfull n).1
  · rintro ⟨n,hn⟩
    exact TreeR.not_lt_of_le hn (hfull n).2

theorem normalize_thresholds (t u : F) (ht : 𝟘 < t) (hu : 𝟘 < u) (hs : 𝟙 ≤ t + u) :
    ∃ a d : F, 𝟘 < a ∧ 𝟘 < d ∧ a ≤ t ∧ d ≤ u ∧ a + d = 𝟙 := by
  have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hs
  obtain ⟨v,hv⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
  have hvp : 𝟘 < v := by
    have hh := TreeR.apart_of_mul_eq_one (x := v) (y := t+u) ((mul_comm _ _).trans hv)
    rcases hh with hn | hpv
    · have hlt := TreeR.mul_lt_mul_of_pos_left hp hn
      rw [hv,mul_zero] at hlt
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) hlt)
    · exact hpv
  have hv1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hvp) hs
  rw [mul_one,mul_comm v,hv] at hv1
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) hv1
  have hr := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hu) hv1
  rw [mul_one] at hl hr
  exact ⟨t*v,u*v,TreeR.mul_pos ht hvp,TreeR.mul_pos hu hvp,hl,hr,(right_distrib t u v).symm.trans hv⟩

theorem frozen_both_miss (b : TreeN) (t u : F) (ht : 𝟘 < t) (hu : 𝟘 < u) (hs : 𝟙 ≤ t + u) :
    ∃ x : C, r173RotationUnit x ∧ ¬ Reached (leftSum b x U) t ∧ ¬ Reached (rightSum b x U) u := by
  obtain ⟨a,d,ha,hd,hL,hR,hsum⟩ := normalize_thresholds t u ht hu hs
  obtain ⟨hx,_,_,_,_,_,hnl,hnr⟩ := frozen_matched_misses b a d ha hd hsum
  refine ⟨splitPhase a d,hx,?_,?_⟩
  · rintro ⟨n,hn⟩
    exact hnl ⟨n,TreeR.le_trans hL hn⟩
  · rintro ⟨n,hn⟩
    exact hnr ⟨n,TreeR.le_trans hR hn⟩

theorem no_universal_exactly_one (b : TreeN) (t u : F) (ht : 𝟘 < t) (hu : 𝟘 < u) :
    ¬ (∀ x z : C, r173RotationUnit x → r173RotationUnit z →
      (Reached (leftSum b x z) t ∨ Reached (rightSum b x z) u) ∧
      ¬ (Reached (leftSum b x z) t ∧ Reached (rightSum b x z) u)) := by
  intro hall
  have hs := (no_double_iff b t u (TreeR.le_of_lt ht) (TreeR.le_of_lt hu)).1
    (fun x z hx hz => (hall x z hx hz).2)
  obtain ⟨x,hx,hL,hR⟩ := frozen_both_miss b t u ht hu hs
  exact (hall x U hx r173Rotation_one_unit).1.elim hL hR

#print axioms splitPhase_weights
#print axioms simultaneous_frozen_crossing
#print axioms no_double_iff
#print axioms frozen_matched_misses
#print axioms frozen_both_miss
#print axioms no_universal_exactly_one

end CNNA.PaperFSharpThreshold
