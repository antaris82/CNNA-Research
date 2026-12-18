import NativeSharpThresholdDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFEventWindow CNNA.PaperFSibling
namespace CNNA.PaperFHalfMiss

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => momentDenominator
local notation "Norm" => r173RotationNorm

theorem positive_normalizer (q : C) (hq : 𝟘 < q.1) :
    ∃ k : F, 𝟘 < k ∧ k*k*Norm q = 𝟙 ∧ r173RotationUnit (M (creal k) q) := by
  have hn : 𝟘 < Norm q := by
    have hh := TreeR.add_le_add_left (q.1*q.1) (c109_mul_self_nonneg q.2)
    rw [add_zero] at hh
    exact TreeR.lt_of_lt_of_le (TreeR.mul_pos hq hq) hh
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hn)
  have hdpos : 𝟘 < d := by
    apply c109_pos_of_mul_pos hn
    rw [mul_comm,hd]
    exact TreeR.zero_lt_one
  let k := r84C_sqrtR d
  have hk : k*k = d := r84C_sqrtR_square d (TreeR.le_of_lt hdpos)
  have hkpos : 𝟘 < k := by
    have hh : RApart k 𝟘 := apart_of_apart_mul_left (y := k) (Or.inr (by rw [hk]; exact hdpos))
    rcases hh with hn' | hp
    · exact False.elim (TreeR.not_lt_of_le (r84C_sqrtR_nonneg d) hn')
    · exact hp
  have he : k*k*Norm q = 𝟙 := by rw [hk,mul_comm,hd]
  refine ⟨k,hkpos,he,?_⟩
  change Norm (M (creal k) q) = 𝟙
  rw [r173Rotation_norm_mul]
  change Norm (k,𝟘)*Norm q = 𝟙
  rw [c106_scalar_norm,he]

theorem half_angle_identity (q : C) (hq : r173RotationUnit q) :
    let a := cadd U q
    csq a = M (creal (Norm a)) q := by
  dsimp only
  rw [creal_scale]
  change q.1*q.1 + q.2*q.2 = 𝟙 at hq
  have hnorm : Norm (cadd U q) = (𝟙+q.1) + (𝟙+q.1) := by
    change (𝟙+q.1)*(𝟙+q.1) + (𝟘+q.2)*(𝟘+q.2) = _
    rw [zero_add,right_distrib,one_mul,left_distrib,mul_one,add_assoc (𝟙+q.1),add_assoc q.1 (q.1*q.1),hq,add_comm q.1 𝟙]
  rw [hnorm]
  apply Prod.ext
  · change (𝟙+q.1)*(𝟙+q.1) + -((𝟘+q.2)*(𝟘+q.2)) = ((𝟙+q.1)+(𝟙+q.1))*q.1
    rw [zero_add]
    have hq' : 𝟙 + -(q.2*q.2) = q.1*q.1 := by rw [← hq,add_assoc,add_neg_cancel,add_zero]
    let X := PE.var o
    let Y := PE.var (s o)
    have he : (𝟙+q.1)*(𝟙+q.1) + -(q.2*q.2) =
        ((𝟙 + -(q.2*q.2)) + (q.1+q.1)) + q.1*q.1 :=
      polyCheck_sound (lookup [q.1,q.2]) (show polyCheck
        ((PE.one+X)*(PE.one+X) + -(Y*Y)) (((PE.one + -(Y*Y)) + (X+X)) + X*X) = true from by decide +kernel)
    rw [he,hq']
    exact polyCheck_sound (lookup [q.1]) (show polyCheck
      ((X*X + (X+X)) + X*X) (((PE.one+X)+(PE.one+X))*X) = true from by decide +kernel)
  · change (𝟘+q.2)*(𝟙+q.1) + (𝟙+q.1)*(𝟘+q.2) = ((𝟙+q.1)+(𝟙+q.1))*q.2
    rw [zero_add,mul_comm q.2,right_distrib (𝟙+q.1) (𝟙+q.1)]

theorem half_angle_exists (q : C) (hq : r173RotationUnit q) (hp : 𝟘 < q.1) :
    ∃ x : C, r173RotationUnit x ∧ csq x = q := by
  let a := cadd U q
  have ha : 𝟘 < a.1 := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) hp
  obtain ⟨k,_,hn,hx⟩ := positive_normalizer a ha
  have he : M a a = M (creal (Norm a)) q := half_angle_identity q hq
  refine ⟨M (creal k) a,hx,?_⟩
  unfold csq
  rw [c106_mul_four,← creal_mul,he,← r173Rotation_mul_assoc,← creal_mul,hn]
  change M U q = q
  rw [r173Rotation_mul_comm,r173Rotation_mul_one]

theorem denominator_real (b : TreeN) (z : C) (hz : r173RotationUnit z) :
    (D (R b) z).1 = (𝟙 + -R b) + R b*(z.2*z.2 + z.2*z.2) := by
  unfold momentDenominator
  rw [creal_scale]
  change 𝟙 + -(R b*(z.1*z.1 + -(z.2*z.2))) = _
  change z.1*z.1 + z.2*z.2 = 𝟙 at hz
  have he : z.1*z.1 = 𝟙 + -(z.2*z.2) := by rw [← hz,add_assoc,add_neg_cancel,add_zero]
  rw [he,left_distrib,left_distrib,mul_one]
  let X := PE.var o
  let Y := PE.var (s o)
  exact polyCheck_sound (lookup [R b,z.2]) (show polyCheck
    (PE.one + -((X + X*(-(Y*Y))) + X*(-(Y*Y)))) ((PE.one + -X) + X*(Y*Y+Y*Y)) = true from by decide +kernel)

theorem denominator_real_bound (b : TreeN) (z : C) (hz : r173RotationUnit z) :
    𝟘 < 𝟙 + -R b ∧ 𝟙 + -R b ≤ (D (R b) z).1 ∧
    (RApart z.2 𝟘 → 𝟙 + -R b < (D (R b) z).1) := by
  obtain ⟨hr,hr1⟩ := native_outlet_survival_interval b
  rw [denominator_real b z hz]
  have hs := c109_mul_self_nonneg z.2
  have hp := c109_mul_nonneg (TreeR.le_of_lt hr) (c109_add_nonneg hs hs)
  have hh := TreeR.add_le_add_left (𝟙 + -R b) hp
  rw [add_zero] at hh
  refine ⟨(TreeR.pos_iff _).2 hr1,hh,?_⟩
  intro ha
  have hq : 𝟘 < z.2*z.2 := by
    rcases ha with hl | hright
    · have hneg := c109_neg_pos_of_neg hl
      have hpos := TreeR.mul_pos hneg hneg
      rwa [neg_mul,mul_neg,neg_neg] at hpos
    · exact TreeR.mul_pos hright hright
  have hdd := TreeR.mul_pos hr (c109_pos_add hs hq)
  have hfin := TreeR.add_lt_add_right (𝟙 + -R b) hdd
  rwa [zero_add,add_comm (R b * _)] at hfin

theorem balanced_initial (b : TreeN) (z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) :
    ∃ (x : C) (c : F), r173RotationUnit x ∧ M (csq x) v = creal c ∧
      𝟘 < c ∧ c ≤ 𝟙 ∧ (RApart z.2 𝟘 → c < 𝟙) := by
  obtain ⟨hp,hl,hstrict⟩ := denominator_real_bound b z hz
  have hd := TreeR.lt_of_lt_of_le hp hl
  obtain ⟨k,hk,_,hu⟩ := positive_normalizer _ hd
  let q := M (creal k) (D (R b) z)
  have he : q.1 = k * (D (R b) z).1 := by
    unfold q
    rw [creal_scale]
    rfl
  have hq : 𝟘 < q.1 := by rw [he]; exact TreeR.mul_pos hk hd
  obtain ⟨x,hx,hx2⟩ := half_angle_exists q hu hq
  have hbound := (unit_coord_bounds q hu).1
  rw [he] at hbound
  refine ⟨x,k*(𝟙 + -R b),hx,?_,TreeR.mul_pos hk hp,?_,?_⟩
  · rw [hx2]
    unfold q
    rw [r173Rotation_mul_assoc,hv,← creal_mul]
  · exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hk) hl) hbound
  · intro ha
    exact TreeR.lt_of_lt_of_le (TreeR.mul_lt_mul_of_pos_left hk (hstrict ha)) hbound

theorem power_im_divisible (z : C) (n : TreeN) : ∃ k : F, (P (csq z) n).2 = z.2*k := by
  induction n with
  | nil =>
    refine ⟨𝟘,?_⟩
    rw [mul_zero]
    rfl
  | cons d n ih =>
    cases d
    obtain ⟨k,hk⟩ := ih
    let a := P (csq z) n
    refine ⟨(z.1+z.1)*a.1 + (csq z).1*k,?_⟩
    change (P (csq z) (s n)).2 = _
    rw [r240_power_succ]
    change (csq z).2*a.1 + (csq z).1*(P (csq z) n).2 = _
    have hs : (csq z).2 = z.2*(z.1+z.1) := by
      change z.2*z.1+z.1*z.2 = _
      rw [left_distrib,mul_comm z.1 z.2]
    rw [hs,hk,left_distrib z.2 ((z.1+z.1)*a.1) _,mul_assoc,mul_left_comm (csq z).1 z.2]

theorem strict_modulation (y c t : F) (hc : 𝟘 < c) (hle : c ≤ 𝟙)
    (hs : RApart y 𝟘 → c < 𝟙) (ht : t ≤ 𝟙) (hf : ∃ k, t = y*k) : c*t < 𝟙 := by
  rcases TreeR.lt_cotrans t TreeR.zero_lt_one with hpos | hlt
  · obtain ⟨k,hk⟩ := hf
    rw [hk] at hpos
    have ha := apart_of_apart_mul_left (Or.inr hpos)
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hc) ht
    rw [mul_one] at hh
    exact TreeR.lt_of_le_of_lt hh (hs ha)
  · have hh := TreeR.mul_lt_mul_of_pos_left hc hlt
    rw [mul_one] at hh
    exact TreeR.lt_of_lt_of_le hh hle

theorem strict_power_bound (z : C) (hz : r173RotationUnit z) (c : F) (hc : 𝟘 < c) (hle : c ≤ 𝟙)
    (hs : RApart z.2 𝟘 → c < 𝟙) (n : TreeN) :
    c*(P (csq z) n).2 < 𝟙 ∧ c*(-(P (csq z) n).2) < 𝟙 := by
  obtain ⟨k,hk⟩ := power_im_divisible z n
  have hb := (unit_coord_bounds _ (power_unit (csq z) (r173Rotation_mul_unit _ _ hz hz) n)).2.2
  refine ⟨strict_modulation _ _ _ hc hle hs hb.1 ⟨k,hk⟩,strict_modulation _ _ _ hc hle hs hb.2 ⟨-k,?_⟩⟩
  rw [hk,mul_neg]

theorem balanced_finite_imaginary (b : TreeN) (x z v : C) (c : F) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) (he : M (csq x) v = creal c) (n : TreeN) :
    (M (csq x) (outletFiniteMoment (R b) z n)).2 = cl104Pow (R b) n * (c*(-(P (csq z) n).2)) := by
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  rw [outlet_finite_moment_closed _ _ _ _ (TreeR.le_of_lt h0) h1 hz hv,← r173Rotation_mul_assoc,he,
    power_mul,power_real,creal_scale,creal_scale]
  change c * (𝟘 + -(cl104Pow (R b) n * (P (csq z) n).2)) = _
  rw [zero_add,← mul_neg,mul_left_comm c]

theorem strict_under_half (a t : F) (ha : 𝟘 < a) (ht : t < 𝟙) :
    (𝟙 + -a + a*t)*H < H := by
  have hh := TreeR.mul_lt_mul_of_pos_left ha ht
  rw [mul_one] at hh
  have hk := TreeR.add_lt_add_right (𝟙 + -a) hh
  rw [add_comm a,add_assoc,neg_add_cancel,add_zero,add_comm] at hk
  have hr := TreeR.mul_lt_mul_of_pos_left c109_half_pos hk
  rwa [mul_one,mul_comm] at hr

theorem balanced_strict_all (b : TreeN) (x z v : C) (c : F) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) (he : M (csq x) v = creal c)
    (hc : 𝟘 < c) (hle : c ≤ 𝟙) (hs : RApart z.2 𝟘 → c < 𝟙) (n : TreeN) :
    leftSum b x z n < H ∧ rightSum b x z n < H := by
  have htail : 𝟘 < cl104Pow (R b) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons d n ih =>
      cases d
      exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih
  obtain ⟨hpl,hpr⟩ := strict_power_bound z hz c hc hle hs n
  have hf := balanced_finite_imaginary b x z v c hz hv he n
  obtain ⟨hl,hr,_⟩ := outlet_register_prefix (R b) x z n
  unfold leftSum rightSum
  rw [hl,hr,hf]
  refine ⟨strict_under_half _ _ htail hpr,?_⟩
  rw [mul_neg,mul_neg,neg_neg]
  exact strict_under_half _ _ htail hpl

theorem fixed_multiplier_half_miss (b : TreeN) (z : C) (hz : r173RotationUnit z) :
    ∃ (x v : C), r173RotationUnit x ∧ MomentSpec (R b) z v ∧ (M (csq x) v).2 = 𝟘 ∧
      ConvergesTo (leftSum b x z) H ∧ ConvergesTo (rightSum b x z) H ∧
      (∀ n, leftSum b x z n < H ∧ rightSum b x z n < H) ∧
      ¬ Reached (leftSum b x z) H ∧ ¬ Reached (rightSum b x z) H := by
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  obtain ⟨v,hv⟩ := moment_exists _ _ (TreeR.le_of_lt h0) h1 hz
  obtain ⟨x,c,hx,he,hc,hle,hs⟩ := balanced_initial b z v hz hv
  have him : (M (csq x) v).2 = 𝟘 := congrArg Prod.snd he
  have hlim := fixed_register_limit b x z v hz hv
  rw [him,neg_zero,add_zero,one_mul] at hlim
  have hn := balanced_strict_all b x z v c hz hv he hc hle hs
  refine ⟨x,v,hx,hv,him,hlim.1,hlim.2,hn,?_,?_⟩
  · rintro ⟨n,h⟩
    exact TreeR.not_lt_of_le h (hn n).1
  · rintro ⟨n,h⟩
    exact TreeR.not_lt_of_le h (hn n).2

theorem sibling_half_miss (b : TreeN) :
    ∃ x : C, r173RotationUnit x ∧
      ConvergesTo (leftSum b x (siblingPhase b)) H ∧ ConvergesTo (rightSum b x (siblingPhase b)) H ∧
      (∀ n, leftSum b x (siblingPhase b) n < H ∧ rightSum b x (siblingPhase b) n < H) ∧
      ¬ Reached (leftSum b x (siblingPhase b)) H ∧ ¬ Reached (rightSum b x (siblingPhase b)) H := by
  obtain ⟨x,_,hx,_,_,hl,hr,hf,ha,hb⟩ := fixed_multiplier_half_miss b (siblingPhase b) (siblingPhase_unit b)
  exact ⟨x,hx,hl,hr,hf,ha,hb⟩

#print axioms positive_normalizer
#print axioms half_angle_exists
#print axioms balanced_initial
#print axioms strict_power_bound
#print axioms balanced_strict_all
#print axioms fixed_multiplier_half_miss
#print axioms sibling_half_miss
end CNNA.PaperFHalfMiss
