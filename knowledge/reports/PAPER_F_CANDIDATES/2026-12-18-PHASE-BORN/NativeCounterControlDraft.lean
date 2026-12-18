import NativeBinaryPhaseCounterDraft
import NativeSamplingMomentDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex
open CNNA.PaperFNativeBinary CNNA.PaperFNativeSampling
namespace CNNA.PaperFCounterControl

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "cn" => (natCast : TreeN → Q)

def normalizer (n : TreeN) : F := ofQ (inv (cn (s n)))

def prefixMean (w : TreeN → F) (n : TreeN) : F :=
    normalizer n * sumRL (omegaChildPrefix (s n)) w

theorem normalizer_spec (n : TreeN) : normalizer n * ofQ (cn (s n)) = 𝟙 := by
  unfold normalizer
  rw [← ofQ_mul, inv_mul_cancel' (LocalStar.ne_zero_of_pos (TOField.natCast_pos
    (TreeN.zero_lt_succ n))), ofQ_one]

theorem normalizer_zero : TreeR.ConvergesTo normalizer 𝟘 := by
  intro k
  refine ⟨twoPow k,?_⟩
  intro n hn
  have hp : cn (twoPow k) ≤ cn (s n) :=
    TOField.natCast_le (TreeN.le_trans hn (TreeN.le_succ n))
  unfold normalizer
  constructor
  · rw [zero_add]
    exact ofQ_le_ofQ (TOField.inv_le_inv (natCast_twoPow_pos k) hp)
  · rw [← ofQ_add,← ofQ_zero]
    exact ofQ_le_ofQ (c109_q_add_nonneg
      (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ n))))
      (TOField.le_of_lt (eps_pos k)))

theorem constant_sum (x : F) (n : TreeN) :
    sumRL (omegaChildPrefix n) (fun _ => x) = ofQ (cn n)*x := by
  induction n with
  | nil =>
    change 𝟘 = ofQ (𝟘 : Q)*x
    rw [ofQ_zero,zero_mul]
  | cons d n ih =>
    cases d
    change x + sumRL (omegaChildPrefix n) (fun _ => x) = ofQ (𝟙 + cn n)*x
    rw [ih,ofQ_add,ofQ_one,right_distrib,one_mul]

theorem constant_mean (x : F) (n : TreeN) : prefixMean (fun _ => x) n = x := by
  rw [prefixMean,constant_sum,← mul_assoc,normalizer_spec,one_mul]

theorem square_rotation_inverse (z : C) (hz : r173RotationUnit z)
    (hy : TreeR.RApart z.2 𝟘) : ∃ I : C, M I (csub U (csq z)) = U := by
  have h2 : (𝟘 : F) < z.2*z.2 := by
    rcases hy with h | h
    · have hp := TreeR.add_lt_add_right (-z.2) h
      rw [add_neg_cancel,zero_add] at hp
      have hh := TreeR.mul_pos hp hp
      rwa [neg_mul_neg] at hh
    · exact TreeR.mul_pos h h
  have he : (csub U (csq z)).1 = z.2*z.2+z.2*z.2 := by
    change 𝟙 + -(z.1*z.1+ -(z.2*z.2)) = _
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    rw [← hz,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
  have hp : (𝟘 : F) < (csub U (csq z)).1 := by
    rw [he]
    have hh := TreeR.add_lt_add_right (z.2*z.2) h2
    rw [zero_add] at hh
    exact TreeR.lt_trans h2 hh
  have hd : (𝟘 : F) < r173RotationNorm (csub U (csq z)) := by
    have hh := TreeR.add_le_add_left ((csub U (csq z)).1*(csub U (csq z)).1)
      (omegaReal_square_nonneg (csub U (csq z)).2)
    rw [add_zero] at hh
    exact TreeR.lt_of_lt_of_le (TreeR.mul_pos hp hp) hh
  obtain ⟨d,hdi⟩ := TreeR.exists_inv_of_apart (Or.inr hd)
  refine ⟨M (creal d) (r173RotationInv (csub U (csq z))),?_⟩
  rw [r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv _),c106_mul_conj]
  change M (creal d) (creal (r173RotationNorm (csub U (csq z)))) = _
  rw [← creal_mul,mul_comm,hdi]
  rfl

theorem unit_power_mean (q I : C) (hq : r173RotationUnit q)
    (hi : M I (csub U q) = U) :
    CConverges (fun n => M (creal (normalizer n)) (sumPower q (s n))) czero := by
  have hb : ∀ n, (P q (s n)).1 ≤ 𝟙 ∧ -(P q (s n)).1 ≤ 𝟙 ∧
      (P q (s n)).2 ≤ 𝟙 ∧ -(P q (s n)).2 ≤ 𝟙 :=
    fun n => unit_coord_bounds _ (power_unit q hq (s n))
  have hr := converges_bounded_mul_zero normalizer (fun n => (P q (s n)).1)
    normalizer_zero (fun n => ⟨(hb n).1,(hb n).2.1⟩)
  have ht := converges_bounded_mul_zero normalizer (fun n => (P q (s n)).2)
    normalizer_zero (fun n => ⟨(hb n).2.2.1,(hb n).2.2.2⟩)
  have h1 := TreeR.converges_add normalizer_zero (TreeR.converges_neg hr)
  have h2 := TreeR.converges_neg ht
  rw [neg_zero,add_zero] at h1
  rw [neg_zero] at h2
  have h3 : CConverges (fun n => M (creal (normalizer n)) (csub U (P q (s n)))) czero := by
    have he : (fun n => M (creal (normalizer n)) (csub U (P q (s n)))) =
        (fun n => (normalizer n + -(normalizer n*(P q (s n)).1),
          -(normalizer n*(P q (s n)).2))) := by
      funext n
      rw [creal_scale]
      change (normalizer n*(𝟙 + -(P q (s n)).1),normalizer n*(𝟘 + -(P q (s n)).2)) = _
      rw [left_distrib,mul_one,mul_neg,zero_add,mul_neg]
    rw [he]
    exact ⟨h1,h2⟩
  have h4 := cconverges_const_mul I _ _ h3
  have he : (fun n => M I (M (creal (normalizer n)) (csub U (P q (s n))))) =
      (fun n => M (creal (normalizer n)) (sumPower q (s n))) := by
    funext n
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm I,r173Rotation_mul_assoc,
      ← geometric_prefix,← r173Rotation_mul_assoc I,hi,r173Rotation_mul_comm U,r173Rotation_mul_one]
  rw [he,cmul_zero] at h4
  exact h4

theorem fixed_rotation_mean (z : C) (hz : r173RotationUnit z)
    (hy : TreeR.RApart z.2 𝟘) :
    TreeR.ConvergesTo (prefixMean (fun k => responseWeight (P z k))) c109Half := by
  obtain ⟨I,hi⟩ := square_rotation_inverse z hz hy
  have h := unit_power_mean (csq z) I (r173Rotation_mul_unit _ _ hz hz) hi
  have h2 : TreeR.ConvergesTo (fun n => normalizer n*(sumPower (csq z) (s n)).2) 𝟘 := by
    have he : (fun n => (M (creal (normalizer n)) (sumPower (csq z) (s n))).2) =
        (fun n => normalizer n*(sumPower (csq z) (s n)).2) := by
      funext n
      rw [creal_scale]
      rfl
    rw [← he]
    exact h.2
  have h3 := TreeR.converges_mul (TreeR.converges_add
    (omegaRealConverges_constant (𝟙 : F)) h2) (omegaRealConverges_constant c109Half)
  rw [add_zero,one_mul] at h3
  have he : prefixMean (fun k => responseWeight (P z k)) =
      (fun n => (𝟙 + normalizer n*(sumPower (csq z) (s n)).2)*c109Half) := by
    funext n
    have hl := finite_weighted_response_unnormalized (omegaChildPrefix (s n))
      (fun _ => 𝟙) (P z)
    have hh : (fun k => M (creal 𝟙) (csq (P z k))) = P (csq z) := by
      funext k
      change M U (M (P z k) (P z k)) = P (M z z) k
      rw [r173Rotation_mul_comm U,r173Rotation_mul_one,power_mul]
    simp only [one_mul] at hl
    rw [hh,constant_sum,mul_one] at hl
    unfold prefixMean
    rw [hl,← mul_assoc,left_distrib,normalizer_spec]
    rfl
  rw [he]
  exact h3


theorem normalized_carry_zero (r : TreeN → F)
    (hr : ∀ n, 𝟘 ≤ r n ∧ r n ≤ 𝟙) :
    TreeR.ConvergesTo (fun n => normalizer n * r (s n)) 𝟘 := by
  apply converges_bounded_mul_zero normalizer _ normalizer_zero
  intro n
  have hh : -(r (s n)) ≤ 𝟘 := by
    rw [TreeR.le_def,neg_neg,zero_add]
    have ht := (hr (s n)).1
    rwa [TreeR.le_def,neg_zero,add_zero] at ht
  exact ⟨(hr (s n)).2,TreeR.le_trans hh (TreeR.le_of_lt TreeR.zero_lt_one)⟩

theorem bounded_ledger_rate (w : TreeN → F) (Cumulative : TreeN → TreeN)
    (r : TreeN → F) (seed L : F)
    (hl : ∀ n, ofQ (cn (Cumulative n)) + r n = seed + sumRL (omegaChildPrefix n) w)
    (hr : ∀ n, 𝟘 ≤ r n ∧ r n ≤ 𝟙) (hw : TreeR.ConvergesTo (prefixMean w) L) :
    TreeR.ConvergesTo (fun n => normalizer n * ofQ (cn (Cumulative (s n)))) L := by
  have hs := TreeR.converges_mul normalizer_zero (omegaRealConverges_constant seed)
  have hc := TreeR.converges_add (TreeR.converges_add hs hw)
    (TreeR.converges_neg (normalized_carry_zero r hr))
  rw [zero_mul,zero_add,neg_zero,add_zero] at hc
  have he : (fun n => normalizer n * ofQ (cn (Cumulative (s n)))) =
      (fun n => normalizer n * seed + prefixMean w n + -(normalizer n * r (s n))) := by
    funext n
    rw [prefixMean,← left_distrib,← hl,left_distrib,add_assoc,add_neg_cancel,add_zero]
  rw [he]
  exact hc

theorem binary_weight_average (c : Child (r248Arity o)) :
    TreeR.ConvergesTo (prefixMean (fun k => eval (weight k))) c109Half := by
  have hy : 𝟘 < (ffFoilAdjacentCoord o).2 := by
    rw [binary_second c]
    apply TreeR.mul_pos _ r162SqrtSevenReal_pos
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ quarter_pos
  have he : (fun k => eval (weight k)) =
      (fun k => responseWeight (P (ffFoilAdjacentCoord o) k)) := by
    funext k
    rw [← phase_power c,rotating_register_weight _ (phase_unit c k)]
    exact weight_square c k
  rw [he]
  exact fixed_rotation_mean _ (c109_coord_unit o c) (Or.inr hy)

theorem weight_prefix_sum (w : TreeN → Quad) (n : TreeN) :
    eval (weightPrefix w n) = sumRL (omegaChildPrefix n) (fun k => eval (w k)) := by
  induction n with
  | nil =>
    change eval (qconst 𝟘) = 𝟘
    rw [eval_const,ofQ_zero]
  | cons d n ih =>
    cases d
    change eval (qadd (weightPrefix w n) (w n)) =
      eval (w n) + sumRL (omegaChildPrefix n) (fun k => eval (w k))
    rw [eval_add,ih,add_comm]

theorem binary_count_average (c : Child (r248Arity o)) (seed : Q)
    (hs : 𝟘 ≤ seed ∧ seed ≤ 𝟙) :
    TreeR.ConvergesTo (fun n => normalizer n * ofQ (cn (run seed weight (s n)).1)) c109Half := by
  apply bounded_ledger_rate (fun k => eval (weight k)) (fun k => (run seed weight k).1)
    (fun k => eval (run seed weight k).2) (ofQ seed) c109Half
  · intro n
    rw [run_ledger,weight_prefix_sum]
  · exact run_bounds seed weight hs (fun k => (weights_bounds c k).1)
  · exact binary_weight_average c

theorem carried_pair_averages (c : Child (r248Arity o)) (seed : Q)
    (hs : seed = quarterQ ∨ seed = threeQuarterQ) :
    TreeR.ConvergesTo (fun n => normalizer n * ofQ (cn (run seed weight (s n)).1)) c109Half ∧
    TreeR.ConvergesTo (fun n =>
      normalizer n * ofQ (cn (run (𝟙 + -seed) counterWeight (s n)).1)) c109Half := by
  have hb : 𝟘 ≤ seed ∧ seed ≤ 𝟙 := by
    rcases hs with rfl | rfl
    · exact ⟨TOField.le_of_lt quarter_pos,TOField.le_of_lt quarter_lt_one⟩
    · exact ⟨TOField.le_of_lt threeQuarter_pos,TOField.le_of_lt threeQuarter_lt_one⟩
  have h := binary_count_average c seed hb
  refine ⟨h,?_⟩
  have hr := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg h)
  have hh : 𝟙 + -c109Half = c109Half := by
    rw [← c109_half_double,add_assoc,add_neg_cancel,add_zero]
  rw [hh] at hr
  have he : (fun n => 𝟙 + -(normalizer n * ofQ (cn (run seed weight (s n)).1))) =
      (fun n => normalizer n * ofQ (cn (run (𝟙 + -seed) counterWeight (s n)).1)) := by
    funext n
    have hg := congrArg (fun k => normalizer n * ofQ (cn k)) (total_counts seed hs (s n))
    rw [natCast_add,ofQ_add,left_distrib,normalizer_spec] at hg
    rw [← hg,add_right_comm,add_neg_cancel,zero_add]
  rw [he] at hr
  exact hr

def resetLabel (seed : Q) (w : TreeN → Quad) (n : TreeN) : TreeN :=
  (countStep (qconst seed) (w n)).1

theorem reset_low (seed : Q) (w : TreeN → Quad) (n : TreeN)
    (hl : ofQ seed + eval (w n) < 𝟙) : resetLabel seed w n = o := by
  have hh : ¬ (𝟙 ≤ eval (qadd (qconst seed) (w n))) := by
    rw [eval_add,eval_const]
    exact fun h => TreeR.not_lt_of_le h hl
  unfold resetLabel countStep
  rw [ite_eq_right hh]

theorem reset_high (seed : Q) (w : TreeN → Quad) (n : TreeN)
    (hl : 𝟙 ≤ ofQ seed + eval (w n)) : resetLabel seed w n = TreeN.one := by
  have hh : 𝟙 ≤ eval (qadd (qconst seed) (w n)) := by
    rw [eval_add,eval_const]
    exact hl
  unfold resetLabel countStep
  rw [ite_eq_left hh]

theorem initial_labels_differ :
    (run quarterQ weight TreeN.one).1 = o ∧
    (run threeQuarterQ weight TreeN.one).1 = TreeN.one := by
  have hw : eval (weight o) = ofQ halfQ := by
    change ofQ halfQ + ofQ ((𝟙 : Q)*𝟘)*r162SqrtSevenReal = _
    rw [one_mul,ofQ_zero,zero_mul,add_zero]
  constructor
  · change resetLabel quarterQ weight o = o
    apply reset_low
    rw [hw,← ofQ_add,← ofQ_one]
    exact ofQ_lt_ofQ threeQuarter_lt_one
  · change resetLabel threeQuarterQ weight o = TreeN.one
    apply reset_high
    rw [hw,← ofQ_add,← ofQ_one]
    apply ofQ_le_ofQ
    unfold threeQuarterQ
    rw [add_assoc,half_double]
    have hh := TOField.add_le_add_right (𝟙 : Q) (TOField.le_of_lt quarter_pos)
    rwa [zero_add] at hh


theorem eventually_fixed_mean (z : TreeN → C)
    (hz : ∀ b, r173RotationUnit (z b))
    (hslow : CConverges (fun b => M (creal (scaleArity b)) (csub (z b) U))
      (𝟘,ofQ fourQ)) :
    ∃ B, ∀ b, TreeN.PathLE B b → 𝟘 < (z b).2 ∧
      TreeR.ConvergesTo (prefixMean (fun k => responseWeight (P (z b) k))) c109Half := by
  obtain ⟨B,hB⟩ := hslow.2 o
  refine ⟨B,?_⟩
  intro b hb
  have hh := (hB b hb).2
  change ofQ fourQ ≤ (M (creal (scaleArity b)) (csub (z b) U)).2 + ofQ (eps o) at hh
  rw [creal_scale,eps_zero,ofQ_one] at hh
  change ofQ fourQ ≤ scaleArity b*((z b).2+ -𝟘)+𝟙 at hh
  rw [neg_zero,add_zero] at hh
  have h4 : (𝟙 : F) < ofQ fourQ := by
    rw [← ofQ_one]
    apply ofQ_lt_ofQ
    have ha : (𝟙 : Q) < twoQ := TOField.lt_add_of_pos_right TOField.zero_lt_one
    have ht := TOField.mul_lt_mul_of_pos_left c109_two_pos ha
    rw [mul_one] at ht
    exact TOField.lt_trans ha ht
  have hp := TreeR.add_lt_add_right (-𝟙) (TreeR.lt_of_lt_of_le h4 hh)
  rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hp
  have ht : (𝟘 : F) < ofQ (c109T b*c109T b) := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos (c109_t_pos b) (c109_t_pos b))
  have hi : ofQ (c109T b*c109T b)*scaleArity b = 𝟙 := by
    rw [mul_comm,scaleArity,← ofQ_mul]
    have he : (r249P b*r249P b)*(c109T b*c109T b) =
        (r249P b*c109T b)*(r249P b*c109T b) := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [r249P b,c109T b])
        (show polyCheck ((X*X)*(Y*Y)) ((X*Y)*(X*Y)) = true from by decide +kernel)
    rw [he,c109_Pt b,one_mul,ofQ_one]
  have hy := TreeR.mul_pos ht hp
  rw [← mul_assoc,hi,one_mul] at hy
  exact ⟨hy,fixed_rotation_mean _ (hz b) (Or.inr hy)⟩


def eighthQ : Q := eps (s (s TreeN.one))
def sevenEighthQ : Q := 𝟙 + -eighthQ

theorem eighth_double : eighthQ + eighthQ = quarterQ := eps_succ_add _
theorem quarter_square : quarterQ*quarterQ + quarterQ*quarterQ = eighthQ := by
  unfold quarterQ eighthQ
  rw [← eps_add]
  exact eps_succ_add (s (s TreeN.one))

theorem half_square : c109Half*c109Half = ofQ quarterQ := by
  rw [← halfR_agree,← ofQ_mul]
  exact congrArg ofQ (eps_add (K := Q) TreeN.one TreeN.one).symm

def harmonic : C := csq (ffFoilAdjacentCoord o)

theorem harmonic_unit (c : Child (r248Arity o)) : r173RotationUnit harmonic :=
  r173Rotation_mul_unit _ _ (c109_coord_unit o c) (c109_coord_unit o c)

theorem harmonic_real (c : Child (r248Arity o)) : harmonic.1 = ofQ eighthQ := by
  let z := ffFoilAdjacentCoord o
  have hn := c109_coord_unit o c
  change z.1*z.1+z.2*z.2 = 𝟙 at hn
  have he : harmonic.1 = (z.1*z.1 + z.1*z.1) + -𝟙 := by
    change z.1*z.1 + -(z.2*z.2) = _
    rw [← hn,neg_add,← add_assoc,add_assoc (z.1*z.1) (z.1*z.1),
      add_neg_cancel,add_zero]
  have hp : (phaseC*phaseC+phaseC*phaseC) + -𝟙 = eighthQ := by
    have hu : (𝟙 : Q) = ((quarterQ+quarterQ)+(quarterQ+quarterQ))*
        ((quarterQ+quarterQ)+(quarterQ+quarterQ)) := by
      rw [quarter_double,half_double,mul_one]
    rw [hu,← quarter_square]
    unfold phaseC threeQuarterQ
    rw [← quarter_double]
    let X := PE.var o
    let T := -(X+(X+X))
    let V := (X+X)+(X+X)
    exact polyCheck_sound (lookup [quarterQ])
      (show polyCheck ((T*T+T*T)+ -(V*V)) (X*X+X*X) = true from by decide +kernel)
  rw [he]
  unfold z
  rw [binary_first,← ofQ_mul,← ofQ_add,← ofQ_one,← ofQ_neg,← ofQ_add,hp]

theorem harmonic_second_le (c : Child (r248Arity o)) :
    (M harmonic harmonic).1 ≤ ofQ eighthQ := by
  change harmonic.1*harmonic.1 + -(harmonic.2*harmonic.2) ≤ _
  rw [harmonic_real c]
  have hp : (𝟘 : F) ≤ ofQ eighthQ := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (eps_nonneg _)
  have he : ofQ eighthQ ≤ (𝟙 : F) := by
    rw [← ofQ_one]
    exact ofQ_le_ofQ (eps_le_one _)
  have hh := TreeR.mul_le_mul_of_nonneg_left hp he
  rw [mul_one] at hh
  have h2 := omegaReal_square_nonneg harmonic.2
  have hl := TreeR.add_le_add_right (-(harmonic.2*harmonic.2)) h2
  rw [zero_add,add_neg_cancel] at hl
  have ht := TreeR.add_le_add hh hl
  rwa [add_zero] at ht

theorem half_nonneg : (𝟘 : F) ≤ c109Half := by
  rw [← halfR_agree,← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt ff_ew_half_facts.2.1)

theorem lag_norm (q : C) (hq : r173RotationUnit q) (hl : q.1 ≤ ofQ eighthQ) :
    r173RotationNorm (cadd U q) ≤ (𝟙+c109Half)*(𝟙+c109Half) := by
  have he : r173RotationNorm (cadd U q) = (𝟙+𝟙)+(q.1+q.1) := by
    change (𝟙+q.1)*(𝟙+q.1)+(𝟘+q.2)*(𝟘+q.2) = _
    have ht : (𝟙+q.1)*(𝟙+q.1)+q.2*q.2 =
        (𝟙+(q.1*q.1+q.2*q.2))+(q.1+q.1) := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [q.1,q.2])
        (show polyCheck ((PE.one+X)*(PE.one+X)+Y*Y) ((PE.one+(X*X+Y*Y))+(X+X)) = true from by decide +kernel)
    change q.1*q.1+q.2*q.2 = 𝟙 at hq
    rw [zero_add,ht,hq]
  have ht : (𝟙+c109Half)*(𝟙+c109Half) = (𝟙+𝟙)+ofQ quarterQ := by
    rw [left_distrib,mul_one,right_distrib,one_mul,half_square,
      ← add_assoc,add_assoc (𝟙 : F) c109Half,c109_half_double]
  rw [he,ht,← eighth_double,ofQ_add]
  exact TreeR.add_le_add_left _ (TreeR.add_le_add hl hl)

theorem lag_bound (q w : C) (hq : r173RotationUnit q) (hw : r173RotationUnit w)
    (hl : q.1 ≤ ofQ eighthQ) :
    w.2 + (M q w).2 ≤ 𝟙+c109Half ∧ -(w.2 + (M q w).2) ≤ 𝟙+c109Half := by
  let t := M (cadd U q) w
  have hn : r173RotationNorm t ≤ (𝟙+c109Half)*(𝟙+c109Half) := by
    unfold t
    rw [r173Rotation_norm_mul,hw,mul_one]
    exact lag_norm q hq hl
  have hi : t.2*t.2 ≤ r173RotationNorm t := by
    have hh := TreeR.add_le_add_right (t.2*t.2) (omegaReal_square_nonneg t.1)
    rw [zero_add] at hh
    exact hh
  have h0 := TreeR.add_le_add (TreeR.le_of_lt TreeR.zero_lt_one) half_nonneg
  rw [zero_add] at h0
  have hh := r67C_abs_le_of_sq_le t.2 (𝟙+c109Half) h0 (TreeR.le_trans hi hn)
  have he : t.2 = w.2 + (M q w).2 := by
    unfold t cadd
    rw [c106_mul_add_right,r173Rotation_mul_comm U,r173Rotation_mul_one]
    rfl
  rwa [he] at hh

theorem pair_lower (x y : F) (hl : -(x+y) ≤ 𝟙+c109Half) :
    ofQ quarterQ ≤ (𝟙+x)*c109Half + (𝟙+y)*c109Half := by
  have hh := TreeR.add_le_add_right (x+y) hl
  rw [neg_add_cancel] at hh
  have h0 := TreeR.add_le_add_left c109Half hh
  rw [add_zero,← add_assoc,add_comm c109Half (𝟙+c109Half),add_assoc (𝟙 : F) c109Half,
    c109_half_double] at h0
  have he := TreeR.mul_le_mul_of_nonneg_left half_nonneg h0
  rw [half_square,mul_comm c109Half,add_add_add_comm (𝟙 : F) 𝟙 x y,right_distrib] at he
  exact he


theorem weight_harmonic (c : Child (r248Arity o)) (n : TreeN) :
    eval (weight n) = (𝟙+(P harmonic n).2)*c109Half ∧
    eval (counterWeight n) = (𝟙+ -(P harmonic n).2)*c109Half := by
  have he : P harmonic n = csq (phasePoint (phaseOrbit n)) := by
    unfold harmonic csq
    rw [power_mul,phase_power c]
  have hl : eval (weight n) = (𝟙+(P harmonic n).2)*c109Half := by
    rw [he]
    change _ = responseWeight (phasePoint (phaseOrbit n))
    rw [rotating_register_weight _ (phase_unit c n)]
    exact weight_square c n
  refine ⟨hl,?_⟩
  apply add_left_cancel (a := eval (weight n))
  rw [← eval_add,weights_complement,eval_const,ofQ_one,hl,← right_distrib,
    add_add_add_comm,add_neg_cancel,add_zero,right_distrib,one_mul,c109_half_double]

theorem lag_pair_weights (c : Child (r248Arity o)) (n m : TreeN) (q : C)
    (hq : r173RotationUnit q) (hl : q.1 ≤ ofQ eighthQ)
    (hp : P harmonic m = M q (P harmonic n)) :
    ofQ quarterQ ≤ eval (weight n) + eval (weight m) ∧
    ofQ quarterQ ≤ eval (counterWeight n) + eval (counterWeight m) := by
  have ht := lag_bound q (P harmonic n) hq (power_unit _ (harmonic_unit c) n) hl
  rw [← hp] at ht
  rw [(weight_harmonic c n).1,(weight_harmonic c n).2,
    (weight_harmonic c m).1,(weight_harmonic c m).2]
  refine ⟨pair_lower _ _ ht.2,pair_lower _ _ ?_⟩
  rw [← neg_add,neg_neg]
  exact ht.1

def boundedPairs (w : TreeN → Quad) : Prop :=
  ∀ n, ofQ quarterQ ≤ eval (w n) + eval (w (s n)) ∧
    ofQ quarterQ ≤ eval (w n) + eval (w (s (s n)))

theorem binary_pairs (c : Child (r248Arity o)) :
    boundedPairs weight ∧ boundedPairs counterWeight := by
  have h1 := fun n => lag_pair_weights c n (s n) harmonic (harmonic_unit c)
    (by rw [harmonic_real c]; exact TreeR.le_refl _) (r240_power_succ _ _)
  have h2 := fun n => lag_pair_weights c n (s (s n)) (M harmonic harmonic)
    (r173Rotation_mul_unit _ _ (harmonic_unit c) (harmonic_unit c))
    (harmonic_second_le c)
    (by rw [r240_power_succ,r240_power_succ,r173Rotation_mul_assoc])
  exact ⟨fun n => ⟨(h1 n).1,(h2 n).1⟩,fun n => ⟨(h1 n).2,(h2 n).2⟩⟩

theorem reset_noncollision (a : Quad) (ha : a.1 = halfQ) :
    eval (qadd (qconst sevenEighthQ) a) ≠ 𝟙 := by
  intro he
  have h := congrArg (fun x : F => x + -𝟙) he
  rw [add_neg_cancel] at h
  have hl : eval (qadd (qadd (qconst sevenEighthQ) a) (qconst (-𝟙))) = 𝟘 := by
    rw [eval_add,eval_const,ofQ_neg,ofQ_one]
    exact h
  have ht := (eval_injective_zero _ _ hl).1
  change (𝟙+ -eighthQ)+a.1+ -𝟙 = 𝟘 at ht
  rw [ha,add_right_comm,add_right_comm (𝟙 : Q) (-eighthQ),add_neg_cancel,zero_add] at ht
  have hi := congrArg (fun x : Q => eighthQ+x) ht
  rw [← add_assoc,add_neg_cancel,zero_add,add_zero] at hi
  have hh : eighthQ < halfQ :=
    TOField.lt_trans (eps_succ_lt (s TreeN.one)) (eps_succ_lt TreeN.one)
  exact TOField.ne_of_lt hh hi.symm

theorem reset_exclusive (a b : TreeN → Quad)
    (ha : ∀ n, (a n).1 = halfQ) (hab : ∀ n, qadd (a n) (b n) = qconst 𝟙) (n : TreeN) :
    (resetLabel sevenEighthQ a n = TreeN.one ∧ resetLabel eighthQ b n = o) ∨
    (resetLabel sevenEighthQ a n = o ∧ resetLabel eighthQ b n = TreeN.one) := by
  apply parallel_exactly_one (qconst sevenEighthQ) (qconst eighthQ) (a n) (b n)
  · rw [eval_const,eval_const,← ofQ_add,sevenEighthQ,add_assoc,neg_add_cancel,add_zero,ofQ_one]
  · rw [← eval_add,hab n,eval_const,ofQ_one]
  · exact reset_noncollision (a n) (ha n)

theorem one_in_pair (w : TreeN → Quad) (n m : TreeN)
    (hs : ofQ quarterQ ≤ eval (w n) + eval (w m)) :
    resetLabel sevenEighthQ w n = TreeN.one ∨ resetLabel sevenEighthQ w m = TreeN.one := by
  letI := decideGEOne (qadd (qconst sevenEighthQ) (w n))
  by_cases hn : 𝟙 ≤ eval (qadd (qconst sevenEighthQ) (w n))
  · left
    rw [eval_add,eval_const] at hn
    exact reset_high _ _ _ hn
  · right
    apply reset_high
    have hh := TreeR.le_of_not_lt (fun h => hn (TreeR.le_of_lt h))
    rw [eval_add,eval_const,sevenEighthQ,ofQ_add,ofQ_one,ofQ_neg] at hh
    have ht := TreeR.add_le_add_right (ofQ eighthQ + -𝟙) hh
    have hx : eval (w n) ≤ ofQ eighthQ := by
      have hp : ∀ x y : F, 𝟙 + -x + y + (x + -𝟙) = y := by
        intro x y
        rw [add_right_comm,add_comm x (-𝟙),add_add_add_comm,add_neg_cancel,neg_add_cancel,add_zero,zero_add]
      rw [hp,add_left_comm,add_neg_cancel,add_zero] at ht
      exact ht
    have hq := TreeR.le_trans hs (TreeR.add_le_add_right (eval (w m)) hx)
    rw [← eighth_double,ofQ_add] at hq
    have hq' := TreeR.add_le_add_left (-ofQ eighthQ) hq
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hq'
    rw [sevenEighthQ,ofQ_add,ofQ_one,ofQ_neg]
    have hy := TreeR.add_le_add_left (𝟙 + -ofQ eighthQ) hq'
    rwa [add_assoc,neg_add_cancel,add_zero] at hy


def twoOfThree (w : TreeN → TreeN) (v : TreeN) (n : TreeN) : Prop :=
  (w n = v ∧ w (s n) = v) ∨ (w n = v ∧ w (s (s n)) = v) ∨
    (w (s n) = v ∧ w (s (s n)) = v)

theorem high_majority (w : TreeN → Quad) (hw : boundedPairs w) (n : TreeN) :
    twoOfThree (resetLabel sevenEighthQ w) TreeN.one n := by
  rcases one_in_pair w n (s n) (hw n).1 with ha | hb
  · rcases one_in_pair w (s n) (s (s n)) (hw (s n)).1 with hb | hc
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (Or.inl ⟨ha,hc⟩)
  · rcases one_in_pair w n (s (s n)) (hw n).2 with ha | hc
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (Or.inr ⟨hb,hc⟩)

theorem low_majority (a b : TreeN → Quad) (hw : boundedPairs a)
    (ha : ∀ n, (a n).1 = halfQ) (hab : ∀ n, qadd (a n) (b n) = qconst 𝟙) (n : TreeN) :
    twoOfThree (resetLabel eighthQ b) o n := by
  have ht : ∀ k, resetLabel sevenEighthQ a k = TreeN.one → resetLabel eighthQ b k = o := by
    intro k hk
    rcases reset_exclusive a b ha hab k with hl | hr
    · exact hl.2
    · rw [hk] at hr
      exact False.elim (TreeN.succ_ne_zero _ hr.1)
  rcases high_majority a hw n with ⟨h1,h2⟩ | ⟨h1,h3⟩ | ⟨h2,h3⟩
  · exact Or.inl ⟨ht _ h1,ht _ h2⟩
  · exact Or.inr (Or.inl ⟨ht _ h1,ht _ h3⟩)
  · exact Or.inr (Or.inr ⟨ht _ h2,ht _ h3⟩)

theorem opposite_reset_majorities (c : Child (r248Arity o)) (n : TreeN) :
    twoOfThree (resetLabel sevenEighthQ weight) TreeN.one n ∧
    twoOfThree (resetLabel eighthQ weight) o n ∧
    ((resetLabel sevenEighthQ weight n = TreeN.one ∧ resetLabel eighthQ counterWeight n = o) ∨
      (resetLabel sevenEighthQ weight n = o ∧ resetLabel eighthQ counterWeight n = TreeN.one)) ∧
    ((resetLabel sevenEighthQ counterWeight n = TreeN.one ∧ resetLabel eighthQ weight n = o) ∨
      (resetLabel sevenEighthQ counterWeight n = o ∧ resetLabel eighthQ weight n = TreeN.one)) := by
  have hrev : ∀ k, qadd (counterWeight k) (weight k) = qconst 𝟙 := by
    intro k
    unfold qadd weight counterWeight qconst
    simp only [half_double,neg_add_cancel]
  exact ⟨high_majority weight (binary_pairs c).1 n,
    low_majority counterWeight weight (binary_pairs c).2 (fun _ => rfl) hrev n,
    reset_exclusive weight counterWeight (fun _ => rfl) weights_complement n,
    reset_exclusive counterWeight weight (fun _ => rfl) hrev n⟩


def labelCount (w : TreeN → TreeN) : TreeN → TreeN
  | [] => o
  | _::n => w n + labelCount w n

theorem triple_count (w : TreeN → TreeN) (n : TreeN) :
    labelCount w (s (s (s n))) =
      (w (s (s n)) + (w (s n) + w n)) + labelCount w n := by
  change w (s (s n)) + (w (s n) + (w n + labelCount w n)) = _
  rw [TreeN.add_assoc,TreeN.add_assoc]

theorem two_majority_lower (w : TreeN → TreeN) (n : TreeN)
    (hw : twoOfThree w TreeN.one n) :
    TreeN.PathLE (s TreeN.one) (w (s (s n)) + (w (s n) + w n)) := by
  rcases hw with ⟨h1,h2⟩ | ⟨h1,h3⟩ | ⟨h2,h3⟩
  · rw [h1,h2,TreeN.add_one,TreeN.add_comm]
    exact TreeN.le_add _ _
  · rw [h1,h3,TreeN.add_one,TreeN.add_succ,TreeN.add_comm TreeN.one,
      TreeN.add_one]
    exact TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.zero_le _))
  · rw [h2,h3,TreeN.add_comm TreeN.one (w n),TreeN.add_one,
      TreeN.add_succ,TreeN.add_comm TreeN.one,TreeN.add_one]
    exact TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.zero_le _))

theorem zero_majority_upper (w : TreeN → TreeN) (n : TreeN)
    (hb : ∀ k, TreeN.PathLE (w k) TreeN.one) (hw : twoOfThree w o n) :
    TreeN.PathLE (w (s (s n)) + (w (s n) + w n)) TreeN.one := by
  rcases hw with ⟨h1,h2⟩ | ⟨h1,h3⟩ | ⟨h2,h3⟩
  · rw [h1,h2,TreeN.add_zero,TreeN.add_zero]
    exact hb _
  · rw [h1,h3,TreeN.add_zero,TreeN.zero_add]
    exact hb _
  · rw [h2,h3,TreeN.zero_add,TreeN.zero_add]
    exact hb _

theorem reset_prefix_separation (c : Child (r248Arity o)) (n : TreeN) :
    TreeN.PathLE (n+n) (labelCount (resetLabel sevenEighthQ weight) (n+n+n)) ∧
    TreeN.PathLE (labelCount (resetLabel eighthQ weight) (n+n+n)) n := by
  have hb : ∀ k, TreeN.PathLE (resetLabel eighthQ weight k) TreeN.one := by
    intro k
    rcases (opposite_reset_majorities c k).2.2.2 with hl | hr
    · rw [hl.2]
      exact TreeN.PathLE.zero_le _
    · rw [hr.2]
      exact TreeN.le_refl _
  induction n with
  | nil => exact ⟨TreeN.le_refl _,TreeN.le_refl _⟩
  | cons d n ih =>
    cases d
    let A := resetLabel sevenEighthQ weight
    let B := resetLabel eighthQ weight
    change TreeN.PathLE (s n+s n) (labelCount A (s n+s n+s n)) ∧
      TreeN.PathLE (labelCount B (s n+s n+s n)) (s n)
    have h1 := two_majority_lower A (n+n+n) (opposite_reset_majorities c (n+n+n)).1
    have h2 := zero_majority_upper B (n+n+n) hb (opposite_reset_majorities c (n+n+n)).2.1
    have hl := TreeN.le_trans (TreeN.add_le_add_right (n+n) h1)
      (TreeN.add_le_add_left _ ih.1)
    have hr := TreeN.le_trans (TreeN.add_le_add_right (labelCount B (n+n+n)) h2)
      (TreeN.add_le_add_left _ ih.2)
    rw [TreeN.succ_add,TreeN.add_succ,TreeN.succ_add,TreeN.succ_add,
      TreeN.add_succ,triple_count,triple_count]
    exact ⟨hl,hr⟩


theorem interior_prefix_noncollision (a : Q) (ha : 𝟘 < a) (hb : a < 𝟙)
    (hne : a ≠ halfQ) (n k : TreeN) :
    ofQ a + eval (weightPrefix weight n) ≠ ofQ (cn k) := by
  intro h
  have hh := congrArg (fun x : F => x + -ofQ (cn k)) h
  rw [add_neg_cancel] at hh
  change ofQ a + (ofQ (weightPrefix weight n).1 +
    ofQ (weightPrefix weight n).2*r162SqrtSevenReal) + -ofQ (cn k) = 𝟘 at hh
  rw [← add_assoc,← ofQ_add,add_right_comm,← ofQ_neg,← ofQ_add] at hh
  have hk := (eval_injective_zero _ _ hh).1
  have hq := congrArg (fun x : Q => x+cn k) hk
  rw [add_assoc,neg_add_cancel,add_zero,zero_add,prefix_first] at hq
  obtain ⟨j,hj⟩ := LocalStar.FiveSq.tn_parity n
  have hd : cn (j+j)*halfQ = cn j := by
    rw [natCast_add,right_distrib,← left_distrib,half_double,mul_one]
  rcases hj with hj | hj
  · rw [hj,hd,add_comm] at hq
    exact ff_ew_no_count_between j k a ha hb hq
  · have ho : cn (s (j+j))*halfQ = cn j+halfQ := by
      change (𝟙+cn (j+j))*halfQ = _
      rw [right_distrib,one_mul,hd,add_comm]
    rw [hj,ho,add_left_comm a (cn j)] at hq
    rcases TOField.lt_or_le a halfQ with hl | hr
    · have hp := TOField.lt_trans ha (TOField.lt_add_of_pos_right ff_ew_half_facts.2.1)
      have ht := TOField.add_lt_add_right halfQ hl
      rw [half_double] at ht
      exact ff_ew_no_count_between j k _ hp ht hq
    · have ht := TOField.lt_of_le_of_ne hr (Ne.symm hne)
      have hp := TOField.add_lt_add_right (-halfQ) ht
      rw [add_neg_cancel] at hp
      have hh' : a + -halfQ < 𝟙 := by
        have h1 := TOField.add_lt_add_right (-halfQ) hb
        have h2 := TOField.add_lt_add_left (𝟙 : Q) (TOField.neg_lt_neg ff_ew_half_facts.2.1)
        rw [neg_zero,add_zero] at h2
        exact TOField.lt_trans h1 h2
      have he : a+halfQ = 𝟙+(a + -halfQ) := by
        rw [← half_double,add_add_add_comm,add_neg_cancel,add_zero,add_comm]
      rw [he,← add_assoc,← natCast_one,← natCast_add] at hq
      exact ff_ew_no_count_between (j+TreeN.one) k _ hp hh' hq

theorem interior_carried_exclusive (a b : Q) (ha : 𝟘 < a) (hb : a < 𝟙)
    (hne : a ≠ halfQ) (hc : a+b = 𝟙) (n : TreeN) :
    let l := countStep (run a weight n).2 (weight n)
    let r := countStep (run b counterWeight n).2 (counterWeight n)
    (l.1 = TreeN.one ∧ r.1 = o) ∨ (l.1 = o ∧ r.1 = TreeN.one) := by
  have hw : ∀ k, eval (weight k)+eval (counterWeight k) = 𝟙 := by
    intro k
    rw [← eval_add,weights_complement,eval_const,ofQ_one]
  have ht : ∀ k, eval (qadd (run a weight k).2 (weight k)) ≠ 𝟙 := by
    intro k h
    have hl := run_ledger a weight k
    have hh := congrArg (fun x : F => x + eval (weight k)) hl
    change ofQ (cn (run a weight k).1) + eval (run a weight k).2 + eval (weight k) =
      ofQ a + eval (weightPrefix weight k) + eval (weight k) at hh
    rw [add_assoc,add_assoc,← eval_add,← eval_add,h,← ofQ_one,← ofQ_add,← natCast_one,← natCast_add] at hh
    exact interior_prefix_noncollision a ha hb hne (s k) ((run a weight k).1+TreeN.one) hh.symm
  have hr : eval (run a weight n).2 + eval (run b counterWeight n).2 = 𝟙 := by
    induction n with
    | nil =>
      change eval (qconst a) + eval (qconst b) = 𝟙
      rw [eval_const,eval_const,← ofQ_add,hc,ofQ_one]
    | cons d n ih =>
      cases d
      exact parallel_residue _ _ _ _ ih (hw n) (ht n)
  exact parallel_exactly_one _ _ _ _ hr (hw n) (ht n)

def carriedAt (a b : Q) (n : TreeN) : Prop :=
  let l := countStep (run a weight n).2 (weight n)
  let r := countStep (run b counterWeight n).2 (counterWeight n)
  (l.1 = TreeN.one ∧ r.1 = o) ∨ (l.1 = o ∧ r.1 = TreeN.one)

theorem eighth_carries (c : Child (r248Arity o)) :
    (∀ n, carriedAt sevenEighthQ eighthQ n ∧ carriedAt eighthQ sevenEighthQ n) ∧
    TreeR.ConvergesTo (fun n => normalizer n *
      ofQ (cn (run sevenEighthQ weight (s n)).1)) c109Half ∧
    TreeR.ConvergesTo (fun n => normalizer n *
      ofQ (cn (run eighthQ weight (s n)).1)) c109Half := by
  have hp : (𝟘 : Q) < eighthQ := eps_pos _
  have ht : eighthQ < halfQ :=
    TOField.lt_trans (eps_succ_lt (s TreeN.one)) (eps_succ_lt TreeN.one)
  have he := TOField.lt_trans ht ff_ew_half_facts.2.2
  have hc : sevenEighthQ + eighthQ = 𝟙 := by
    rw [sevenEighthQ,add_assoc,neg_add_cancel,add_zero]
  have hu : halfQ < sevenEighthQ := by
    have hh := TOField.add_lt_add_left (𝟙 : Q) (TOField.neg_lt_neg ht)
    have hhalf : 𝟙 + -halfQ = halfQ := by
      rw [← half_double,add_assoc,add_neg_cancel,add_zero]
    rw [hhalf] at hh
    exact hh
  have hl := TOField.lt_trans ff_ew_half_facts.2.1 hu
  have h1 := TOField.add_lt_add_left (𝟙 : Q) (TOField.neg_lt_neg hp)
  rw [neg_zero,add_zero] at h1
  exact ⟨fun n => ⟨interior_carried_exclusive _ _ hl h1 (Ne.symm (TOField.ne_of_lt hu)) hc n,
    interior_carried_exclusive _ _ hp he (TOField.ne_of_lt ht) (by rw [add_comm,hc]) n⟩,
    binary_count_average c _ ⟨TOField.le_of_lt hl,TOField.le_of_lt h1⟩,
    binary_count_average c _ ⟨TOField.le_of_lt hp,TOField.le_of_lt he⟩⟩

#print axioms fixed_rotation_mean
#print axioms eventually_fixed_mean
#print axioms bounded_ledger_rate
#print axioms carried_pair_averages
#print axioms initial_labels_differ
#print axioms opposite_reset_majorities
#print axioms reset_prefix_separation
#print axioms interior_prefix_noncollision
#print axioms interior_carried_exclusive
#print axioms eighth_carries

end CNNA.PaperFCounterControl
