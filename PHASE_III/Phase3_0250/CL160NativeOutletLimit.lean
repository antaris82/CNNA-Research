import Phase3_0250.CL160NativeSamplingMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling
namespace CNNA.PaperFOutletLimit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)
local notation "R" => nativeOutletSurvival

def leftSum (b : TreeN) (initial z : C) (n : TreeN) : F :=
  sumRL (omegaChildPrefix n) (fun k => outletMass (R b) k * responseWeight (outletPhase initial z k))

def rightSum (b : TreeN) (initial z : C) (n : TreeN) : F :=
  sumRL (omegaChildPrefix n) (fun k => outletMass (R b) k * complementaryWeight (outletPhase initial z k))

def LongWindow (N : TreeN → TreeN) : Prop :=
  ∀ k, ∃ B, ∀ b, TreeN.PathLE B b → cn (twoPow k) * (r249P b * r249P b) ≤ cn (N b)

theorem tail_dyadic (b n k : TreeN) (hn : cn (twoPow k) ≤ cn n * cl104BetaSqQ b) :
    𝟘 ≤ cl104Pow (R b) n ∧ cl104Pow (R b) n ≤ ofQ (eps k) := by
  let t := cl104BetaSqQ b
  let r := 𝟙 + -t
  have hr : 𝟘 ≤ r := by
    unfold r t
    rw [cl104_one_sub_betaSq]
    exact mul_self_nonneg _
  have he : cl104Pow (R b) n = ofQ (cl104PowQ r n) := by
    unfold r t
    rw [cl104_powQ_ofQ,cl104_one_sub_betaSq,native_outlet_survival_value]
  rw [he,← ofQ_zero]
  have hpos := cl104_powQ_nonneg r hr n
  refine ⟨ofQ_le_ofQ hpos,ofQ_le_ofQ ?_⟩
  have hinc := TOField.add_le_add_right (cn n*t) (TOField.zero_le_one (K := Q))
  rw [zero_add] at hinc
  have hnn := TOField.mul_le_mul_of_nonneg_left hpos (TOField.le_trans hn hinc)
  have hbase := cl104_bernoulli t (TOField.le_of_lt (cl104_beta_sq_pos b)) hr n
  have hb := TOField.mul_le_mul_of_nonneg_right (eps_nonneg k) (TOField.le_trans hnn hbase)
  rw [mul_assoc,natCast_twoPow_mul_eps,mul_one,one_mul] at hb
  exact hb

theorem fixed_tail_limit (b : TreeN) : ConvergesTo (fun n => cl104Pow (R b) n) 𝟘 := by
  intro k
  let t := cl104BetaSqQ b
  let x := cn (twoPow k) * inv t
  refine ⟨archBound x,?_⟩
  intro n hn
  have ht := cl104_beta_sq_pos b
  have hle := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt ht)
    (TOField.le_trans (le_archBound x) (TOField.natCast_le hn))
  unfold x t at hle
  rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos ht),mul_one] at hle
  obtain ⟨ha,hb⟩ := tail_dyadic b n k hle
  rw [zero_add]
  refine ⟨hb,?_⟩
  have hp := TreeR.add_le_add_left (cl104Pow (R b) n) (ofQ_le_ofQ (eps_nonneg (K := Q) k))
  rw [ofQ_zero,add_zero] at hp
  exact TreeR.le_trans ha hp

theorem eventual_scaled_emission_lower :
    ∃ B, ∀ b, TreeN.PathLE B b → (𝟙 : Q) ≤ (r249P b * r249P b)*cl104BetaSqQ b := by
  obtain ⟨B,hB⟩ := native_scaled_emission_limit o
  refine ⟨B,?_⟩
  intro b hb
  have hn := (hB b hb).2
  dsimp only [scaleArity] at hn
  rw [native_outlet_emission_factor,← ofQ_mul,← ofQ_add,eps_zero] at hn
  have hl := le_of_ofQ_le hn
  have h2 : (𝟙 : Q) + 𝟙 ≤ sixteenQ := by
    have ha : (𝟙 : Q) ≤ twoQ := by
      have hh := TOField.add_le_add_left (𝟙 : Q) TOField.zero_le_one
      rw [add_zero] at hh
      exact hh
    have h4 : twoQ ≤ fourQ := by
      have hh := TOField.mul_le_mul_of_nonneg_left c109_two_nonneg ha
      rw [mul_one] at hh
      exact hh
    have h16 : fourQ ≤ sixteenQ := by
      have hh := TOField.mul_le_mul_of_nonneg_left (TOField.mul_nonneg c109_two_nonneg c109_two_nonneg)
        (TOField.le_trans ha h4)
      rw [mul_one] at hh
      exact hh
    exact TOField.le_trans h4 h16
  exact TOField.le_of_add_le_add_right (TOField.le_trans h2 hl)

theorem diagonal_tail_limit (N : TreeN → TreeN) (hn : LongWindow N) :
    ConvergesTo (fun b => cl104Pow (R b) (N b)) 𝟘 := by
  intro k
  obtain ⟨B,hB⟩ := eventual_scaled_emission_lower
  obtain ⟨A,hA⟩ := hn k
  refine ⟨TreeN.maxN A B,?_⟩
  intro b hb
  have h1 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (natCast_twoPow_pos k))
    (hB b (TreeN.le_of_maxN_le_right hb))
  rw [mul_one,← mul_assoc] at h1
  have h2 := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (cl104_beta_sq_pos b))
    (hA b (TreeN.le_of_maxN_le_left hb))
  obtain ⟨ha,hc⟩ := tail_dyadic b (N b) k (TOField.le_trans h1 h2)
  rw [zero_add]
  refine ⟨hc,?_⟩
  have hp := TreeR.add_le_add_left (cl104Pow (R b) (N b)) (ofQ_le_ofQ (eps_nonneg (K := Q) k))
  rw [ofQ_zero,add_zero] at hp
  exact TreeR.le_trans ha hp

theorem cconv_prod (f g : TreeN → C) (A B : C) (hf : CConverges f A) (hg : CConverges g B) :
    CConverges (fun n => M (f n) (g n)) (M A B) :=
  ⟨TreeR.converges_add (TreeR.converges_mul hf.1 hg.1) (TreeR.converges_neg (TreeR.converges_mul hf.2 hg.2)),
    TreeR.converges_add (TreeR.converges_mul hf.2 hg.1) (TreeR.converges_mul hf.1 hg.2)⟩

theorem cconv_one_minus (f : TreeN → C) (hf : CConverges f czero) :
    CConverges (fun n => csub U (f n)) U := by
  have hr := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hf.1)
  have hi := TreeR.converges_add (omegaRealConverges_constant (𝟘 : F)) (TreeR.converges_neg hf.2)
  dsimp only [czero] at hr hi
  rw [neg_zero,add_zero] at hr hi
  exact ⟨hr,hi⟩

theorem power_correction_limit (b N : TreeN → TreeN) (phase : TreeN → C)
    (hz : ∀ i, r173RotationUnit (phase i))
    (ht : ConvergesTo (fun i => cl104Pow (R (b i)) (N i)) 𝟘) :
    CConverges (fun i => csub U (P (M (creal (R (b i))) (csq (phase i))) (N i))) U := by
  apply cconv_one_minus
  let f := fun i => creal (cl104Pow (R (b i)) (N i))
  let g := fun i => P (csq (phase i)) (N i)
  have hf : CConverges f czero := ⟨ht,omegaRealConverges_constant 𝟘⟩
  have hg := cconverges_bounded_mul_zero f g hf
    (fun i => unit_coord_bounds _ (power_unit _ (r173Rotation_mul_unit _ _ (hz i) (hz i)) _))
  have he : (fun i => P (M (creal (R (b i))) (csq (phase i))) (N i)) =
      (fun i => M (f i) (g i)) := by
    funext i
    rw [power_mul,power_real]
  rw [he]
  exact hg

theorem fixed_moment_limit (b : TreeN) (z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) : CConverges (outletFiniteMoment (R b) z) v := by
  have hh := power_correction_limit (fun _ => b) (fun n => n) (fun _ => z) (fun _ => hz) (fixed_tail_limit b)
  have hm := cconverges_const_mul v _ _ hh
  rw [r173Rotation_mul_one] at hm
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  have he : outletFiniteMoment (R b) z = (fun n => M v (csub U (P (M (creal (R b)) (csq z)) n))) :=
    funext (fun n => outlet_finite_moment_closed _ _ _ n (TreeR.le_of_lt h0) h1 hz hv)
  rw [he]
  exact hm

theorem register_limit (b N : TreeN → TreeN) (initial : C) (phase : TreeN → C) (v : C)
    (ht : ConvergesTo (fun i => cl104Pow (R (b i)) (N i)) 𝟘)
    (hm : CConverges (fun i => outletFiniteMoment (R (b i)) (phase i) (N i)) v) :
    ConvergesTo (fun i => leftSum (b i) initial (phase i) (N i)) ((𝟙 + (M (csq initial) v).2) * c109Half) ∧
    ConvergesTo (fun i => rightSum (b i) initial (phase i) (N i)) ((𝟙 + -(M (csq initial) v).2) * c109Half) := by
  have ha := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg ht)
  rw [neg_zero,add_zero] at ha
  have hj := (cconverges_const_mul (csq initial) _ _ hm).2
  have hl := TreeR.converges_mul (TreeR.converges_add ha hj) (omegaRealConverges_constant c109Half)
  have hr := TreeR.converges_mul (TreeR.converges_add ha (TreeR.converges_neg hj)) (omegaRealConverges_constant c109Half)
  have he : (fun i => leftSum (b i) initial (phase i) (N i)) =
      (fun i => (𝟙 + -cl104Pow (R (b i)) (N i) +
        (M (csq initial) (outletFiniteMoment (R (b i)) (phase i) (N i))).2) * c109Half) :=
    funext (fun i => (outlet_register_prefix (R (b i)) initial (phase i) (N i)).1)
  have hd : (fun i => rightSum (b i) initial (phase i) (N i)) =
      (fun i => (𝟙 + -cl104Pow (R (b i)) (N i) +
        -(M (csq initial) (outletFiniteMoment (R (b i)) (phase i) (N i))).2) * c109Half) :=
    funext (fun i => (outlet_register_prefix (R (b i)) initial (phase i) (N i)).2.1)
  rw [he,hd]
  exact ⟨hl,hr⟩

theorem fixed_register_limit (b : TreeN) (initial z v : C) (hz : r173RotationUnit z)
    (hv : MomentSpec (R b) z v) :
    ConvergesTo (fun n => leftSum b initial z n) ((𝟙 + (M (csq initial) v).2) * c109Half) ∧
    ConvergesTo (fun n => rightSum b initial z n) ((𝟙 + -(M (csq initial) v).2) * c109Half) :=
  register_limit (fun _ => b) (fun n => n) initial (fun _ => z) v (fixed_tail_limit b)
    (fixed_moment_limit b z v hz hv)

theorem fixed_outlet_exists_unique (b : TreeN) (initial z : C) (hz : r173RotationUnit z) :
    ∃ v, MomentSpec (R b) z v ∧ (∀ w, MomentSpec (R b) z w → v = w) ∧
      CConverges (outletFiniteMoment (R b) z) v ∧
      ConvergesTo (fun n => leftSum b initial z n) ((𝟙 + (M (csq initial) v).2) * c109Half) ∧
      ConvergesTo (fun n => rightSum b initial z n) ((𝟙 + -(M (csq initial) v).2) * c109Half) := by
  obtain ⟨h0,h1⟩ := native_outlet_survival_interval b
  obtain ⟨v,hv⟩ := moment_exists _ _ (TreeR.le_of_lt h0) h1 hz
  exact ⟨v,hv,(fun w => moment_unique _ _ _ w (TreeR.le_of_lt h0) h1 hz hv),
    fixed_moment_limit b z v hz hv,fixed_register_limit b initial z v hz hv⟩

theorem finite_mass_le_one (b n : TreeN) :
    sumRL (omegaChildPrefix n) (outletMass (R b)) ≤ 𝟙 := by
  have hp : 𝟘 < cl104Pow (R b) n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons d n ih =>
      cases d
      exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih
  have hq : -cl104Pow (R b) n ≤ 𝟘 := by
    rw [TreeR.le_def,neg_neg,zero_add]
    have hh := TreeR.le_of_lt hp
    rwa [TreeR.le_def,neg_zero,add_zero] at hh
  rw [outlet_mass_prefix]
  have hh := TreeR.add_le_add_left 𝟙 hq
  rwa [add_zero] at hh

theorem finite_scalar_bounds (b n : TreeN) (g : TreeN → F)
    (hg : ∀ i, g i ≤ 𝟙 ∧ -g i ≤ 𝟙) :
    sumRL (omegaChildPrefix n) (fun k => outletMass (R b) k * g k) ≤ 𝟙 ∧
    -sumRL (omegaChildPrefix n) (fun k => outletMass (R b) k * g k) ≤ 𝟙 := by
  have hh := finite_mass_le_one b n
  constructor
  · apply TreeR.le_trans _ hh
    apply sumRL_le
    intro k _
    have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_emission_positive b k)) (hg k).1
    rwa [mul_one] at hl
  · rw [← sumRL_neg]
    apply TreeR.le_trans _ hh
    apply sumRL_le
    intro k _
    have hr := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_emission_positive b k)) (hg k).2
    rwa [mul_one,mul_neg] at hr

theorem finite_moment_bounds (b n : TreeN) (z : C) (hz : r173RotationUnit z) :
    let j := outletFiniteMoment (R b) z n
    j.1 ≤ 𝟙 ∧ -j.1 ≤ 𝟙 ∧ j.2 ≤ 𝟙 ∧ -j.2 ≤ 𝟙 := by
  let g := fun k => csq (outletPhase U z k)
  have hg := fun k => outlet_phase_unit U z r173Rotation_one_unit hz k
  have hu := fun k => unit_coord_bounds (g k) (r173Rotation_mul_unit _ _ (hg k) (hg k))
  have hre := finite_scalar_bounds b n (fun k => (g k).1) (fun k => ⟨(hu k).1,(hu k).2.1⟩)
  have him := finite_scalar_bounds b n (fun k => (g k).2) (fun k => (hu k).2.2)
  have he := outlet_phase_moment (R b) U z n
  have hU : csq U = U := r173Rotation_mul_one U
  rw [hU,r173Rotation_mul_comm U,r173Rotation_mul_one] at he
  dsimp only
  rw [← he]
  simp only [creal_scale]
  exact ⟨hre.1,hre.2,him⟩

theorem cconv_prod_solve (D Fv : TreeN → C)
    (hd : CConverges D limitD) (hm : CConverges (fun i => M (D i) (Fv i)) (creal (ofQ sixteenQ)))
    (hb : ∀ i, (Fv i).1 ≤ 𝟙 ∧ -(Fv i).1 ≤ 𝟙 ∧ (Fv i).2 ≤ 𝟙 ∧ -(Fv i).2 ≤ 𝟙) :
    CConverges Fv limitMoment := by
  have herr := cconverges_bounded_mul_zero (fun i => csub limitD (D i)) Fv
    (cconverges_diff_const D limitD hd) hb
  have hsum := cconverges_add _ _ _ _ hm herr
  have he : (fun i => cadd (M (D i) (Fv i)) (M (csub limitD (D i)) (Fv i))) =
      (fun i => M limitD (Fv i)) := by
    funext i
    change c106Add (M (D i) (Fv i)) (M (csub limitD (D i)) (Fv i)) = _
    rw [← c106_mul_add_right]
    have hh : c106Add (D i) (csub limitD (D i)) = limitD := by
      apply Prod.ext
      · change (D i).1 + (limitD.1 + -(D i).1) = limitD.1
        rw [add_left_comm,add_neg_cancel,add_zero]
      · change (D i).2 + (limitD.2 + -(D i).2) = limitD.2
        rw [add_left_comm,add_neg_cancel,add_zero]
    rw [hh]
  have hL : cadd (creal (ofQ sixteenQ)) czero = creal (ofQ sixteenQ) := by
    unfold cadd c106Add creal czero
    simp only [add_zero]
  rw [he,hL] at hsum
  obtain ⟨I,hi⟩ := limitD_inverse
  have ht := cconverges_const_mul I _ _ hsum
  have ht1 : (fun i => M I (M limitD (Fv i))) = Fv := by
    funext i
    rw [← r173Rotation_mul_assoc,hi,r173Rotation_mul_comm U,r173Rotation_mul_one]
  have ht2 : M I (creal (ofQ sixteenQ)) = limitMoment := by
    rw [← limitMoment_spec,← r173Rotation_mul_assoc,hi,r173Rotation_mul_comm U,r173Rotation_mul_one]
  rwa [ht1,ht2] at ht

theorem diagonal_moment_limit (phase : TreeN → C) (N : TreeN → TreeN)
    (hz : ∀ b, r173RotationUnit (phase b))
    (hd : CConverges (fun b => M (creal (scaleArity b)) (momentDenominator (R b) (phase b))) limitD)
    (hn : LongWindow N) :
    CConverges (fun b => outletFiniteMoment (R b) (phase b) (N b)) limitMoment := by
  apply cconv_prod_solve _ _ hd _ (fun b => finite_moment_bounds b (N b) (phase b) (hz b))
  have ha : CConverges (fun b => creal (scaleArity b * (𝟙 + -R b))) (creal (ofQ sixteenQ)) :=
    ⟨native_scaled_emission_limit,omegaRealConverges_constant 𝟘⟩
  have ht := power_correction_limit (fun b => b) N phase hz (diagonal_tail_limit N hn)
  have he := cconv_prod _ _ _ _ ha ht
  rw [r173Rotation_mul_one] at he
  have heq : (fun b => M (M (creal (scaleArity b)) (momentDenominator (R b) (phase b)))
                           (outletFiniteMoment (R b) (phase b) (N b))) =
      (fun b => M (creal (scaleArity b * (𝟙 + -R b)))
        (csub U (P (M (creal (R b)) (csq (phase b))) (N b)))) := by
    funext b
    unfold momentDenominator
    rw [r173Rotation_mul_assoc,outlet_finite_moment_factor,← r173Rotation_mul_assoc,← creal_mul]
  rw [heq]
  exact he

theorem diagonal_register_limit (phase : TreeN → C) (N : TreeN → TreeN)
    (hz : ∀ b, r173RotationUnit (phase b))
    (hd : CConverges (fun b => M (creal (scaleArity b)) (momentDenominator (R b) (phase b))) limitD)
    (hn : LongWindow N) :
    ConvergesTo (fun b => leftSum b U (phase b) (N b)) ((𝟙 + limitMoment.2) * c109Half) ∧
    ConvergesTo (fun b => rightSum b U (phase b) (N b)) ((𝟙 + -limitMoment.2) * c109Half) := by
  have hh := register_limit (fun b => b) N U phase limitMoment (diagonal_tail_limit N hn)
    (diagonal_moment_limit phase N hz hd hn)
  have hU : csq U = U := r173Rotation_mul_one U
  rwa [hU,r173Rotation_mul_comm U,r173Rotation_mul_one] at hh

def cubicWindow (b : TreeN) : TreeN := r248Arity b * (r248Arity b * r248Arity b)

theorem cubic_long_window : LongWindow cubicWindow := by
  intro k
  refine ⟨twoPow k,?_⟩
  intro b hb
  have hp := TOField.natCast_le (K := Q) (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
  change cn (twoPow k) * (r249P b * r249P b) ≤ natCast (r248Arity b * (r248Arity b * r248Arity b))
  rw [natCast_mul,natCast_mul]
  exact TOField.mul_le_mul_of_nonneg_right (mul_self_nonneg _) hp

theorem finite_mass_linear_bound (b n : TreeN) :
    sumRL (omegaChildPrefix n) (outletMass (R b)) ≤ ofQ (cn n) * (𝟙 + -R b) := by
  have hp : ∀ i, cl104Pow (R b) i ≤ 𝟙 := by
    intro i
    induction i with
    | nil => exact TreeR.le_refl _
    | cons d n ih =>
      cases d
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_survival_interval b).1) ih
      rw [mul_one] at hh
      exact TreeR.le_trans hh (TreeR.le_of_lt (native_outlet_survival_interval b).2)
  induction n with
  | nil =>
    change 𝟘 ≤ ofQ (𝟘 : Q)*(𝟙 + -R b)
    rw [ofQ_zero,zero_mul]
    exact TreeR.le_refl _
  | cons d n ih =>
    cases d
    change outletMass (R b) n + sumRL (omegaChildPrefix n) (outletMass (R b)) ≤
      ofQ (𝟙 + cn n) * (𝟙 + -R b)
    rw [ofQ_add,ofQ_one,right_distrib,one_mul]
    have hi := c109_sub_nonneg_of_le (TreeR.le_of_lt (native_outlet_survival_interval b).2)
    have hh := TreeR.mul_le_mul_of_nonneg_left hi (hp n)
    rw [mul_one] at hh
    exact TreeR.add_le_add hh ih

theorem short_window_mass_limit (N : TreeN → TreeN)
    (hn : ConvergesTo (fun b => ofQ (cn (N b) * (c109T b * c109T b))) 𝟘) :
    ConvergesTo (fun b => sumRL (omegaChildPrefix (N b)) (outletMass (R b))) 𝟘 := by
  have hlim := TreeR.converges_mul hn native_scaled_emission_limit
  rw [zero_mul] at hlim
  have he : (fun b => ofQ (cn (N b) * (c109T b * c109T b)) * (scaleArity b * (𝟙 + -R b))) =
      (fun b => ofQ (cn (N b)) * (𝟙 + -R b)) := by
    funext b
    unfold scaleArity
    rw [← mul_assoc,← ofQ_mul,mul_assoc]
    have hh : (c109T b * c109T b) * (r249P b * r249P b) = 𝟙 := by
      rw [mul_comm,mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]
    rw [hh,mul_one]
  rw [he] at hlim
  intro k
  obtain ⟨B,hB⟩ := hlim k
  refine ⟨B,?_⟩
  intro b hb
  have hp := sumRL_nonneg (f := outletMass (R b)) (omegaChildPrefix (N b))
    (fun j _ => TreeR.le_of_lt (native_outlet_emission_positive b j))
  refine ⟨TreeR.le_trans (finite_mass_linear_bound b (N b)) (hB b hb).1,?_⟩
  have heps := ofQ_le_ofQ (eps_nonneg (K := Q) k)
  rw [ofQ_zero] at heps
  exact c109_add_nonneg hp heps

theorem fast_window_mass_limit :
    ConvergesTo (fun b => sumRL (omegaChildPrefix (r248Arity b)) (outletMass (R b))) 𝟘 := by
  apply short_window_mass_limit
  have he : (fun b => ofQ (cn (r248Arity b) * (c109T b * c109T b))) =
      (fun b => ofQ (c109T b)) := by
    funext b
    change ofQ (r249P b * (c109T b * c109T b)) = _
    rw [← mul_assoc,c109_Pt,one_mul]
  rw [he]
  exact native_inverse_arity_converges

theorem fixed_window_mass_limit (n : TreeN) :
    ConvergesTo (fun b => sumRL (omegaChildPrefix n) (outletMass (R b))) 𝟘 := by
  apply short_window_mass_limit (fun _ => n)
  have ht := native_inverse_arity_converges
  have hh := TreeR.converges_mul (omegaRealConverges_constant (ofQ (cn n))) (TreeR.converges_mul ht ht)
  rw [zero_mul,mul_zero] at hh
  simp only [ofQ_mul]
  exact hh

theorem critical_window_lower :
    ∃ B, ∀ b, TreeN.PathLE B b →
      𝟙 + -ofQ (inv sixteenQ) ≤
        sumRL (omegaChildPrefix (r248Arity b * r248Arity b)) (outletMass (R b)) := by
  obtain ⟨B,hB⟩ := native_scaled_emission_limit o
  refine ⟨B,?_⟩
  intro b hb
  have hn := (hB b hb).2
  dsimp only [scaleArity] at hn
  rw [native_outlet_emission_factor,← ofQ_mul,← ofQ_add,eps_zero] at hn
  have hl := le_of_ofQ_le hn
  let n := r248Arity b * r248Arity b
  let t := cl104BetaSqQ b
  let r := 𝟙 + -t
  have hr : 𝟘 ≤ r := by
    unfold r t
    rw [cl104_one_sub_betaSq]
    exact mul_self_nonneg _
  have he : cl104Pow (R b) n = ofQ (cl104PowQ r n) := by
    unfold r t
    rw [cl104_powQ_ofQ,cl104_one_sub_betaSq,native_outlet_survival_value]
  have h1 : sixteenQ ≤ 𝟙 + cn n * t := by
    unfold n
    rw [natCast_mul,add_comm]
    exact hl
  have hpos := cl104_powQ_nonneg r hr n
  have hnn := TOField.mul_le_mul_of_nonneg_left hpos h1
  have hbase := cl104_bernoulli t (TOField.le_of_lt (cl104_beta_sq_pos b)) hr n
  have h16 : (𝟘 : Q) < sixteenQ := TOField.mul_pos (TOField.mul_pos c109_two_pos c109_two_pos)
    (TOField.mul_pos c109_two_pos c109_two_pos)
  have hbound := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos h16))
    (TOField.le_trans hnn hbase)
  rw [mul_assoc,mul_inv_cancel' (LocalStar.ne_zero_of_pos h16),mul_one,one_mul] at hbound
  rw [outlet_mass_prefix,he]
  apply TreeR.add_le_add_left
  rw [← ofQ_neg,← ofQ_neg]
  exact ofQ_le_ofQ (TOField.neg_le_neg hbound)

theorem fixed_arity_mass_limit (b : TreeN) :
    ConvergesTo (fun n => sumRL (omegaChildPrefix n) (outletMass (R b))) 𝟙 := by
  have hh := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg (fixed_tail_limit b))
  rw [neg_zero,add_zero] at hh
  have he : (fun n => sumRL (omegaChildPrefix n) (outletMass (R b))) =
      (fun n => 𝟙 + -cl104Pow (R b) n) := funext (outlet_mass_prefix (R b))
  rw [he]
  exact hh

theorem iterated_mass_limits_differ :
    (∀ b, ConvergesTo (fun n => sumRL (omegaChildPrefix n) (outletMass (R b))) 𝟙) ∧
    (∀ n, ConvergesTo (fun b => sumRL (omegaChildPrefix n) (outletMass (R b))) 𝟘) ∧
    (𝟘 : F) < 𝟙 := ⟨fixed_arity_mass_limit,fixed_window_mass_limit,TreeR.zero_lt_one⟩

theorem register_terms_nonneg (b : TreeN) (initial z : C) (hi : r173RotationUnit initial)
    (hz : r173RotationUnit z) (k : TreeN) :
    𝟘 ≤ outletMass (R b) k * responseWeight (outletPhase initial z k) ∧
    𝟘 ≤ outletMass (R b) k * complementaryWeight (outletPhase initial z k) := by
  have hu := outlet_phase_unit initial z hi hz k
  rw [rotating_register_weight _ hu,rotating_complementary_weight _ hu]
  have hp := TreeR.le_of_lt (native_outlet_emission_positive b k)
  have hh := TreeR.le_of_lt c109_half_pos
  exact ⟨c109_mul_nonneg hp (c109_mul_nonneg (c109_mul_self_nonneg _) hh),
    c109_mul_nonneg hp (c109_mul_nonneg (c109_mul_self_nonneg _) hh)⟩

theorem first_term_le_prefix (f : TreeN → F) (hf : ∀ i, 𝟘 ≤ f i) (n : TreeN) :
    f o ≤ sumRL (omegaChildPrefix (s n)) f := by
  induction n with
  | nil =>
    change f o ≤ f o + 𝟘
    rw [add_zero]
    exact TreeR.le_refl _
  | cons d n ih =>
    cases d
    change f o ≤ f (s n) + sumRL (omegaChildPrefix (s n)) f
    have hh := TreeR.add_le_add (hf (s n)) ih
    rwa [zero_add] at hh

theorem both_registers_positive (b : TreeN) (z : C) (hz : r173RotationUnit z) (n : TreeN) :
    𝟘 < outletMass (R b) o * c109Half ∧
    outletMass (R b) o * c109Half ≤ leftSum b U z (s n) ∧
    outletMass (R b) o * c109Half ≤ rightSum b U z (s n) := by
  have hh := register_terms_nonneg b U z r173Rotation_one_unit hz
  have hl := first_term_le_prefix (fun k => outletMass (R b) k * responseWeight (outletPhase U z k))
    (fun k => (hh k).1) n
  have hr := first_term_le_prefix (fun k => outletMass (R b) k * complementaryWeight (outletPhase U z k))
    (fun k => (hh k).2) n
  have hu : outletPhase U z o = U := r173Rotation_mul_one U
  have hright : complementaryWeight U = c109Half := by
    unfold complementaryWeight csq
    rw [r173Rotation_mul_one]
    change (𝟙 + -(𝟘 : F))*c109Half = _
    rw [neg_zero,add_zero,one_mul]
  rw [hu,outletComparisonValue.1] at hl
  rw [hu,hright] at hr
  exact ⟨TreeR.mul_pos (native_outlet_emission_positive b o) c109_half_pos,hl,hr⟩

theorem register_sum_eq_mass (b : TreeN) (initial z : C) (n : TreeN) :
    leftSum b initial z n + rightSum b initial z n = sumRL (omegaChildPrefix n) (outletMass (R b)) := by
  have hh := (outlet_register_prefix (R b) initial z n).2.2
  have he := congrArg (fun x : F => x + -cl104Pow (R b) n) hh
  rw [add_assoc,add_neg_cancel,add_zero] at he
  rw [outlet_mass_prefix]
  exact he

theorem nonneg_summand_zero_limit (f g : TreeN → F)
    (hf : ∀ b, 𝟘 ≤ f b) (hg : ∀ b, 𝟘 ≤ g b) (hs : ConvergesTo (fun b => f b + g b) 𝟘) :
    ConvergesTo f 𝟘 := by
  intro k
  obtain ⟨B,hB⟩ := hs k
  refine ⟨B,?_⟩
  intro b hb
  have hl := TreeR.add_le_add_left (f b) (hg b)
  rw [add_zero] at hl
  have he := ofQ_le_ofQ (eps_nonneg (K := Q) k)
  rw [ofQ_zero] at he
  exact ⟨TreeR.le_trans hl (hB b hb).1,c109_add_nonneg (hf b) he⟩

theorem fast_register_limit (initial : C) (phase : TreeN → C)
    (hi : r173RotationUnit initial) (hz : ∀ b, r173RotationUnit (phase b)) :
    ConvergesTo (fun b => leftSum b initial (phase b) (r248Arity b)) 𝟘 ∧
    ConvergesTo (fun b => rightSum b initial (phase b) (r248Arity b)) 𝟘 := by
  let l := fun b => leftSum b initial (phase b) (r248Arity b)
  let r := fun b => rightSum b initial (phase b) (r248Arity b)
  have hh := fun b => register_terms_nonneg b initial (phase b) hi (hz b)
  have hl : ∀ b, 𝟘 ≤ l b := fun b => sumRL_nonneg _ (fun k _ => (hh b k).1)
  have hr : ∀ b, 𝟘 ≤ r b := fun b => sumRL_nonneg _ (fun k _ => (hh b k).2)
  have he : (fun b => l b + r b) = (fun b => sumRL (omegaChildPrefix (r248Arity b)) (outletMass (R b))) :=
    funext (fun b => register_sum_eq_mass b initial (phase b) (r248Arity b))
  have hs : ConvergesTo (fun b => l b + r b) 𝟘 := by rw [he]; exact fast_window_mass_limit
  have he' : (fun b => r b + l b) = (fun b => l b + r b) := funext (fun b => add_comm _ _)
  have hs' : ConvergesTo (fun b => r b + l b) 𝟘 := by rw [he']; exact hs
  exact ⟨nonneg_summand_zero_limit l r hl hr hs,nonneg_summand_zero_limit r l hr hl hs'⟩

#print axioms fixed_outlet_exists_unique
#print axioms diagonal_moment_limit
#print axioms diagonal_register_limit
#print axioms cubic_long_window
#print axioms fast_register_limit
#print axioms critical_window_lower
#print axioms iterated_mass_limits_differ
#print axioms both_registers_positive
end CNNA.PaperFOutletLimit
