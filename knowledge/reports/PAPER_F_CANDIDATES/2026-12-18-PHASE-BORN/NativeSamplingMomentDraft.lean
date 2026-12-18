import Phase3_0212.CL104Outlet
import Phase3_0212.C109Feeder
import Phase3_0212.C109Clock
import Phase3_0212.CL106Covariance
import Rootless_Global.G673HaarIntrinsicComplexForm
import Foundation.RealListSums
import Rootless_Global.G0j34StrongGradientEnergyConvergence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex
namespace CNNA.PaperFNativeSampling

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "U" => r173RotationOne
local notation "h" => c109Half

abbrev cadd := c106Add
def cneg (a : C) : C := (-a.1,-a.2)
def czero : C := (𝟘,𝟘)
def creal (r : F) : C := (r,𝟘)
def csq (a : C) : C := M a a
def csum {α : Type} (L : List α) (f : α → C) : C :=
  (sumRL L (fun k => (f k).1),sumRL L (fun k => (f k).2))

theorem creal_mul (r t : F) : creal (r*t) = M (creal r) (creal t) :=
  (c106_scalar_mul r t).symm

theorem creal_scale (r : F) (z : C) : M (creal r) z = r179ComplexScale r z := by
  unfold creal r179ComplexScale r173RotationMul
  simp only [zero_mul,neg_zero,add_zero,zero_add]

theorem csum_nil {α : Type} (f : α → C) : csum [] f = czero := rfl
theorem csum_cons {α : Type} (k : α) (L : List α) (f : α → C) :
    csum (k::L) f = cadd (f k) (csum L f) := rfl

theorem csum_congr {α : Type} (L : List α) (f g : α → C) (he : ∀ k, f k = g k) :
    csum L f = csum L g := by
  apply Prod.ext
  · exact sumRL_congr L (fun k _ => congrArg Prod.fst (he k))
  · exact sumRL_congr L (fun k _ => congrArg Prod.snd (he k))

theorem cmul_add (a b c : C) : M a (cadd b c) = cadd (M a b) (M a c) := by
  rw [r173Rotation_mul_comm a (cadd b c),c106_mul_add_right,
    r173Rotation_mul_comm b a,r173Rotation_mul_comm c a]

theorem cmul_zero (a : C) : M a czero = czero := by
  unfold r173RotationMul czero
  simp only [mul_zero,neg_zero,add_zero]

theorem cmul_neg (a b : C) : M a (cneg b) = cneg (M a b) := by
  unfold r173RotationMul cneg
  simp only [mul_neg,neg_neg,neg_add]

theorem csum_mul_left {α : Type} (a : C) (f : α → C) (L : List α) :
    csum L (fun k => M a (f k)) = M a (csum L f) := by
  induction L with
  | nil => exact (cmul_zero a).symm
  | cons k L ih =>
    rw [csum_cons,csum_cons,ih,cmul_add]


private theorem cmul_left_comm (a b c : C) : M a (M b c) = M b (M a c) := by
  rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm a b,r173Rotation_mul_assoc]

theorem power_mul (a b : C) (n : TreeN) : P (M a b) n = M (P a n) (P b n) := by
  induction n with
  | nil => exact (r173Rotation_mul_one U).symm
  | cons d n ih =>
    cases d
    change P (M a b) (s n) = M (P a (s n)) (P b (s n))
    rw [r240_power_succ,r240_power_succ,r240_power_succ,ih,c106_mul_four]

theorem power_real (r : F) (n : TreeN) : P (creal r) n = creal (cl104Pow r n) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change P (creal r) (s n) = creal (cl104Pow r (s n))
    rw [r240_power_succ,cl104_pow_succ,ih,creal_mul]

theorem power_unit (z : C) (hz : r173RotationUnit z) (n : TreeN) : r173RotationUnit (P z n) :=
  c106_power_unit z hz n

def responseWeight (z : C) : F := (𝟙+(csq z).2)*h
def complementaryWeight (z : C) : F := (𝟙+ -(csq z).2)*h

private theorem left_square_polarization (x y k : F) :
    ((x+y)*(x+y))*k = (x*x+y*y)*k+(x*y)*(k+k) := by
  let X := PE.var o
  let Y := PE.var (s o)
  let K := PE.var (s (s o))
  exact polyCheck_sound (lookup [x,y,k]) (show polyCheck
    (((X+Y)*(X+Y))*K) (((X*X+Y*Y)*K)+(X*Y)*(K+K)) = true from by decide +kernel)

theorem rotating_register_weight (z : C) (hu : r173RotationUnit z) :
    responseWeight z = ((z.1+z.2)*(z.1+z.2))*h := by
  change (𝟙+(z.2*z.1+z.1*z.2))*h = _
  change z.1*z.1+z.2*z.2 = 𝟙 at hu
  rw [left_square_polarization,hu,c109_half_double,one_mul,mul_one,
    right_distrib,one_mul,mul_comm z.2 z.1,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem rotating_complementary_weight (z : C) (hu : r173RotationUnit z) :
    complementaryWeight z = ((z.1+ -z.2)*(z.1+ -z.2))*h := by
  change (𝟙+ -(z.2*z.1+z.1*z.2))*h = _
  change z.1*z.1+z.2*z.2 = 𝟙 at hu
  rw [left_square_polarization,r67C_id7,hu,c109_half_double,one_mul,mul_one,
    neg_add,right_distrib,one_mul,mul_comm z.2 z.1,right_distrib,← left_distrib,c109_half_double,mul_one,mul_neg]

theorem register_quadratic_pythagoras (x y : F) :
    ((x+y)*(x+y))*h+((x+ -y)*(x+ -y))*h = x*x+y*y := by
  rw [left_square_polarization,left_square_polarization,r67C_id7,c109_half_double,mul_one,mul_one,
    mul_neg,add_add_add_comm,add_neg_cancel,add_zero,← left_distrib,c109_half_double,mul_one]

theorem finite_weighted_response_unnormalized {α : Type} (L : List α) (mass : α → F) (z : α → C) :
    sumRL L (fun k => mass k*responseWeight (z k)) =
      (sumRL L mass + (csum L (fun k => M (creal (mass k)) (csq (z k)))).2)*h := by
  have he : ∀ k, mass k*responseWeight (z k) = h*(mass k + mass k*(csq (z k)).2) := by
    intro k
    unfold responseWeight
    rw [← mul_assoc,left_distrib,mul_one,mul_comm _ h]
  rw [sumRL_congr L (fun k _ => he k),sumRL_mul_left,sumRL_add]
  unfold csum
  dsimp only
  rw [mul_comm h]
  apply congrArg (fun x : F => (sumRL L mass+x)*h)
  apply sumRL_congr L
  intro k _
  rw [creal_scale]
  rfl

theorem finite_weighted_complementary_response {α : Type} (L : List α) (mass : α → F) (z : α → C) :
    sumRL L (fun k => mass k*complementaryWeight (z k)) =
      (sumRL L mass + -(csum L (fun k => M (creal (mass k)) (csq (z k)))).2)*h := by
  have he : ∀ k, mass k*complementaryWeight (z k) = h*(mass k + -(mass k*(csq (z k)).2)) := by
    intro k
    unfold complementaryWeight
    rw [← mul_assoc,left_distrib,mul_one,mul_neg,mul_comm _ h]
  rw [sumRL_congr L (fun k _ => he k),sumRL_mul_left,sumRL_add,sumRL_neg]
  unfold csum
  dsimp only
  rw [mul_comm h]
  apply congrArg (fun x : F => (sumRL L mass + -x)*h)
  apply sumRL_congr L
  intro k _
  rw [creal_scale]
  rfl

theorem finite_weighted_response {α : Type} (L : List α) (mass : α → F) (z : α → C)
    (hm : sumRL L mass = 𝟙) :
    sumRL L (fun k => mass k*responseWeight (z k)) =
      (𝟙+(csum L (fun k => M (creal (mass k)) (csq (z k)))).2)*h := by
  rw [finite_weighted_response_unnormalized,hm]

theorem finite_zero_harmonic_equal_weights {α : Type} (L : List α) (mass : α → F) (z : α → C)
    (hz : (csum L (fun k => M (creal (mass k)) (csq (z k)))).2 = 𝟘) :
    sumRL L (fun k => mass k*responseWeight (z k)) = sumRL L mass*h ∧
    sumRL L (fun k => mass k*complementaryWeight (z k)) = sumRL L mass*h := by
  rw [finite_weighted_response_unnormalized,finite_weighted_complementary_response,hz,neg_zero,add_zero]
  exact ⟨rfl,rfl⟩

abbrev csub := c106Diff
def sumPower (q : C) (n : TreeN) : C := csum (omegaChildPrefix n) (P q)

theorem geometric_prefix (q : C) (n : TreeN) : M (csub U q) (sumPower q n) = csub U (P q n) := by
  induction n with
  | nil =>
    change M (csub U q) czero = csub U U
    rw [cmul_zero]
    unfold csub c106Diff czero r173RotationOne
    simp only [add_neg_cancel]
  | cons d n ih =>
    cases d
    change M (csub U q) (cadd (P q n) (sumPower q n)) = csub U (P q (s n))
    rw [cmul_add,ih,r240_power_succ]
    have he : M (csub U q) (P q n) = csub (P q n) (M q (P q n)) := by
      change M (cadd U (cneg q)) (P q n) = cadd (P q n) (cneg (M q (P q n)))
      rw [r173Rotation_mul_comm (cadd U (cneg q)),cmul_add,cmul_neg,r173Rotation_mul_one,
        r173Rotation_mul_comm (P q n) q]
    rw [he]
    apply Prod.ext
    · change ((P q n).1 + -(M q (P q n)).1)+(U.1 + -(P q n).1) = U.1+ -(M q (P q n)).1
      rw [add_add_add_comm,add_comm (P q n).1 U.1,add_assoc,add_comm (-(M q (P q n)).1),
        ← add_assoc (P q n).1,add_neg_cancel,zero_add]
    · change ((P q n).2 + -(M q (P q n)).2)+(U.2 + -(P q n).2) = U.2+ -(M q (P q n)).2
      rw [add_add_add_comm,add_comm (P q n).2 U.2,add_assoc,add_comm (-(M q (P q n)).2),
        ← add_assoc (P q n).2,add_neg_cancel,zero_add]

def outletMass (r : F) (k : TreeN) : F := (𝟙+ -r)*cl104Pow r k
def outletPhase (initial multiplier : C) (k : TreeN) : C := M initial (P multiplier k)

theorem outlet_mass_prefix (r : F) (n : TreeN) :
    sumRL (omegaChildPrefix n) (outletMass r) = 𝟙+ -cl104Pow r n := by
  induction n with
  | nil => exact (add_neg_cancel (𝟙 : F)).symm
  | cons d n ih =>
    cases d
    change outletMass r n+sumRL (omegaChildPrefix n) (outletMass r) = 𝟙+ -cl104Pow r (s n)
    rw [ih,outletMass,cl104_pow_succ]
    let R := PE.var o
    let A := PE.var (s o)
    exact polyCheck_sound (lookup [r,cl104Pow r n]) (show polyCheck
      ((PE.one + -R)*A+(PE.one + -A)) (PE.one + -(R*A)) = true from by decide +kernel)

theorem outlet_phase_unit (initial z : C) (hi : r173RotationUnit initial)
    (hz : r173RotationUnit z) (k : TreeN) : r173RotationUnit (outletPhase initial z k) :=
  r173Rotation_mul_unit _ _ hi (power_unit z hz k)

def outletFiniteMoment (r : F) (z : C) (n : TreeN) : C :=
  M (creal (𝟙+ -r)) (sumPower (M (creal r) (csq z)) n)

theorem outlet_phase_moment (r : F) (initial z : C) (n : TreeN) :
    csum (omegaChildPrefix n) (fun k => M (creal (outletMass r k)) (csq (outletPhase initial z k))) =
      M (csq initial) (outletFiniteMoment r z n) := by
  unfold outletFiniteMoment sumPower
  rw [← csum_mul_left,← csum_mul_left]
  apply csum_congr
  intro k
  unfold outletMass outletPhase csq
  rw [creal_mul,c106_mul_four initial (P z k) initial (P z k),power_mul,power_mul, power_real]
  rw [r173Rotation_mul_assoc,cmul_left_comm (creal (cl104Pow r k)) (M initial initial),
    cmul_left_comm (creal (𝟙+ -r)) (M initial initial)]

theorem outlet_finite_moment_factor (r : F) (z : C) (n : TreeN) :
    M (csub U (M (creal r) (csq z))) (outletFiniteMoment r z n) =
      M (creal (𝟙+ -r)) (csub U (P (M (creal r) (csq z)) n)) := by
  unfold outletFiniteMoment
  rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (csub U (M (creal r) (csq z))),
    r173Rotation_mul_assoc,geometric_prefix]

theorem outlet_register_prefix (r : F) (initial z : C) (n : TreeN) :
    let l := sumRL (omegaChildPrefix n) (fun k => outletMass r k*responseWeight (outletPhase initial z k))
    let rt := sumRL (omegaChildPrefix n) (fun k => outletMass r k*complementaryWeight (outletPhase initial z k))
    let m := (M (csq initial) (outletFiniteMoment r z n)).2
    l = (𝟙+ -cl104Pow r n+m)*h ∧ rt = (𝟙+ -cl104Pow r n+ -m)*h ∧
    l+rt+cl104Pow r n = 𝟙 := by
  dsimp only
  have hl := finite_weighted_response_unnormalized (omegaChildPrefix n) (outletMass r) (outletPhase initial z)
  have hr := finite_weighted_complementary_response (omegaChildPrefix n) (outletMass r) (outletPhase initial z)
  rw [outlet_mass_prefix,outlet_phase_moment] at hl hr
  refine ⟨hl,hr,?_⟩
  rw [hl,hr,← right_distrib,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,← left_distrib,c109_half_double,mul_one,
    add_assoc,neg_add_cancel,add_zero]

def nativeOutletSurvival (b : TreeN) : F := cl104A b*cl104A b

theorem native_outlet_amplitude_pos (b : TreeN) : 𝟘 < cl104A b := by
  let c : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
  have hl := (p3cy_adjacent_angle_strict b c).1
  let t := c109T b
  let L := ffGapAdjacent b
  let two : QStar := 𝟙+𝟙
  let eight := two*(two*two)
  have ht := TOField.le_of_lt (c109_t_pos b)
  have hu := c109_one_sub_two_t b
  have h8 : (𝟘 : QStar) ≤ 𝟙 + -(eight*L) := by
    have he : 𝟙 + -(eight*L) = (𝟙+ -(t+t))*(𝟙+(t+t)*(𝟙+ -(t+t))) := by
      unfold L eight two
      rw [c109_lam_t]
      change 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*((t*t)*(𝟙+ -t))) = _
      let T := PE.var o
      let D := PE.one+PE.one
      exact polyCheck_sound (lookup [t]) (show polyCheck
        (PE.one + -((D*(D*D))*((T*T)*(PE.one+ -T))))
        ((PE.one+ -(T+T))*(PE.one+(T+T)*(PE.one+ -(T+T)))) = true from by decide +kernel)
    rw [he]
    exact TOField.mul_nonneg hu (c109_q_add_nonneg (TOField.le_of_lt TOField.zero_lt_one)
      (TOField.mul_nonneg (c109_q_add_nonneg ht ht) hu))
  have hA : cl104AQ b = (𝟙+ -(eight*L)) + eight*(L*L) := by
    unfold cl104AQ
    change 𝟙 + -(eight*(L*(𝟙+ -L))) = _
    let A := PE.var o
    let B := PE.var (s o)
    exact polyCheck_sound (lookup [eight,L]) (show polyCheck
      (PE.one + -(A*(B*(PE.one+ -B)))) (PE.one + -(A*B)+A*(B*B)) = true from by decide +kernel)
  have hpos : (𝟘 : QStar) < eight*(L*L) :=
    TOField.mul_pos (TOField.mul_pos c109_two_pos (TOField.mul_pos c109_two_pos c109_two_pos))
      (TOField.mul_pos hl hl)
  rw [cl104_a_rational,hA,← ofQ_zero]
  have hh := TOField.add_lt_add_of_le_of_lt h8 hpos
  rw [zero_add] at hh
  exact ofQ_lt_ofQ hh

theorem native_outlet_survival_value (b : TreeN) :
    nativeOutletSurvival b = ofQ (cl104AQ b*cl104AQ b) := by
  unfold nativeOutletSurvival
  rw [cl104_a_rational,ofQ_mul]

theorem native_outlet_emission_factor (b : TreeN) :
    𝟙+ -nativeOutletSurvival b = ofQ (cl104BetaSqQ b) := by
  rw [native_outlet_survival_value,← ofQ_one,← ofQ_neg,← ofQ_add]
  apply congrArg ofQ
  rw [← cl104_one_sub_betaSq,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem native_outlet_survival_interval (b : TreeN) :
    𝟘 < nativeOutletSurvival b ∧ nativeOutletSurvival b < 𝟙 := by
  refine ⟨TreeR.mul_pos (native_outlet_amplitude_pos b) (native_outlet_amplitude_pos b),?_⟩
  have hp : (𝟘 : F) < 𝟙+ -nativeOutletSurvival b := by
    rw [native_outlet_emission_factor,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
  rw [TreeR.lt_def,neg_zero,add_zero] at hp
  exact hp

theorem native_outlet_emission_positive (b k : TreeN) :
    𝟘 < outletMass (nativeOutletSurvival b) k := by
  unfold outletMass
  have hp : (𝟘 : F) < 𝟙+ -nativeOutletSurvival b := by
    rw [native_outlet_emission_factor,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
  apply TreeR.mul_pos hp
  induction k with
  | nil => exact TreeR.zero_lt_one
  | cons d n ih =>
    cases d
    exact TreeR.mul_pos (native_outlet_survival_interval b).1 ih

private theorem power_square (a : F) (n : TreeN) :
    cl104Pow (a*a) n = cl104Pow a n*cl104Pow a n := by
  induction n with
  | nil => exact (mul_one (𝟙 : F)).symm
  | cons d n ih =>
    cases d
    change cl104Pow (a*a) (s n) = cl104Pow a (s n)*cl104Pow a (s n)
    rw [cl104_pow_succ,cl104_pow_succ,ih,mul_mul_mul_comm a a (cl104Pow a n)]

theorem native_outlet_emission_weight (p : OmegaNode o) (g : FFLateralSite) (b k : TreeN) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_scale p
      (cl104Beta b*cl104Pow (cl104A b) k) (ffLateralOut p g TreeN.one)) =
      outletMass (nativeOutletSurvival b) k := by
  rw [omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (ffLateralOut p g TreeN.one),
    cl104_gVV,mul_one,mul_mul_mul_comm (cl104Beta b) (cl104Pow (cl104A b) k) (cl104Beta b),
    cl104_beta_sq_rational,← power_square,outletMass,native_outlet_emission_factor]
  rfl

theorem native_outlet_tail_mass (p : OmegaNode o) (g : FFLateralSite)
    (k : Child (r248Arity g.arity)) (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)
    (b n : TreeN) :
    omegaHaarCompletion_energy p (cl104Tail p g k b n) =
      sumRL (omegaChildPrefix n) (outletMass (nativeOutletSurvival b)) := by
  rw [outlet_mass_prefix,← omegaHaarCompletion_pair_self,cl104_tail_energy p g k ho hi]
  unfold nativeOutletSurvival
  rw [power_square]

theorem binary_lambda_exact : ffGapAdjacent o = eps (s (s TreeN.one)) := by
  unfold ffGapAdjacent
  rw [p3cy_adjacent_lambda_exact]
  change inv (r249P o)*inv (r249P o)*(natCast (K := QStar) TreeN.one*inv (r249P o)) = _
  rw [natCast_one,one_mul]
  change eps (K := QStar) TreeN.one * eps TreeN.one * eps TreeN.one = _
  rw [← eps_add TreeN.one TreeN.one]
  exact (eps_add (s TreeN.one) TreeN.one).symm

theorem smallest_amplitude : cl104AQ o = eps (s (s TreeN.one)) := by
  unfold cl104AQ
  rw [binary_lambda_exact]
  let e := eps (K := QStar) (s (s TreeN.one))
  have he : ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*e = 𝟙 := by
    change ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(eps (K := QStar) (s (s TreeN.one))) = _
    have hc : ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)) : QStar) = natCast (twoPow (s (s TreeN.one))) := by
      change ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)) : QStar) =
        𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+(𝟙+𝟘)))))))
      rw [add_zero]
      let O := PE.one
      exact polyCheck_sound (lookup ([] : List QStar)) (show polyCheck
        ((O+O)*((O+O)*(O+O))) (O+(O+(O+(O+(O+(O+(O+O))))))) = true from by decide +kernel)
    rw [hc,natCast_twoPow_mul_eps]
  change 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(e*(𝟙+ -e))) = e
  rw [← mul_assoc,he,one_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem smallest_survival : nativeOutletSurvival o = ofQ (eps (K := QStar) (s (s TreeN.one)+s (s TreeN.one))) := by
  rw [native_outlet_survival_value,smallest_amplitude,eps_add]

theorem native_outlet_smallest_arity :
    let e := ofQ (eps (K := QStar) (s (s TreeN.one)+s (s TreeN.one)))
    outletMass (nativeOutletSurvival o) o = 𝟙+ -e ∧
    outletMass (nativeOutletSurvival o) TreeN.one = (𝟙+ -e)*e ∧
    cl104Pow (nativeOutletSurvival o) (s TreeN.one) = e*e := by
  dsimp only
  rw [smallest_survival]
  unfold outletMass
  change (𝟙+ -_)*𝟙 = _ ∧ (𝟙+ -_)*(_*𝟙) = _ ∧ _*(_*𝟙) = _
  simp only [mul_one]
  exact ⟨True.intro,True.intro,True.intro⟩

def momentDenominator (r : F) (z : C) : C := csub U (M (creal r) (csq z))
def MomentSpec (r : F) (z v : C) : Prop :=
  M (momentDenominator r z) v = creal (𝟙+ -r)

def momentOfInverse (r : F) (z : C) (d : F) : C :=
  M (creal (𝟙+ -r)) (M (creal d) (r173RotationInv (momentDenominator r z)))

theorem momentOfInverse_spec (r : F) (z : C) (d : F)
    (hi : d*r173RotationNorm (momentDenominator r z) = 𝟙) :
    MomentSpec r z (momentOfInverse r z d) := by
  unfold MomentSpec momentOfInverse
  let D := momentDenominator r z
  change M D (M (creal (𝟙+ -r)) (M (creal d) (r173RotationInv D))) = _
  rw [cmul_left_comm D (creal (𝟙+ -r)),cmul_left_comm D (creal d),
    c106_mul_conj]
  change M (creal (𝟙+ -r)) (M (creal d) (creal (r173RotationNorm D))) = _
  rw [← creal_mul,hi]
  exact r173Rotation_mul_one _

private theorem coord_sq_le_norm (z : C) :
    z.1*z.1 ≤ r173RotationNorm z ∧ z.2*z.2 ≤ r173RotationNorm z := by
  have ha := omegaReal_square_nonneg z.1
  have hb := omegaReal_square_nonneg z.2
  have hl := TreeR.add_le_add_left (z.1*z.1) hb
  have hr := TreeR.add_le_add_right (z.2*z.2) ha
  rw [add_zero] at hl
  rw [zero_add] at hr
  exact ⟨hl,hr⟩

theorem unit_coord_bounds (z : C) (hz : r173RotationUnit z) :
    z.1 ≤ 𝟙 ∧ -z.1 ≤ 𝟙 ∧ z.2 ≤ 𝟙 ∧ -z.2 ≤ 𝟙 := by
  obtain ⟨hl,hr⟩ := coord_sq_le_norm z
  change r173RotationNorm z = 𝟙 at hz
  rw [hz] at hl hr
  have h1 := r67C_abs_le_of_sq_le z.1 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one) (by rwa [mul_one])
  have h2 := r67C_abs_le_of_sq_le z.2 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one) (by rwa [mul_one])
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩

theorem denominator_lower (r : F) (z : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) :
    (𝟙+ -r)*(𝟙+ -r) ≤ r173RotationNorm (momentDenominator r z) ∧
    𝟘 < r173RotationNorm (momentDenominator r z) := by
  let D := momentDenominator r z
  have hp : (𝟘 : F) < 𝟙+ -r := by
    have hh := TreeR.add_lt_add_right (-r) hr1
    rwa [add_neg_cancel] at hh
  have he : 𝟙+ -r ≤ D.1 := by
    change 𝟙+ -r ≤ 𝟙+ -((M (creal r) (csq z)).1)
    rw [creal_scale]
    change 𝟙+ -r ≤ 𝟙+ -(r*(csq z).1)
    have hq := (unit_coord_bounds (csq z) (r173Rotation_mul_unit _ _ hz hz)).1
    have hh := TreeR.mul_le_mul_of_nonneg_left hr hq
    rw [mul_one] at hh
    have hb : -r ≤ -(r*(csq z).1) := by
      rw [TreeR.le_def,neg_neg,add_comm]
      exact hh
    exact TreeR.add_le_add_left 𝟙 hb
  have hs := c109_sq_le_sq (TreeR.le_of_lt hp) he
  have hl := TreeR.le_trans hs (coord_sq_le_norm D).1
  exact ⟨hl,TreeR.lt_of_lt_of_le (TreeR.mul_pos hp hp) hl⟩

theorem moment_inverse (r : F) (z : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) :
    ∃ d : F, d*r173RotationNorm (momentDenominator r z) = 𝟙 := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr (denominator_lower r z hr hr1 hz).2)
  exact ⟨d,by rw [mul_comm]; exact hd⟩

theorem moment_exists (r : F) (z : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) : ∃ v, MomentSpec r z v := by
  obtain ⟨d,hd⟩ := moment_inverse r z hr hr1 hz
  exact ⟨_,momentOfInverse_spec r z d hd⟩

theorem denominator_inverse (r : F) (z : C) (d : F)
    (hi : d*r173RotationNorm (momentDenominator r z) = 𝟙) :
    M (M (creal d) (r173RotationInv (momentDenominator r z))) (momentDenominator r z) = U := by
  rw [r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv _),c106_mul_conj]
  change M (creal d) (creal (r173RotationNorm (momentDenominator r z))) = _
  rw [← creal_mul,hi]
  rfl

theorem moment_unique (r : F) (z v w : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) (hv : MomentSpec r z v) (hw : MomentSpec r z w) : v = w := by
  obtain ⟨d,hd⟩ := moment_inverse r z hr hr1 hz
  let I := M (creal d) (r173RotationInv (momentDenominator r z))
  have he := congrArg (M I) (hv.trans hw.symm)
  rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,denominator_inverse r z d hd,
    r173Rotation_mul_comm U v,r173Rotation_mul_comm U w,r173Rotation_mul_one,r173Rotation_mul_one] at he
  exact he

theorem outlet_finite_moment_closed (r : F) (z v : C) (n : TreeN)
    (hr : 𝟘 ≤ r) (hr1 : r < 𝟙) (hz : r173RotationUnit z) (hv : MomentSpec r z v) :
    outletFiniteMoment r z n = M v (csub U (P (M (creal r) (csq z)) n)) := by
  obtain ⟨d,hd⟩ := moment_inverse r z hr hr1 hz
  let I := M (creal d) (r173RotationInv (momentDenominator r z))
  have he := outlet_finite_moment_factor r z n
  change M (momentDenominator r z) (outletFiniteMoment r z n) = _ at he
  rw [← hv, r173Rotation_mul_assoc] at he
  have hh := congrArg (M I) he
  rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,denominator_inverse r z d hd,
    r173Rotation_mul_comm U, r173Rotation_mul_one,r173Rotation_mul_comm U, r173Rotation_mul_one] at hh
  exact hh

theorem moment_norm_bound (r : F) (z v : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) (hv : MomentSpec r z v) : r173RotationNorm v ≤ 𝟙 := by
  have hh := congrArg r173RotationNorm hv
  rw [r173Rotation_norm_mul] at hh
  change r173RotationNorm (momentDenominator r z)*r173RotationNorm v = r173RotationNorm (𝟙+ -r,𝟘) at hh
  rw [c106_scalar_norm] at hh
  obtain ⟨hlo,hpos⟩ := denominator_lower r z hr hr1 hz
  apply TreeR.le_of_not_lt
  intro hlt
  have hp := TreeR.mul_lt_mul_of_pos_left hpos hlt
  rw [mul_one,hh] at hp
  exact TreeR.not_lt_of_le hlo hp

theorem moment_coord_bounds (r : F) (z v : C) (hr : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hz : r173RotationUnit z) (hv : MomentSpec r z v) :
    v.1 ≤ 𝟙 ∧ -v.1 ≤ 𝟙 ∧ v.2 ≤ 𝟙 ∧ -v.2 ≤ 𝟙 := by
  obtain ⟨hl,hh⟩ := coord_sq_le_norm v
  have hb := moment_norm_bound r z v hr hr1 hz hv
  have h1 := r67C_abs_le_of_sq_le v.1 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
    (by rw [mul_one]; exact TreeR.le_trans hl hb)
  have h2 := r67C_abs_le_of_sq_le v.2 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
    (by rw [mul_one]; exact TreeR.le_trans hh hb)
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩

def twoQ : QStar := 𝟙+𝟙
def fourQ : QStar := twoQ*twoQ
def fiveQ : QStar := fourQ+𝟙
def eightQ : QStar := twoQ*fourQ
def sixteenQ : QStar := fourQ*fourQ
def fifthQ : QStar := inv fiveQ

theorem five_pos : (𝟘 : QStar) < fiveQ := by
  have hh := TOField.add_lt_add_of_lt_of_le (TOField.mul_pos c109_two_pos c109_two_pos)
    (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
  rwa [zero_add] at hh

theorem fifth_inverse : fiveQ*fifthQ = 𝟙 := mul_inv_cancel' (LocalStar.ne_zero_of_pos five_pos)

def limitD : C := (ofQ sixteenQ,-ofQ eightQ)
def limitMoment : C := (ofQ (fourQ*fifthQ),ofQ (twoQ*fifthQ))

theorem limitMoment_spec : M limitD limitMoment = creal (ofQ sixteenQ) := by
  apply Prod.ext
  · change ofQ sixteenQ*ofQ (fourQ*fifthQ) + -((-ofQ eightQ)*ofQ (twoQ*fifthQ)) = ofQ sixteenQ
    rw [← ofQ_neg,← ofQ_mul,← ofQ_mul,← ofQ_neg,← ofQ_add]
    apply congrArg ofQ
    have he : sixteenQ*(fourQ*fifthQ) + -((-eightQ)*(twoQ*fifthQ)) =
        sixteenQ*(fiveQ*fifthQ) := by
      unfold sixteenQ eightQ fiveQ fourQ twoQ
      let Ff := PE.var o
      let T := PE.one+PE.one
      let V := T*T
      exact polyCheck_sound (lookup [fifthQ]) (show polyCheck
        ((V*V)*(V*Ff) + -((-(T*V))*(T*Ff))) ((V*V)*((V+PE.one)*Ff)) = true from by decide +kernel)
    rw [he,fifth_inverse,mul_one]
  · change (-ofQ eightQ)*ofQ (fourQ*fifthQ)+ofQ sixteenQ*ofQ (twoQ*fifthQ) = 𝟘
    rw [← ofQ_neg,← ofQ_mul,← ofQ_mul,← ofQ_add,← ofQ_zero]
    apply congrArg ofQ
    unfold sixteenQ eightQ fourQ twoQ
    let Ff := PE.var o
    let T := PE.one+PE.one
    let V := T*T
    exact polyCheck_sound (lookup [fifthQ]) (show polyCheck
      ((-(T*V))*(V*Ff)+(V*V)*(T*Ff)) PE.zero = true from by decide +kernel)

theorem limitD_inverse : ∃ I : C, M I limitD = U := by
  have hp : (𝟘 : F) < limitD.1 := by
    change 𝟘 < ofQ sixteenQ
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos (TOField.mul_pos c109_two_pos c109_two_pos)
      (TOField.mul_pos c109_two_pos c109_two_pos))
  have hs := TreeR.mul_pos hp hp
  have hn := TreeR.lt_of_lt_of_le hs (coord_sq_le_norm limitD).1
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hn)
  refine ⟨M (creal d) (r173RotationInv limitD),?_⟩
  rw [r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv limitD),c106_mul_conj]
  change M (creal d) (creal (r173RotationNorm limitD)) = _
  rw [← creal_mul,mul_comm,hd]
  rfl

theorem outletComparisonValue :
    responseWeight U = h ∧ (𝟙+limitMoment.2)*h = ofQ ((fiveQ+twoQ)*inv (twoQ*fiveQ)) := by
  constructor
  · unfold responseWeight csq
    rw [r173Rotation_mul_one]
    change (𝟙+𝟘)*h = h
    rw [add_zero,one_mul]
  · change (𝟙+ofQ (twoQ*fifthQ))*ofQ (inv twoQ) = _
    rw [← ofQ_one,← ofQ_add,← ofQ_mul]
    apply congrArg ofQ
    rw [← fifth_inverse,← right_distrib,mul_assoc]
    have he : inv (twoQ*fiveQ) = inv twoQ * fifthQ :=
      inv_mul_distrib (LocalStar.ne_zero_of_pos c109_two_pos) (LocalStar.ne_zero_of_pos five_pos)
    rw [he,mul_comm fifthQ (inv twoQ)]

def CConverges (f : TreeN → C) (L : C) : Prop :=
  TreeR.ConvergesTo (fun n => (f n).1) L.1 ∧ TreeR.ConvergesTo (fun n => (f n).2) L.2

private theorem close_bound (x : F) (hx : x ≤ 𝟙) (hn : -x ≤ 𝟙) : TreeR.RClose x 𝟘 (𝟙 : QStar) := by
  apply (TreeR.rclose_zero_iff _ _).2
  rw [ofQ_one]
  constructor
  · exact hx
  · rw [add_comm]
    change (𝟙+ -(-x)).RNonneg at hn
    rwa [neg_neg] at hn

theorem converges_bounded_mul_zero (f g : TreeN → F)
    (hf : TreeR.ConvergesTo f 𝟘) (hg : ∀ n, g n ≤ 𝟙 ∧ -g n ≤ 𝟙) :
    TreeR.ConvergesTo (fun n => f n*g n) 𝟘 := by
  intro k
  obtain ⟨N,hN⟩ := hf k
  refine ⟨N,?_⟩
  intro n hn
  have hh := TreeR.rclose_mul_zero (close_bound (g n) (hg n).1 (hg n).2) (hN n hn)
  rw [one_mul,mul_comm (g n)] at hh
  exact hh

theorem cconverges_const_mul (a : C) (f : TreeN → C) (L : C) (hf : CConverges f L) :
    CConverges (fun n => M a (f n)) (M a L) := by
  refine ⟨?_,?_⟩
  · exact TreeR.converges_add
      (TreeR.converges_mul (omegaRealConverges_constant a.1) hf.1)
      (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant a.2) hf.2))
  · exact TreeR.converges_add
      (TreeR.converges_mul (omegaRealConverges_constant a.2) hf.1)
      (TreeR.converges_mul (omegaRealConverges_constant a.1) hf.2)

theorem cconverges_add (f g : TreeN → C) (A B : C) (hf : CConverges f A) (hg : CConverges g B) :
    CConverges (fun n => cadd (f n) (g n)) (cadd A B) :=
  ⟨TreeR.converges_add hf.1 hg.1,TreeR.converges_add hf.2 hg.2⟩

theorem cconverges_bounded_mul_zero (f g : TreeN → C) (hf : CConverges f czero)
    (hg : ∀ n, (g n).1 ≤ 𝟙 ∧ -(g n).1 ≤ 𝟙 ∧ (g n).2 ≤ 𝟙 ∧ -(g n).2 ≤ 𝟙) :
    CConverges (fun n => M (f n) (g n)) czero := by
  have h11 := converges_bounded_mul_zero (fun n => (f n).1) (fun n => (g n).1) hf.1
    (fun n => ⟨(hg n).1,(hg n).2.1⟩)
  have h22 := converges_bounded_mul_zero (fun n => (f n).2) (fun n => (g n).2) hf.2
    (fun n => ⟨(hg n).2.2.1,(hg n).2.2.2⟩)
  have h21 := converges_bounded_mul_zero (fun n => (f n).2) (fun n => (g n).1) hf.2
    (fun n => ⟨(hg n).1,(hg n).2.1⟩)
  have h12 := converges_bounded_mul_zero (fun n => (f n).1) (fun n => (g n).2) hf.1
    (fun n => ⟨(hg n).2.2.1,(hg n).2.2.2⟩)
  have hl := TreeR.converges_add h11 (TreeR.converges_neg h22)
  have hh := TreeR.converges_add h21 h12
  rw [neg_zero,add_zero] at hl
  rw [add_zero] at hh
  exact ⟨hl,hh⟩

theorem cconverges_diff_const (f : TreeN → C) (L : C) (hf : CConverges f L) :
    CConverges (fun n => csub L (f n)) czero := by
  have hl := TreeR.converges_add (omegaRealConverges_constant L.1) (TreeR.converges_neg hf.1)
  have hh := TreeR.converges_add (omegaRealConverges_constant L.2) (TreeR.converges_neg hf.2)
  rw [add_neg_cancel] at hl hh
  exact ⟨hl,hh⟩

private theorem cconverges_congr (f g : TreeN → C) (A B : C)
    (he : ∀ n, f n = g n) (hAB : A = B) (hf : CConverges f A) : CConverges g B := by
  have hfg : f = g := funext he
  rw [← hfg,← hAB]
  exact hf

theorem scaled_moment_limit (scale survival : TreeN → F) (phase v : TreeN → C)
    (hr : ∀ n, 𝟘 ≤ survival n ∧ survival n < 𝟙)
    (hz : ∀ n, r173RotationUnit (phase n))
    (hv : ∀ n, MomentSpec (survival n) (phase n) (v n))
    (hn : TreeR.ConvergesTo (fun n => scale n*(𝟙+ -survival n)) (ofQ sixteenQ))
    (hd : CConverges (fun n => M (creal (scale n)) (momentDenominator (survival n) (phase n))) limitD) :
    CConverges v limitMoment := by
  let Dn := fun n => M (creal (scale n)) (momentDenominator (survival n) (phase n))
  let An := fun n => creal (scale n*(𝟙+ -survival n))
  have hA : CConverges An (creal (ofQ sixteenQ)) := ⟨hn,omegaRealConverges_constant 𝟘⟩
  have hMul : ∀ n, M (Dn n) (v n) = An n := by
    intro n
    unfold Dn An
    rw [r173Rotation_mul_assoc,hv n,← creal_mul]
  have hb : ∀ n, (v n).1 ≤ 𝟙 ∧ -(v n).1 ≤ 𝟙 ∧ (v n).2 ≤ 𝟙 ∧ -(v n).2 ≤ 𝟙 :=
    fun n => moment_coord_bounds _ _ _ (hr n).1 (hr n).2 (hz n) (hv n)
  have hErr := cconverges_bounded_mul_zero (fun n => csub limitD (Dn n)) v
    (cconverges_diff_const Dn limitD hd) hb
  have hsum := cconverges_add An (fun n => M (csub limitD (Dn n)) (v n))
    (creal (ofQ sixteenQ)) czero hA hErr
  have he : ∀ n, cadd (An n) (M (csub limitD (Dn n)) (v n)) = M limitD (v n) := by
    intro n
    rw [← hMul]
    change c106Add (M (Dn n) (v n)) (M (csub limitD (Dn n)) (v n)) = _
    rw [← c106_mul_add_right]
    have hh : cadd (Dn n) (csub limitD (Dn n)) = limitD := by
      apply Prod.ext
      · change (Dn n).1 + (limitD.1 + -(Dn n).1) = limitD.1
        rw [add_left_comm,add_neg_cancel,add_zero]
      · change (Dn n).2 + (limitD.2 + -(Dn n).2) = limitD.2
        rw [add_left_comm,add_neg_cancel,add_zero]
    change M (cadd (Dn n) (csub limitD (Dn n))) (v n) = _
    rw [hh]
  have hL : cadd (creal (ofQ sixteenQ)) czero = creal (ofQ sixteenQ) := by
    unfold cadd c106Add creal czero
    simp only [add_zero]
  have hD := cconverges_congr _ _ _ _ he hL hsum
  obtain ⟨I,hi⟩ := limitD_inverse
  have ht := cconverges_const_mul I (fun n => M limitD (v n)) (creal (ofQ sixteenQ)) hD
  apply cconverges_congr _ _ _ _ _ _ ht
  · intro n
    rw [← r173Rotation_mul_assoc,hi,r173Rotation_mul_comm U,r173Rotation_mul_one]
  · rw [← limitMoment_spec,← r173Rotation_mul_assoc,hi,r173Rotation_mul_comm U,r173Rotation_mul_one]

theorem native_inverse_arity_converges :
    TreeR.ConvergesTo (fun b => ofQ (c109T b)) (𝟘 : F) := by
  intro k
  refine ⟨twoPow k,?_⟩
  intro b hb
  have hp : natCast (K := QStar) (twoPow k) ≤ r249P b := by
    change natCast (K := QStar) (twoPow k) ≤ natCast (s (s b))
    exact TOField.natCast_le (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
  constructor
  · rw [zero_add]
    exact ofQ_le_ofQ (TOField.inv_le_inv (natCast_twoPow_pos k) hp)
  · rw [← ofQ_add,← ofQ_zero]
    exact ofQ_le_ofQ (c109_q_add_nonneg (TOField.le_of_lt (c109_t_pos b)) (TOField.le_of_lt (eps_pos k)))

theorem native_lambda_converges :
    TreeR.ConvergesTo (fun b => ofQ (ffGapAdjacent b)) (𝟘 : F) := by
  have ht := native_inverse_arity_converges
  have hlim := TreeR.converges_mul (TreeR.converges_mul ht ht)
    (TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg ht))
  rw [zero_mul,neg_zero,add_zero,zero_mul] at hlim
  have he : (fun b => ofQ (ffGapAdjacent b)) =
      (fun b => (ofQ (c109T b)*ofQ (c109T b))*(𝟙 + -ofQ (c109T b))) := by
    funext b
    rw [c109_lam_t,ofQ_mul,ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
  rw [he]
  exact hlim

def scaleArity (b : TreeN) : F := ofQ (r249P b*r249P b)

theorem native_scaled_emission_exact (b : TreeN) :
    scaleArity b*(𝟙 + -nativeOutletSurvival b) =
      ofQ (sixteenQ*(𝟙 + -c109T b)*(𝟙 + -ffGapAdjacent b)*
        ((𝟙 + -(twoQ*ffGapAdjacent b))*(𝟙 + -(twoQ*ffGapAdjacent b)))) := by
  unfold scaleArity
  rw [native_outlet_emission_factor,← ofQ_mul]
  apply congrArg ofQ
  let p := r249P b
  let t := c109T b
  let l := ffGapAdjacent b
  let v := (𝟙 + -(twoQ*l))*(𝟙 + -(twoQ*l))
  have hpt : (p*p)*(t*t) = 𝟙 := by
    have he : (p*p)*(t*t) = (p*t)*(p*t) := by
      let X := PE.var o
      let Y := PE.var (s o)
      exact polyCheck_sound (lookup [p,t]) (show polyCheck ((X*X)*(Y*Y)) ((X*Y)*(X*Y)) = true from by decide +kernel)
    rw [he,c109_Pt b,one_mul]
  have hl : (p*p)*l = 𝟙 + -t := by
    change (p*p)*ffGapAdjacent b = _
    rw [c109_lam_t,← mul_assoc,hpt,one_mul]
  change (p*p)*(sixteenQ*(l*(𝟙 + -l))*v) = sixteenQ*(𝟙 + -t)*(𝟙 + -l)*v
  have he : (p*p)*(sixteenQ*(l*(𝟙 + -l))*v) = sixteenQ*((p*p)*l)*(𝟙 + -l)*v := by
    let X := PE.var o
    let Y := PE.var (s o)
    let L := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [p,sixteenQ,l,v])
      (show polyCheck ((X*X)*(Y*(L*(PE.one + -L))*V)) (Y*((X*X)*L)*(PE.one + -L)*V) = true from by decide +kernel)
  rw [he,hl]

theorem native_scaled_emission_limit :
    TreeR.ConvergesTo (fun b => scaleArity b*(𝟙 + -nativeOutletSurvival b)) (ofQ sixteenQ) := by
  have ht := native_inverse_arity_converges
  have hl := native_lambda_converges
  have h1 := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg ht)
  have h2 := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hl)
  have h3 := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
    (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant (ofQ twoQ)) hl))
  have hh := TreeR.converges_mul (TreeR.converges_mul (TreeR.converges_mul
    (omegaRealConverges_constant (ofQ sixteenQ)) h1) h2) (TreeR.converges_mul h3 h3)
  simp only [mul_zero,neg_zero,add_zero,mul_one] at hh
  have he : (fun b => scaleArity b*(𝟙 + -nativeOutletSurvival b)) =
      (fun b => ofQ sixteenQ*(𝟙 + -ofQ (c109T b))*(𝟙 + -ofQ (ffGapAdjacent b))*
        ((𝟙 + -(ofQ twoQ*ofQ (ffGapAdjacent b)))*(𝟙 + -(ofQ twoQ*ofQ (ffGapAdjacent b))))) := by
    funext b
    rw [native_scaled_emission_exact]
    simp only [ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
  rw [he]
  exact hh

theorem native_scaled_moment_limit (phase v : TreeN → C)
    (hz : ∀ n, r173RotationUnit (phase n))
    (hv : ∀ n, MomentSpec (nativeOutletSurvival n) (phase n) (v n))
    (hd : CConverges (fun n => M (creal (scaleArity n))
      (momentDenominator (nativeOutletSurvival n) (phase n))) limitD) :
    CConverges v limitMoment :=
  scaled_moment_limit scaleArity nativeOutletSurvival phase v
    (fun n => ⟨TreeR.le_of_lt (native_outlet_survival_interval n).1,(native_outlet_survival_interval n).2⟩)
    hz hv native_scaled_emission_limit hd

#print axioms native_scaled_emission_limit
#print axioms native_scaled_moment_limit
#print axioms limitMoment_spec
#print axioms outletComparisonValue
#print axioms scaled_moment_limit
end CNNA.PaperFNativeSampling
