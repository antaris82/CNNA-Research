import NativeThresholdObstructionDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex
open CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFSiblingPositive
open CNNA.PaperFOutletLimit CNNA.PaperFRotatingOutlet CNNA.PaperFCoupledRead
namespace CNNA.PaperFReturnBound

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "H" => c109Half
local notation "Z" => siblingPhase
local notation "R" => nativeOutletSurvival
local notation "N" => OmegaNode o
local notation "G" => cl104WitnessSite
local notation "K" => cl104WitnessChild
local notation "D" => ffRegionalSeparationSite

theorem pair_formula (x z : C) (hz : r173RotationUnit z) :
    responseWeight x + responseWeight (M x z) =
      𝟙 + z.1 * (M (csq x) z).2 := by
  let w := csq x
  have he : csq (M x z) = M (M w z) z :=
    (c106_mul_four x z x z).trans (r173Rotation_mul_assoc w z z).symm
  have hm : w.2 + (M (M w z) z).2 = z.1*(M w z).2 + z.1*(M w z).2 := by
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    conv => lhs; lhs; rw [← one_mul w.2,← hz]
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let d := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [w.1,w.2,z.1,z.2]) (show polyCheck
      ((c*c+d*d)*b + ((b*c+a*d)*c+(a*c+ -(b*d))*d))
      (c*(b*c+a*d)+c*(b*c+a*d)) = true from by decide +kernel)
  unfold responseWeight
  rw [he,← right_distrib,add_add_add_comm,hm,right_distrib,right_distrib,one_mul,
    c109_half_double,right_distrib,← left_distrib _ H H,c109_half_double,mul_one]

theorem pair_floor (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z) :
    (z.2*z.2)*H ≤ responseWeight x + responseWeight (M x z) := by
  let y := M (csq x) z
  have hy : y.1*y.1+y.2*y.2 = 𝟙 :=
    r173Rotation_mul_unit _ _ (r173Rotation_mul_unit _ _ hx hx) hz
  rw [pair_formula x z hz]
  change z.1*z.1+z.2*z.2 = 𝟙 at hz
  have he : z.2*z.2 + ((z.1+y.2)*(z.1+y.2)+y.1*y.1) =
      (𝟙+z.1*y.2) + (𝟙+z.1*y.2) := by
    conv => rhs; lhs; lhs; rw [← hz]
    conv => rhs; rhs; lhs; rw [← hy]
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let d := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [z.1,z.2,y.1,y.2]) (show polyCheck
      (b*b+((a+d)*(a+d)+c*c)) ((a*a+b*b+a*d)+(c*c+d*d+a*d)) = true from by decide +kernel)
  have hl := TreeR.add_le_add_left (z.2*z.2)
    (c109_add_nonneg (c109_mul_self_nonneg (z.1+y.2)) (c109_mul_self_nonneg y.1))
  rw [add_zero,he] at hl
  have hr := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hl
  rw [mul_comm H,mul_comm H, right_distrib,← left_distrib,c109_half_double,mul_one] at hr
  exact hr

theorem pair_floor_right (x z : C) (hx : r173RotationUnit x) (hz : r173RotationUnit z) :
    (z.2*z.2)*H ≤ complementaryWeight x + complementaryWeight (M x z) := by
  have h := pair_floor (M quadrature x) z (r173Rotation_mul_unit _ _ quadrature_unit hx) hz
  rw [r173Rotation_mul_assoc,(quadrature_weights _).1,(quadrature_weights _).1] at h
  exact h

theorem phase_next (x z : C) (n : TreeN) :
    outletPhase x z (s n) = M (outletPhase x z n) z := by
  unfold outletPhase
  rw [r240_power_succ,r173Rotation_mul_comm z,r173Rotation_mul_assoc]

theorem mass_step (b n : TreeN) :
    outletMass (R b) (s n) = R b * outletMass (R b) n := by
  unfold outletMass
  rw [cl104_pow_succ,← mul_assoc,mul_comm (𝟙 + -R b),mul_assoc]

def returnBound (b n : TreeN) : F :=
  outletMass (R b) (s n) * (((Z b).2*(Z b).2)*H)

theorem bound_positive (b n : TreeN) : 𝟘 < returnBound b n :=
  TreeR.mul_pos (native_outlet_emission_positive b _) (TreeR.mul_pos
    (TreeR.mul_pos (siblingPhase_positive b) (siblingPhase_positive b)) c109_half_pos)

theorem weighted_floor (b n : TreeN) (u v : F) (hu : 𝟘 ≤ u)
    (hl : ((Z b).2*(Z b).2)*H ≤ u+v) :
    returnBound b n ≤ outletMass (R b) n*u + outletMass (R b) (s n)*v := by
  have hp := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_emission_positive b (s n))) hl
  have hh := TreeR.mul_lt_mul_of_pos_left (native_outlet_emission_positive b n)
    (native_outlet_survival_interval b).2
  rw [mul_one,mul_comm,← mass_step] at hh
  have hk := TreeR.mul_le_mul_of_nonneg_left hu (TreeR.le_of_lt hh)
  rw [mul_comm u,mul_comm u] at hk
  rw [left_distrib] at hp
  exact TreeR.le_trans hp (TreeR.add_le_add_right _ hk)

def bin (p : N) (b : TreeN) (x : C) (j : Bool) (n : TreeN) : F :=
  recorded p G K D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out b x (Z b) j n

theorem two_bin_bound (p : N) (b : TreeN) (x : C) (hx : r173RotationUnit x)
    (j : Bool) (n : TreeN) :
    returnBound b n ≤ bin p b x j n + bin p b x j (s n) := by
  have hz := siblingPhase_unit b
  have h := recorded_energy p G K cl104_witness_separate.1 cl104_witness_separate.2
    D rfl o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out b x (Z b) hx hz
  have hu := outlet_phase_unit x _ hx hz n
  unfold bin
  cases j
  · rw [(h n).1,(h (s n)).1,phase_next]
    apply weighted_floor _ _ _ _ _ (pair_floor _ _ hu hz)
    rw [rotating_register_weight _ hu]
    exact c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)
  · rw [(h n).2,(h (s n)).2,phase_next]
    apply weighted_floor _ _ _ _ _ (pair_floor_right _ _ hu hz)
    rw [rotating_complementary_weight _ hu]
    exact c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)

theorem immediate_return (p : N) (b : TreeN) (x : C) (hx : r173RotationUnit x)
    (j : Bool) (n : TreeN) (hdark : bin p b x j n = 𝟘) :
    𝟘 < bin p b x j (s n) := by
  have h := two_bin_bound p b x hx j n
  rw [hdark,zero_add] at h
  exact TreeR.lt_of_lt_of_le (bound_positive _ _) h

theorem read_increment (p : N) (b : TreeN) (x : C) (j : Bool) (n : TreeN) :
    readout p b x j (s n) = bin p b x j n + readout p b x j n := by
  unfold readout
  rw [simultaneous_prefix p G K cl104_witness_separate.1,
    simultaneous_prefix p G K cl104_witness_separate.1]
  rfl

theorem persistent_growth (p : N) (b : TreeN) (x : C) (hx : r173RotationUnit x)
    (j : Bool) (n : TreeN) : readout p b x j n < readout p b x j (s (s n)) := by
  rw [read_increment,read_increment p b x j n,← add_assoc,add_comm (bin _ _ _ _ (s n))]
  have hh := TreeR.add_lt_add_right (readout p b x j n)
    (TreeR.lt_of_lt_of_le (bound_positive _ _) (two_bin_bound p b x hx j n))
  rw [zero_add] at hh
  exact hh

theorem diagonal_turn (z : C) (hz : r173RotationUnit z) :
    complementaryWeight (M diagonal z) = z.2*z.2 := by
  have he : csq diagonal = (𝟘,𝟙) := CNNA.PaperFPhaseComparison.diagonal_square
  unfold complementaryWeight
  rw [show csq (M diagonal z) = M (csq diagonal) (csq z) from c106_mul_four _ _ _ _,he,
    r179Complex_i_mul]
  change (𝟙 + -(z.1*z.1 + -(z.2*z.2)))*H = _
  change z.1*z.1+z.2*z.2 = 𝟙 at hz
  rw [← hz,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,right_distrib,
    ← left_distrib,c109_half_double,mul_one]

theorem exclusive_first_return (p : N) (b : TreeN) :
    𝟘 < bin p b diagonal false o ∧ bin p b diagonal true o = 𝟘 ∧
    𝟘 < bin p b diagonal true TreeN.one ∧
    bin p b diagonal true TreeN.one =
      ((𝟙 + -R b)*R b)*((Z b).2*(Z b).2) := by
  have h := recorded_energy p G K cl104_witness_separate.1 cl104_witness_separate.2
    D rfl o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out b diagonal (Z b)
    diagonal_unit (siblingPhase_unit b)
  have he : outletPhase diagonal (Z b) o = diagonal := r173Rotation_mul_one _
  have hn : bin p b diagonal true o = 𝟘 := by
    rw [bin,(h o).2,he,diagonal_weights.2.1,mul_zero]
  refine ⟨?_,hn,immediate_return p b diagonal diagonal_unit true o hn,?_⟩
  · rw [bin,(h o).1,he,diagonal_weights.1,mul_one]
    exact native_outlet_emission_positive b _
  · rw [bin,(h TreeN.one).2,outletPhase,r240_power_one,diagonal_turn _ (siblingPhase_unit b)]
    change ((𝟙 + -R b)*(R b*𝟙))*_ = _
    rw [mul_one]

theorem surviving_limit : ConvergesTo R 𝟙 := by
  have hh := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
    (TreeR.converges_neg (fixed_window_mass_limit TreeN.one))
  rw [neg_zero,add_zero] at hh
  have he : (fun b => 𝟙 + -sumRL (omegaChildPrefix TreeN.one) (outletMass (R b))) = R := by
    funext b
    change 𝟙 + -((𝟙 + -R b)*𝟙 + 𝟘) = _
    rw [add_zero,mul_one,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [← he]
  exact hh

theorem return_scale (p : N) :
    ConvergesTo (fun b => (scaleArity b*(scaleArity b*scaleArity b)) *
        bin p b diagonal true TreeN.one) (ofQ (sixteenQ*sixteenQ)) := by
  have hs : ConvergesTo (fun b => scaleArity b*(Z b).2) (ofQ fourQ) := by
    have hh := siblingPhase_scaled.2
    have he : (fun b => (M (creal (scaleArity b)) (csub (Z b) U)).2) =
        (fun b => scaleArity b*(Z b).2) := by
      funext b
      rw [creal_scale]
      change _*((Z b).2 + -(𝟘 : F)) = _
      rw [neg_zero,add_zero]
    rw [← he]
    exact hh
  have h := TreeR.converges_mul (TreeR.converges_mul native_scaled_emission_limit surviving_limit)
    (TreeR.converges_mul hs hs)
  rw [mul_one,← ofQ_mul] at h
  have he : (fun b => (scaleArity b*(scaleArity b*scaleArity b)) *
        bin p b diagonal true TreeN.one) =
      fun b => (scaleArity b*(𝟙 + -R b)*R b) * ((scaleArity b*(Z b).2)*(scaleArity b*(Z b).2)) := by
    funext b
    rw [(exclusive_first_return p b).2.2.2,mul_mul_mul_comm (scaleArity b) (_*_) (_*_),
      ← mul_assoc (scaleArity b) (𝟙 + -R b),mul_mul_mul_comm (scaleArity b) (scaleArity b)]
  rw [he,ofQ_mul]
  exact h

end CNNA.PaperFReturnBound
