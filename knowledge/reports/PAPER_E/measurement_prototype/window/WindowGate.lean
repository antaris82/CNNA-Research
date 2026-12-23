import Phase3_0185.GenesisDRPPhaseRelease
import Phase3_0261.CL288OmegaTerminalDecision

/-!
A control-dependent reflection on the existing Ω phase-release modes.
The coupling law and its gain are model inputs. No equality test on a real
or predicate for a click occurs in the definition. Pairing is conserved at
a fixed control, with no assertion for two different controls.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i4" => s (s (s (s o)))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "J" => c109Half
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Record" => ffDRPPhaseRecord
local notation "Root" => r84C_sqrtR

def response (z : F) : F := Scalar.clampR (TOField.zero_le_one (K := QStar)) z

theorem response_lo (z : F) : 𝟘 ≤ response z :=
  Scalar.ofQ_le_clampR TOField.zero_le_one z

theorem response_hi (z : F) : response z ≤ 𝟙 :=
  Scalar.clampR_le_ofQ TOField.zero_le_one z

theorem response_zero {z : F} (h : z ≤ 𝟘) : response z = 𝟘 :=
  TreeR.le_antisymm (Scalar.clampR_le_of TOField.zero_le_one (TOField.le_refl 𝟘) h)
    (response_lo z)

theorem response_one {z : F} (h : 𝟙 ≤ z) : response z = 𝟙 :=
  TreeR.le_antisymm (response_hi z)
    (Scalar.le_clampR_of TOField.zero_le_one (TOField.le_refl 𝟙) h)

private def i0 : Child (r248Arity i4) := ⟨o, by decide +kernel⟩
private def i1 : Child (r248Arity i4) := ⟨s o, by decide +kernel⟩
private def i2 : Child (r248Arity i4) := ⟨s (s o), by decide +kernel⟩
private def iF : Child (r248Arity i4) := ⟨i4, by decide +kernel⟩

private theorem cross (p : N) (g : FFLateralSite) (c d : Child (r248Arity i4))
    (h : c.idx ≠ d.idx) (j k : TreeN) :
    B p (ffDRPReleaseMode p g c j) (ffDRPReleaseMode p g d k) = 𝟘 := by
  have hf : omegaHaarCompletion_reminimize p (ffBufferRead g.node i4 c)
      (ffDRPReleaseMode p g c j) = ffDRPReleaseMode p g c j :=
    ff_buffer_read_same p g.node i4 c j
  have hz : omegaHaarCompletion_reminimize p (ffBufferRead g.node i4 c)
      (ffDRPReleaseMode p g d k) = omegaHaarCompletion_zero p :=
    ff_buffer_read_cross p g.node i4 c d h k
  rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]

theorem ready_norm (p : N) (g : FFLateralSite) :
    B p (Ready p g) (Ready p g) = 𝟙+𝟙 := by
  let h (c : Child (r248Arity i4)) :
      B p (ffDRPReleaseMode p g c o) (ffDRPReleaseMode p g c o) = 𝟙 :=
    (ff_buffer_arm_gram p g.node i4 c).1 o
  have e : Ready p g = A p (ffDRPReleaseMode p g i0 o) (ffDRPReleaseMode p g i1 o) := rfl
  simp only [e,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    h,cross p g i0 i1 (by decide +kernel),cross p g i1 i0 (by decide +kernel),zero_add,add_zero]

def normal (p : N) (g : FFLateralSite) (z : F) : H p :=
  D p (S p (Root (response z)) (Ready p g))
      (S p (Root ((𝟙+𝟙) + -response z)) (Armed p g))

/-- The gate uses the existing rank-one Ω reflection. For positive gain k,
    the dead region is x ≤ 0 and saturation begins when k*x ≥ 1. -/
def gate (p : N) (g : FFLateralSite) (k x : F) (v : H p) : H p :=
  ffOutletRankReflection p J (normal p g (k*x)) v

private theorem second_lo (z : F) : 𝟘 ≤ (𝟙+𝟙) + -response z := by
  have h := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))) (response_hi z)
  rw [zero_add] at h
  have t := TreeR.add_le_add_right (-response z) h
  rw [add_neg_cancel] at t
  exact t

theorem normal_norm (p : N) (g : FFLateralSite) (z : F) :
    J * B p (normal p g z) (normal p g z) = 𝟙+𝟙 := by
  obtain ⟨ha,_,_,har,_⟩ := ff_drp_phase_release_gram p g
  have hra := (omegaHaarCompletion_pair_comm p (Ready p g) (Armed p g)).trans har
  unfold normal
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    ready_norm,ha,har,hra,mul_zero,neg_zero,add_zero,zero_add,mul_neg,neg_neg]
  rw [← mul_assoc,← mul_assoc (Root ((𝟙+𝟙) + -response z)),
    r84C_sqrtR_square _ (response_lo z),r84C_sqrtR_square _ (second_lo z),
    ← right_distrib,add_comm (response z),add_assoc,neg_add_cancel,add_zero,
    ← mul_assoc,left_distrib J 𝟙 𝟙,mul_one,c109_half_double,one_mul]

theorem gate_pair (p : N) (g : FFLateralSite) (k x : F) (v w : H p) :
    B p (gate p g k x v) (gate p g k x w) = B p v w :=
  ff_outlet_rank_pair p J _ v w (normal_norm p g (k*x))

theorem gate_ready (p : N) (g : FFLateralSite) (k x : F) (h : k*x ≤ 𝟘) :
    gate p g k x (Ready p g) = Ready p g := by
  have rz : Root 𝟘 = 𝟘 := (r84C_sqrtR_unique 𝟘 𝟘
    (TreeR.le_refl _) (TreeR.le_refl _) (zero_mul 𝟘)).symm
  apply ff_outlet_rank_pass
  rw [normal,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,response_zero h,rz,zero_mul,
    (ff_drp_phase_release_gram p g).2.2.2.1,mul_zero,neg_zero,zero_add]

theorem gate_armed (p : N) (g : FFLateralSite) (k x : F) (h : 𝟙 ≤ k*x) :
    gate p g k x (Ready p g) = Armed p g := by
  have ro : Root 𝟙 = 𝟙 := (r84C_sqrtR_unique 𝟙 𝟙
    (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one) (one_mul 𝟙)).symm
  rw [gate,normal,response_one h,add_assoc,add_neg_cancel,add_zero,ro,
      omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one]
  obtain ⟨ha,_,_,har,_⟩ := ff_drp_phase_release_gram p g
  have t := ff_drp_delay_cell_action p (omegaHaarCompletion_zero p) (Ready p g) (Armed p g)
    𝟘 𝟙 𝟘 (ready_norm p g) ha har (omegaHaarCompletion_pair_zero_right p _)
    (omegaHaarCompletion_pair_zero_right p _)
  simp only [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero] at t
  exact t

theorem gate_old (p : N) (g : FFLateralSite) (k x : F) (n : TreeN) :
    gate p g k x (Record p g n) = Record p g n := by
  have er : Ready p g = A p (ffDRPReleaseMode p g i0 o) (ffDRPReleaseMode p g i1 o) := rfl
  have ea : Armed p g = D p (ffDRPReleaseMode p g i0 o) (ffDRPReleaseMode p g i1 o) := rfl
  have em : Record p g n = A p (ffDRPReleaseMode p g i2 n) (ffDRPReleaseMode p g iF n) := rfl
  apply ff_outlet_rank_pass
  simp only [normal,er,ea,em,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,cross p g i0 i2 (by decide +kernel),
    cross p g i1 i2 (by decide +kernel),cross p g i0 iF (by decide +kernel),
    cross p g i1 iF (by decide +kernel),neg_zero,add_zero,mul_zero]

end CNNA.PaperEWindow
