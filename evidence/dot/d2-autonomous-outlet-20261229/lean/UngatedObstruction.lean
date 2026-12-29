import PhysicalOutletLatch

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.UngatedObstruction
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "G" => r173RotationUnit
local notation "P" => cl104Pow
local notation "R" => nativeOutletSurvival
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

theorem homogeneous_survival_strict (b n : TreeN) :
    P (R b) (s n)<P (R b) n := by
  have hb := native_outlet_survival_interval b
  have h := TreeR.mul_lt_mul_of_pos_left (pow_pos hb.1 n) hb.2
  rw [mul_one,mul_comm] at h
  rw [cl104_pow_succ]
  exact h

theorem homogeneous_bank_norm (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : G u) (hv : G v) (n : TreeN) :
    D (CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (CNNA.SixArm.prepare p c v) n))=P (R b) n := by
  have h := congrArg CNNA.JointStep.State.x (CNNA.SixArm.read_path p c b u hu (CNNA.SixArm.prepare p c v) n)
  change CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (CNNA.SixArm.prepare p c v) n)=
    (CNNA.JointStep.run b u (CNNA.SixArm.read p c (CNNA.SixArm.prepare p c v)) n).x at h
  rw [CNNA.SixArm.read_prepare] at h
  rw [h,CNNA.SixArmDecision.quiet_power b u hu v n,show D v=𝟙 from hv,mul_one]

theorem ungated_no_finite_stop (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : G u) (hv : G v) (n : TreeN) :
    CNNA.SixArm.path p c b u (CNNA.SixArm.prepare p c v) (s n) ≠
      CNNA.SixArm.path p c b u (CNNA.SixArm.prepare p c v) n := by
  intro h
  have he := congrArg (fun x => D (CNNA.SixArm.bank p c x)) h
  rw [homogeneous_bank_norm p c b u v hu hv,homogeneous_bank_norm p c b u v hu hv] at he
  exact TreeR.not_lt_of_le (by rw [he]; exact TreeR.le_refl _) (homogeneous_survival_strict b n)

end CNNA.UngatedObstruction
