import OmegaConsequences

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep
namespace CNNA.MirrorOverlap
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "R" => nativeOutletSurvival

def mirror (z w : C) := M (I w) z

theorem conj_mul (u v : C) : M (I u) (I v) = I (M u v) := by
    unfold r173RotationMul r173RotationInv
    simp only [neg_mul,mul_neg,neg_neg,neg_add]

theorem conj_power (u : C) (k : TreeN) : r240Powers (I u) k = I (r240Powers u k) := by
    induction k with
    | nil =>
        change U = I U
        unfold r173RotationOne r173RotationInv
        rw [neg_zero]
    | cons d k ih =>
        cases d
        change M (I u) (r240Powers (I u) k) = I (M u (r240Powers u k))
        rw [ih,conj_mul]

theorem conj_scale (a : F) (z : C) :
        M (creal a) (I z) = I (M (creal a) z) := by
    have hh : I (creal a) = creal a := by
        unfold r173RotationInv creal
        rw [neg_zero]
    rw [← conj_mul,hh]

theorem mirror_turn (u : C) (k : TreeN) : outletPhase U (I u) k = I (outletPhase U u k) := by
    unfold outletPhase
    rw [r173Rotation_mul_comm U,r173Rotation_mul_one,r173Rotation_mul_comm U,r173Rotation_mul_one,
        conj_power]

theorem paired (t : F) (u : C) (k : TreeN) :
        mirror (M (creal t) (outletPhase U u k)) (M (creal t) (outletPhase U (I u) k)) =
        M (creal (t*t)) (csq (outletPhase U u k)) := by
    have hi (z : C) : I (I z) = z := by
        unfold r173RotationInv
        dsimp only
        rw [neg_neg]
    rw [mirror,mirror_turn,conj_scale,hi,c106_mul_four,← creal_mul]
    rfl

def tapeOverlap (b : TreeN) (u : C) (n : TreeN) : C :=
    csum (omegaChildPrefix n) (fun k =>
        mirror (pulse b u (prepare U) k) (pulse b (I u) (prepare U) k))

def activeOverlap (b : TreeN) (u : C) (n : TreeN) : C :=
    mirror (run b u (prepare U) n).x (run b (I u) (prepare U) n).x

def overlap (b : TreeN) (u : C) (n : TreeN) : C :=
    cadd (tapeOverlap b u n) (activeOverlap b u n)

theorem tape_exact (b : TreeN) (u : C) (n : TreeN) :
        tapeOverlap b u n = outletFiniteMoment (R b) u n := by
    have hh := outlet_phase_moment (R b) U u n
    have hU : csq U = U := r173Rotation_mul_one U
    rw [hU,r173Rotation_mul_comm U,r173Rotation_mul_one] at hh
    rw [← hh]
    apply csum_congr
    intro k
    rw [emission b u _ (quiet_prepare U),emission b (I u) _ (quiet_prepare U)]
    change mirror (M (creal _) (outletPhase U u k)) (M (creal _) (outletPhase U (I u) k)) = _
    rw [paired,pulse_scale]

theorem active_exact (b : TreeN) (u : C) (n : TreeN) :
        activeOverlap b u n = M (creal (cl104Pow (R b) n)) (csq (outletPhase U u n)) := by
    have hp : cl104Pow (R b) n = cl104Pow (cl104A b) n*cl104Pow (cl104A b) n := by
        induction n with
        | nil => exact (mul_one (𝟙 : F)).symm
        | cons d k ih =>
            cases d
            change cl104Pow (R b) (s k) = cl104Pow (cl104A b) (s k)*cl104Pow (cl104A b) (s k)
            rw [cl104_pow_succ,cl104_pow_succ,ih,mul_mul_mul_comm (cl104A b) (cl104Pow (cl104A b) k) (cl104A b)]
            rfl
    rw [activeOverlap,orbit b u _ (quiet_prepare U),orbit b (I u) _ (quiet_prepare U),hp]
    exact paired _ u n

theorem overlap_exact (b : TreeN) (u : C) (n : TreeN) :
        overlap b u n = cadd (outletFiniteMoment (R b) u n)
            (M (creal (cl104Pow (R b) n)) (csq (outletPhase U u n))) := by
    rw [overlap,tape_exact,active_exact]

theorem residual_norm (b : TreeN) (u : C) (hu : r173RotationUnit u) (n : TreeN) :
        D (activeOverlap b u n) = cl104Pow (R b) n*cl104Pow (R b) n := by
    have h := outlet_phase_unit U u r173Rotation_one_unit hu n
    have h₁ : D (csq (outletPhase U u n)) = 𝟙 := r173Rotation_mul_unit _ _ h h
    rw [active_exact,r173Rotation_norm_mul,h₁,mul_one]
    exact c106_scalar_norm _

def omegaOverlap (p : OmegaNode o) (c : SixArm.Site) (b : TreeN) (u : C) (n : TreeN) : C :=
    let v := fun z k => SixArm.read p c (SixArm.path p c b z (SixArm.prepare p c U) k)
    cadd (csum (omegaChildPrefix n) (fun k =>
        mirror ((v u (s k)).stored o) ((v (I u) (s k)).stored o)))
        (mirror (v u n).x (v (I u) n).x)

theorem omega_exact (p : OmegaNode o) (c : SixArm.Site) (b : TreeN) (u : C)
        (hu : r173RotationUnit u) (n : TreeN) : omegaOverlap p c b u n = overlap b u n := by
    unfold omegaOverlap
    simp only [SixArm.read_path p c b u hu,SixArm.read_path p c b (I u) (r173Rotation_inv_unit u hu),
        SixArm.read_prepare]
    rfl

end CNNA.MirrorOverlap
