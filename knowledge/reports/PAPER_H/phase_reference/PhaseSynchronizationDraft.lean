import Rootless_Global.G637HaarRotationCoordinates

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RelativePhase

local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "N" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne

def relate (a b : C) := M (I a) b

theorem conj_mul (a b : C) : I (M a b) = M (I a) (I b) := by
    apply Prod.ext
    · change a.1*b.1 + -(a.2*b.2) = a.1*b.1 + -((-a.2)*(-b.2))
      rw [neg_mul,mul_neg,neg_neg]
    · change -(a.2*b.1+a.1*b.2) = (-a.2)*b.1+a.1*(-b.2)
      rw [neg_mul,mul_neg,neg_add]

theorem conj_square (a : C) : I (I a) = a := by
    exact Prod.ext rfl (neg_neg _)

theorem conj_norm (a : C) : N (I a) = N a := by
    change a.1*a.1+(-a.2)*(-a.2)=a.1*a.1+a.2*a.2
    rw [neg_mul,mul_neg,neg_neg]

theorem corr_norm (a b : C) : N (relate a b) = N a*N b := by
    rw [relate,r173Rotation_norm_mul,conj_norm]

theorem mul_conj (a : C) : M a (I a) = (N a,𝟘) := by
    apply Prod.ext
    · change a.1*a.1 + -(a.2*(-a.2)) = a.1*a.1+a.2*a.2
      rw [mul_neg,neg_neg]
    · change a.2*a.1+a.1*(-a.2)=𝟘
      rw [mul_neg,mul_comm a.2 a.1,add_neg_cancel]

theorem scalar (a : TreeR QStar) (b : C) :
    M (a,𝟘) b = (a*b.1,a*b.2) := by
    apply Prod.ext
    · change a*b.1+ -(𝟘*b.2)=a*b.1
      rw [zero_mul,neg_zero,add_zero]
    · change 𝟘*b.1+a*b.2=a*b.2
      rw [zero_mul,zero_add]

theorem recover (a b : C) : M a (relate a b) = (N a*b.1,N a*b.2) := by
    rw [relate,← r173Rotation_mul_assoc,mul_conj,scalar]

theorem cancel_nonzero (a b c : C) (h : N a ≠ 𝟘)
    (he : M a b = M a c) : b = c := by
    have hh := congrArg (fun z => M (I a) z) he
    rw [← r173Rotation_mul_assoc,← r173Rotation_mul_assoc,
        r173Rotation_mul_comm (I a) a,mul_conj,scalar,scalar] at hh
    exact Prod.ext
      (TreeR.mul_left_cancel_of_ne h (congrArg Prod.fst hh))
      (TreeR.mul_left_cancel_of_ne h (congrArg Prod.snd hh))

theorem rotate (q r a b : C) :
    relate (M q a) (M r b) = M (relate q r) (relate a b) := by
    unfold relate
    rw [conj_mul,r173Rotation_mul_assoc,r173Rotation_mul_comm (I a) (M r b),
        r173Rotation_mul_assoc r b (I a),r173Rotation_mul_comm b (I a),
        ← r173Rotation_mul_assoc]

theorem common (q a b : C) (hq : r173RotationUnit q) :
    relate (M q a) (M q b) = relate a b := by
    rw [rotate,relate,r173Rotation_mul_comm (I q) q,
        r173Rotation_mul_inv q hq,r173Rotation_mul_comm U,r173Rotation_mul_one]

theorem locked (q r a b : C) (hq : r173RotationUnit q)
    (hn : N (relate a b) ≠ 𝟘) :
    relate (M q a) (M r b) = relate a b ↔ q = r := by
    constructor
    · intro he
      rw [rotate, r173Rotation_mul_comm (relate q r)] at he
      have hh := cancel_nonzero (relate a b) (relate q r) U hn
        (he.trans (r173Rotation_mul_one (relate a b)).symm)
      have hk := congrArg (M q) hh
      rw [relate,← r173Rotation_mul_assoc,r173Rotation_mul_inv q hq,
        r173Rotation_mul_comm U,r173Rotation_mul_one,r173Rotation_mul_one] at hk
      exact hk.symm
    · intro he
      rw [← he]
      exact common q a b hq

theorem zero_ref (b : C) : relate (𝟘,𝟘) b = (𝟘,𝟘) := by
    unfold relate r173RotationInv r173RotationMul
    simp only [neg_zero,zero_mul,zero_add]

theorem nonzero_read (a b : C) (h : N (relate a b) ≠ 𝟘) :
    N a ≠ 𝟘 ∧ N b ≠ 𝟘 := by
    constructor
    · intro he
      apply h
      rw [corr_norm,he,zero_mul]
    · intro he
      apply h
      rw [corr_norm,he,mul_zero]

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p

def read (J : H → H) (e x : H) : C := (B e x,B (J e) x)

def between (J : H → H) (e f x : H) : C :=
    relate (read p J e x) (read p J f x)

theorem read_sync (J T : H → H) (e f x : H) (q r : C)
    (hq : r173RotationUnit q)
    (ha : read p J e (T x) = M q (read p J e x))
    (hb : read p J f (T x) = M r (read p J f x))
    (hn : N (between p J e f x) ≠ 𝟘) :
    between p J e f (T x) = between p J e f x ↔ q=r := by
    unfold between at hn ⊢
    rw [ha,hb]
    exact locked q r _ _ hq hn

end LocalStar.Rootless.RelativePhase
