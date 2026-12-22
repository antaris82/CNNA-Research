import ClockPacketWindow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.OmegaCellTreeN CNNA.PaperFNativeSampling
namespace CNNA.CarriedClockPair

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def pairTick (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ) (q r : C) (x : H p) : H p :=
    gate p c 𝟘 r k (gate p c 𝟘 q j x)

theorem tick_reads (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ) (h : j ≠ k)
        (q r : C) (hq : G q) (hr : G r) (x : H p) :
        cell p c (pairTick p c j k q r x) j = M q (cell p c x j) ∧
        cell p c (pairTick p c j k q r x) k = M r (cell p c x k) := by
    unfold cell pairTick
    constructor
    · rw [gate_off p c 𝟘 r hr h,gate_same]
    · rw [gate_same,gate_off p c 𝟘 q hq (Ne.symm h)]

theorem tick_energy (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ)
        (q r : C) (hq : G q) (hr : G r) (x y : H p) :
        omegaHaarCompletion_pair p (pairTick p c j k q r x) (pairTick p c j k q r y) =
        omegaHaarCompletion_pair p x y := by
    rw [pairTick,pairTick,gate_pair p c 𝟘 r hr,gate_pair p c 𝟘 q hq]

def turns (q : TreeN → C) : TreeN → C
    | [] => U
    | _::n => M (q n) (turns q n)

def carried (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ) (q r : TreeN → C)
        (x : H p) : TreeN → H p
    | [] => x
    | _::n => pairTick p c j k (q n) (r n) (carried p c j k q r x n)

theorem carried_reads (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ) (h : j ≠ k)
        (q r : TreeN → C) (hq : ∀ i, G (q i)) (hr : ∀ i, G (r i)) (x : H p) (n : TreeN) :
        cell p c (carried p c j k q r x n) j=M (turns q n) (cell p c x j) ∧
        cell p c (carried p c j k q r x n) k=M (turns r n) (cell p c x k) := by
    induction n with
    | nil =>
      change cell p c x j=M U (cell p c x j) ∧ cell p c x k=M U (cell p c x k)
      rw [r173Rotation_mul_comm U (cell p c x j),r173Rotation_mul_comm U (cell p c x k),
        r173Rotation_mul_one,r173Rotation_mul_one]
      exact ⟨rfl,rfl⟩
    | cons a n ih =>
      have ht := tick_reads p c j k h (q n) (r n) (hq n) (hr n) (carried p c j k q r x n)
      rw [ih.1,ih.2,← r173Rotation_mul_assoc,← r173Rotation_mul_assoc] at ht
      exact ht

theorem carried_energy (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ)
        (q r : TreeN → C) (hq : ∀ i, G (q i)) (hr : ∀ i, G (r i)) (x y : H p) (n : TreeN) :
        omegaHaarCompletion_pair p (carried p c j k q r x n) (carried p c j k q r y n) =
        omegaHaarCompletion_pair p x y := by
    induction n with
    | nil => rfl
    | cons a n ih =>
      rw [carried,carried,tick_energy _ _ _ _ _ _ (hq n) (hr n),ih]

theorem inverse_product (x y : C) : I (M x y) = M (I x) (I y) := by
    apply Prod.ext
    · change x.1*y.1+ -(x.2*y.2) = x.1*y.1+ -((-x.2)*(-y.2))
      rw [neg_mul,mul_neg,neg_neg]
    · change -(x.2*y.1+x.1*y.2) = (-x.2)*y.1+x.1*(-y.2)
      rw [neg_add,neg_mul,mul_neg]

theorem mul_four (a b c d : C) : M (M a b) (M c d) = M (M a c) (M b d) := by
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc,r173Rotation_mul_comm b (M c d),
      r173Rotation_mul_assoc c d b,r173Rotation_mul_comm d b]

theorem relative_turns (q r : TreeN → C) (n : TreeN) :
        M (I (turns q n)) (turns r n) = turns (fun i => M (I (q i)) (r i)) n := by
    induction n with
    | nil =>
      change M (I U) U=U
      rw [r173Rotation_mul_comm]
      exact r173Rotation_mul_inv U r173Rotation_one_unit
    | cons a n ih =>
      change M (I (M (q n) (turns q n))) (M (r n) (turns r n)) =
        M (M (I (q n)) (r n)) (turns (fun i => M (I (q i)) (r i)) n)
      rw [inverse_product,mul_four,ih]

theorem common_preparation (p : N) (c : CNNA.SixArm.Site) (j k : TreeZ) (h : j ≠ k)
        (q r : TreeN → C) (hq : ∀ i, G (q i)) (hr : ∀ i, G (r i)) (x : H p)
        (hx : cell p c x j=cell p c x k) (n : TreeN) :
        M (I (cell p c (carried p c j k q r x n) j)) (cell p c (carried p c j k q r x n) k) =
        M (turns (fun i => M (I (q i)) (r i)) n) (M (I (cell p c x j)) (cell p c x j)) := by
    obtain ⟨hj,hk⟩ := carried_reads p c j k h q r hq hr x n
    rw [hj,hk,← hx,inverse_product,mul_four,relative_turns]

theorem same_rate_distinct_phase (a b w v : F) (h : w+v=𝟙) :
        w*(a*a)+v*(b*b)+ -((w*a+v*b)*(w*a+v*b)) = w*v*((a+ -b)*(a+ -b)) := by
    have hh : (w+v)*(w*(a*a)+v*(b*b))+ -((w*a+v*b)*(w*a+v*b)) =
        w*v*((a+ -b)*(a+ -b)) := by
      let A := PE.var o
      let B := PE.var (s o)
      let W := PE.var (s (s o))
      let V := PE.var (s (s (s o)))
      exact polyCheck_sound (lookup [a,b,w,v]) (show polyCheck
        ((W+V)*(W*(A*A)+V*(B*B))+ -((W*A+V*B)*(W*A+V*B)))
        (W*V*((A+ -B)*(A+ -B))) = true from by decide +kernel)
    rwa [h,one_mul] at hh

theorem strict_variance_of_separated_rates (a b w v : F) (h : w+v=𝟙)
        (hw : 𝟘 < w) (hv : 𝟘 < v) (hs : 𝟘 < a+ -b) :
        𝟘 < w*(a*a)+v*(b*b)+ -((w*a+v*b)*(w*a+v*b)) := by
    rw [same_rate_distinct_phase _ _ _ _ h]
    exact TreeR.mul_pos (TreeR.mul_pos hw hv) (TreeR.mul_pos hs hs)

end CNNA.CarriedClockPair
