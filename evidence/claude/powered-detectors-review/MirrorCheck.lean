import Powered
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.MirrorCheck
open CNNA.Powered CNNA.Powered.Arm
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
variable (p : N)

/-- All coordinates that take part in the dynamics agree in the two detectors.
Nothing is assumed about the rest of Ω. -/
structure Same (x : H p) : Prop where
  light : ∀ n, val p (false,light) n x = val p (true,light) n x
  vac : ∀ n, val p (false,vac) n x = val p (true,vac) n x
  heat : ∀ n, val p (false,heat) n x = val p (true,heat) n x
  line : ∀ n, val p (false,line) n x = val p (true,line) n x
  atom : val p (false,atom) o x = val p (true,atom) o x
  cell : val p (false,cell) o x = val p (true,cell) o x

theorem sameStep (x : H p) (h : Same p x) : Same p (Powered.step p x) := by
  have i : (val p (false,Arm.heat) o (Powered.step p x),val p (false,Arm.atom) o (Powered.step p x)) =
      (val p (true,Arm.heat) o (Powered.step p x),val p (true,Arm.atom) o (Powered.step p x)) := by
    rw [inject,inject,h.atom,h.light]
  have j : (val p (false,Arm.cell) o (Powered.step p x),val p (false,Arm.line) o (Powered.step p x)) =
      (val p (true,Arm.cell) o (Powered.step p x),val p (true,Arm.line) o (Powered.step p x)) := by
    rw [supply,supply,h.atom,h.cell,h.vac]
  refine ⟨?_,?_,?_,?_,congrArg Prod.snd i,congrArg Prod.fst j⟩
  · intro n; rw [(incoming p false x n).1,(incoming p true x n).1,h.light]
  · intro n; rw [(incoming p false x n).2,(incoming p true x n).2,h.vac]
  · intro n
    cases n with
    | nil => exact congrArg Prod.fst i
    | cons a n => cases a; exact (outgoing p false x n).1.trans ((h.heat n).trans (outgoing p true x n).1.symm)
  · intro n
    cases n with
    | nil => exact congrArg Prod.snd j
    | cons a n => cases a; exact (outgoing p false x n).2.trans ((h.line n).trans (outgoing p true x n).2.symm)

/-- Equal detectors stay equal at every time, for any later light, any line input and any reserve. -/
theorem sameOrbit (x : H p) (h : Same p x) (n : TreeN) : Same p (orbit p x n) := by
  induction n with
  | nil => exact h
  | cons a n ih => cases a; exact sameStep p _ ih

/-- Hence no signal entry is ever present in one detector and absent in the other. -/
theorem noWinner (x : H p) (h : Same p x) (n k : TreeN) :
    val p (false,line) k (orbit p x n) = 𝟘 ↔ val p (true,line) k (orbit p x n) = 𝟘 := by
  rw [(sameOrbit p x h n).line]

/-! A competing exchange between the two material modes, chosen here as an example. -/
def excess (k a b : F) : F := k*((a*b)*(b*b + -(a*a)))
def rival (k : F) (x : H p) : H p :=
  spin p (false,atom) (true,atom) (excess k (val p (false,atom) o x) (val p (true,atom) o x)) x
theorem ends : (false,atom) ≠ (true,atom) := by intro e; cases e

theorem rivalEnergy (k : F) (x : H p) : B p (rival p k x) (rival p k x) = B p x x := by
  unfold rival spin
  rw [r174AmbientRotation_pair p _ _ _ _ (frame p ends) _ (turn_unit _)]

theorem rivalRead (k : F) (x : H p) :
    (val p (false,atom) o (rival p k x),val p (true,atom) o (rival p k x)) =
    M (turn (excess k (val p (false,atom) o x) (val p (true,atom) o x)))
      (val p (false,atom) o x,val p (true,atom) o x) := readSpin p ends _ x

/-- A single excitation is kept, and so is an exact tie. -/
theorem rivalFixed (k : F) (x : H p)
    (h : val p (false,atom) o x = 𝟘 ∨ val p (true,atom) o x = 𝟘 ∨
      val p (false,atom) o x = val p (true,atom) o x) :
    val p (false,atom) o (rival p k x) = val p (false,atom) o x ∧
    val p (true,atom) o (rival p k x) = val p (true,atom) o x := by
  have e : excess k (val p (false,atom) o x) (val p (true,atom) o x) = 𝟘 := by
    unfold excess
    rcases h with h | h | h
    · rw [h,zero_mul,zero_mul,mul_zero]
    · rw [h,mul_zero,zero_mul,mul_zero]
    · rw [h,add_neg_cancel,mul_zero,mul_zero]
  have r := rivalRead p k x
  rw [e,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at r
  exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
end CNNA.MirrorCheck
