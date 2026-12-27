import ActiveWeights

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open CNNA.PreferenceMargin

def binary : F := ofQ (CNNA.CriticalSplit.rho k)

theorem twice : binary + binary = 𝟙 := by
    have h := CNNA.CriticalSplit.critical k
    change ((𝟙 : QStar)+(𝟙+𝟘))*CNNA.CriticalSplit.rho k=𝟙 at h
    rw [add_zero,right_distrib,one_mul] at h
    rw [binary,← ofQ_add,h,ofQ_one]

theorem equal_half (a b : F) : a = binary * (a + b) ↔ a = b := by
    constructor
    · intro h
      have e : a + a = a + b := by
          calc
              a + a = binary*(a+b)+binary*(a+b) := congrArg (fun z : F => z+z) h
              _ = a+b := by rw [← right_distrib,twice,one_mul]
      exact CRing.add_left_cancel e
    · intro h
      rw [h,left_distrib,← right_distrib,twice,one_mul]

def critical (x : H) :=
    leftPower p i x = binary * (leftPower p i x + rightPower p i x)

theorem deadlock (x : H) :
    critical p i x ↔ ¬ valid p i x 𝟘 [false] ∧ ¬ valid p i x 𝟘 [true] := by
    rw [critical,equal_half,(winning p i x).1,(winning p i x).2]
    constructor
    · intro h
      rw [h]
      exact ⟨TreeR.lt_irrefl _,TreeR.lt_irrefl _⟩
    · intro h
      exact TreeR.le_antisymm (TreeR.le_of_not_lt h.1) (TreeR.le_of_not_lt h.2)

theorem strict_avoids (x : H) (w : List Bool) (b : Bool) (h : valid p i x 𝟘 (b::w)) :
    ¬ critical p i (run x w) := by
    intro e
    have g := (deadlock p i _).mp e
    cases b with
    | false => exact g.1 ⟨True.intro,h.2⟩
    | true => exact g.2 ⟨True.intro,h.2⟩

theorem stuck (x : H) (h : critical p i x) (w : List Bool) (hw : valid p i x 𝟘 w) :
    w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih =>
        have hv : valid p i x 𝟘 w := by cases b <;> exact hw.1
        have e := ih hv
        rw [e] at hw
        exact False.elim (strict_avoids p i x [] b hw h)

theorem control (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) :
    (critical p i (prepare p i a b) ↔ a = b) ∧
    (b < a → valid p i (prepare p i a b) 𝟘 [false]) ∧
    (a < b → valid p i (prepare p i a b) 𝟘 [true]) := by
    obtain ⟨hu,hv⟩ := distribution p i a b ha hb
    rw [critical,equal_half,(winning p i _).1,(winning p i _).2,hu,hv]
    have hn : gain p i ≠ 𝟘 := by
        intro e
        have h := gain_pos p i
        rw [e] at h
        exact TreeR.lt_irrefl _ h
    exact ⟨⟨TreeR.mul_left_cancel_of_ne hn,congrArg (fun t => gain p i * t)⟩,
        TreeR.mul_lt_mul_of_pos_left (gain_pos p i),TreeR.mul_lt_mul_of_pos_left (gain_pos p i)⟩

theorem positive_stall :
    ∃ x : H, observable p i x ∧ M x = Z ∧ 𝟘 < leftPower p i x ∧ critical p i x ∧
        ∀ w, valid p i x 𝟘 w → w = [] := by
    have h : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have e := (control p i 𝟙 𝟙 h h).1.mpr rfl
    obtain ⟨hx,hm⟩ := sector p i 𝟙 𝟙
    refine ⟨_,hx,hm,?_,e,stuck p i _ e⟩
    rw [(distribution p i 𝟙 𝟙 h h).1,mul_one]
    exact gain_pos p i

end CNNA.ActiveResponse
