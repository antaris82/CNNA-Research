import ActiveLaw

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

def mass : List (F × List Bool) → F
    | [] => 𝟘
    | s::t => s.1 + mass t

def sample (j : I) (x : H) : List (F × List Bool) → F
    | [] => 𝟘
    | s::t => s.1 * power p j (run x s.2) + sample j x t

theorem frozen (j : I) (x : H) (l : List (F × List Bool)) :
    sample p i j x l = mass l * power p j x := by
    induction l with
    | nil => rw [sample,mass,zero_mul]
    | cons s t ih => rw [sample,mass,conserved,ih,right_distrib]

theorem no_mixing :
    ∃ (j : I) (a b : H), j ≠ i ∧ active p i a ∧ active p i b ∧ E a = E b ∧
        SwitchFutureEquivalence.SameFuture p i a b ∧
        valid p i a 𝟘 [false] ∧ valid p i b 𝟘 [false] ∧
        ∀ l, mass l = 𝟙 → sample p i i a l = 𝟙 ∧ sample p i j a l = 𝟘 ∧
          sample p i i b l = 𝟘 ∧ sample p i j b l = 𝟙 := by
    obtain ⟨j,a,b,hj,ha,hb,he,hf,hu,hv,hw⟩ := strict_twins p i
    refine ⟨j,a,b,hj,ha,hb,he,hf,hu,hv,?_⟩
    intro l hl
    rw [frozen,frozen,frozen,frozen,hl,one_mul,one_mul,one_mul,one_mul]
    exact hw []

def near (x : H) (d : F) :=
    leftPower p i x ≤ rightPower p i x + d ∧ rightPower p i x ≤ leftPower p i x + d

theorem separated (x : H) (d : F) (w : List Bool) (b : Bool) (h : valid p i x d (b::w)) :
    ¬ near p i (run x w) d := by
    intro t
    let a := leftPower p i (run x w)
    let c := rightPower p i (run x w)
    have m : value p i (run x w) + c = a := by
        rw [direct,add_assoc,neg_add_cancel,add_zero]
    cases b
    · have e := TreeR.add_lt_add_right c h.2
      rw [m,add_comm d c] at e
      exact TreeR.not_lt_of_le t.1 e
    · have e := TreeR.add_lt_add_right c h.2
      rw [add_assoc,add_comm d c,← add_assoc,m,zero_add] at e
      exact TreeR.not_lt_of_le t.2 e

theorem loss_of_margin (x : H) (w : TreeN → List Bool) (b : TreeN → Bool)
    (approach : ∀ d : F, 𝟘 < d → ∃ n, near p i (run x (w n)) d) :
    ¬ ∃ d : F, 𝟘 < d ∧ ∀ n, valid p i x d (b n :: w n) := by
    rintro ⟨d,hd,hw⟩
    obtain ⟨n,hn⟩ := approach d hd
    exact separated p i x d (w n) (b n) (hw n) hn

end CNNA.ActiveResponse
