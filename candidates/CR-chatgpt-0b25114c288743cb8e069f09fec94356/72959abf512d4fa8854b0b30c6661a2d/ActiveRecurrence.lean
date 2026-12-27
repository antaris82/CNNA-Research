import ActiveReach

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

def block (a : Bool) : List Bool := [a,a,a,a,a,a]

def laps (a : Bool) : TreeN → List Bool
    | [] => []
    | _::n => block a ++ laps a n

theorem return_six (x : H) (a : Bool) : run x (block a) = x := by
    cases a
    · exact first_square p x
    · exact second_square p i x

theorem concat (x : H) (v w : List Bool) : run x (v ++ w) = run (run x w) v := by
    induction v with
    | nil => rfl
    | cons b v ih =>
        cases b
        · exact congrArg U ih
        · exact congrArg V ih

theorem again (x : H) (v w : List Bool) (hw : valid p i x 𝟘 w)
    (he : run x w = x) (hv : valid p i x 𝟘 v) : valid p i x 𝟘 (v ++ w) := by
    induction v with
    | nil => exact hw
    | cons b v ih =>
        have t := ih (suffix p i x v b hv)
        have g : run x (v.append w) = run x v := (concat p i x v w).trans (congrArg (fun z => run z v) he)
        cases b
        · refine ⟨t,?_⟩
          rw [g]
          exact hv.2
        · refine ⟨t,?_⟩
          rw [g]
          exact hv.2

theorem recurrent (x : H) (a : Bool) (h : valid p i x 𝟘 (block a)) (n : TreeN) :
    valid p i x 𝟘 (laps a n) ∧ run x (laps a n) = x := by
    induction n with
    | nil => exact ⟨True.intro,rfl⟩
    | cons b n ih =>
        refine ⟨again p i x _ _ ih.1 ih.2 h,?_⟩
        rw [laps,concat,ih.2,return_six]

def traceMatches (x y : H) : List Bool → Prop
    | [] => M x = M y
    | b::w => traceMatches x y w ∧ M (run x (b::w)) = M (run y (b::w))

theorem endpoint (x y : H) (w : List Bool) (h : traceMatches p i x y w) :
    M (run x w) = M (run y w) := by
    cases w
    · exact h
    · exact h.2

def single (a : Bool) : List Bool → Prop
    | [] => True
    | b::w => b = a ∧ single a w

theorem rigidity (x y : H) (hx : observable p i x) (hy : observable p i y)
    (w : List Bool) (b : Bool) (h : traceMatches p i x y (b::w)) :
    single b w ∨ x = y := by
    induction w generalizing b with
    | nil => exact Or.inl True.intro
    | cons c w ih =>
        by_cases e : c = b
        · rw [← e] at h
          rw [← e]
          cases ih c h.1 with
          | inl t => exact Or.inl ⟨rfl,t⟩
          | inr t => exact Or.inr t
        · exact Or.inr (window p i x y hx hy w c b e (endpoint p i x y w h.1.1) h.1.2 h.2)

theorem dichotomy (x y : H) (hx : observable p i x) (hy : observable p i y)
    (a b c d e f : Bool) (h : valid p i x 𝟘 [f,e,d,c,b,a])
    (ht : traceMatches p i x y [f,e,d,c,b,a]) :
    x = y ∨ ([f,e,d,c,b,a] = block f ∧
        ∀ n : TreeN, valid p i x 𝟘 (laps f n) ∧ run x (laps f n) = x) := by
    cases rigidity p i x y hx hy [e,d,c,b,a] f ht with
    | inr g => exact Or.inl g
    | inl g =>
        have h₀ : [f,e,d,c,b,a] = block f := by
            rw [g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1]
            rfl
        rw [h₀] at h
        exact Or.inr ⟨h₀,recurrent p i x f h⟩

end CNNA.ActiveResponse
