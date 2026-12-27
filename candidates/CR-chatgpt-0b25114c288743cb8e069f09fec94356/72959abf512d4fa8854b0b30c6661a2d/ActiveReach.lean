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

theorem suffix (x : H) (w : List Bool) (b : Bool) (h : valid p i x 𝟘 (b::w)) :
    valid p i x 𝟘 w := by
    cases b <;> exact h.1

theorem live (x : H) (w : List Bool) (b : Bool) (h : valid p i x 𝟘 (b::w)) :
    𝟘 < E (M (run x (b::w))) := by
    cases b
    · have he := (winning p i (run x w)).1.mp ⟨True.intro,h.2⟩
      exact TreeR.lt_of_le_of_lt (omegaHaarCompletion_energy_nonneg p _) he
    · have he := (winning p i (run x w)).2.mp ⟨True.intro,h.2⟩
      exact TreeR.lt_of_le_of_lt (omegaHaarCompletion_energy_nonneg p _) he

theorem live_read (x : H) (w : List Bool) (b : Bool) (h : valid p i x 𝟘 (b::w)) :
    M (run x (b::w)) ≠ Z := by
    intro e
    have g := live p i x w b h
    rw [e,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right] at g
    exact TreeR.lt_irrefl _ g

theorem forced_switch (x : H) (w : List Bool) (b : Bool) (hx : M (run x w) = Z) :
    ¬ valid p i x 𝟘 (b::b::b::w) := by
    intro h
    apply live_read p i x _ b h
    cases b
    · exact (RetainedClock.first_read p i (run x w)).trans hx
    · exact (RetainedClock.second_read p i (run x w)).trans hx

theorem window (x y : H) (hx : observable p i x) (hy : observable p i y)
    (w : List Bool) (b c : Bool) (h : b ≠ c)
    (h₀ : M (run x w) = M (run y w))
    (h₁ : M (run x (b::w)) = M (run y (b::w)))
    (h₂ : M (run x (c::b::w)) = M (run y (c::b::w))) : x = y := by
    apply (tomography p i x y hx hy w).mp
    cases b <;> cases c
    · exact False.elim (h rfl)
    · exact Or.inl ⟨h₀,h₁,h₂⟩
    · exact Or.inr ⟨h₀,h₁,h₂⟩
    · exact False.elim (h rfl)

theorem executed_tomography (x y : H) (hx : observable p i x) (hy : observable p i y)
    (a b c : Bool) (h : valid p i x 𝟘 [c,b,a]) (hz : M x = Z)
    (h₀ : M x = M y)
    (h₁ : M (run x [a]) = M (run y [a]))
    (h₂ : M (run x [b,a]) = M (run y [b,a]))
    (h₃ : M (run x [c,b,a]) = M (run y [c,b,a])) : x = y := by
    by_cases hab : a = b
    · have hbc : b ≠ c := by
          intro e
          rw [← e,← hab] at h
          exact forced_switch p i x [] a hz h
      exact window p i x y hx hy [a] b c hbc h₁ h₂ h₃
    · exact window p i x y hx hy [] a b hab h₀ h₁ h₂

end CNNA.ActiveResponse
