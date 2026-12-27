import ActiveFork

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

def switching (w : List Bool) := w = [true,false] ∨ w = [true,false,false]

theorem valid_prefix (x : H) (v w : List Bool) (hw : valid p i x 𝟘 (v ++ w)) :
    valid p i x 𝟘 w := by
    induction v with
    | nil => exact hw
    | cons b v ih => exact ih (suffix p i x (v ++ w) b hw)

theorem read_prefix (x y : H) (v w : List Bool) (h : traceMatches p i x y (v ++ w)) :
    traceMatches p i x y w := by
    induction v with
    | nil => exact h
    | cons b v ih => exact ih h.1

theorem identifies (x y : H) (hx : observable p i x) (hy : observable p i y)
    (v w : List Bool) (hw : switching w) (h : traceMatches p i x y (v ++ w)) : x = y := by
    have e := read_prefix p i x y v w h
    have g : false ≠ true := by intro hf; cases hf
    cases hw with
    | inl t =>
        rw [t] at e
        exact window p i x y hx hy [] false true g e.1.1 e.1.2 e.2
    | inr t =>
        rw [t] at e
        exact window p i x y hx hy [false] false true g e.1.1.2 e.1.2 e.2

theorem long_switch (n : TreeN) :
    ∃ (x : H) (v w : List Bool), v.length = n.length ∧ switching w ∧ observable p i x ∧
        valid p i x 𝟘 (v ++ w) ∧
        (∀ y : H, observable p i y → traceMatches p i x y (v ++ w) → x = y) ∧
        ∃ (j : I) (a b : H), j ≠ i ∧ active p i a ∧ active p i b ∧ E a = E b ∧
          SwitchFutureEquivalence.SameFuture p i a b ∧
          valid p i a 𝟘 (v ++ w) ∧ valid p i b 𝟘 (v ++ w) ∧
          ∀ l, mass l = 𝟙 → sample p i i a l = 𝟙 ∧ sample p i j a l = 𝟘 ∧
            sample p i i b l = 𝟘 ∧ sample p i j b l = 𝟙 := by
    have h : ∃ (x : H) (w : List Bool), switching w ∧ observable p i x ∧ valid p i x 𝟘 w := by
        obtain ⟨x,hx,h⟩ := strict_switch p i
        cases h with
        | inl g => exact ⟨x,_,Or.inl rfl,hx,g⟩
        | inr g => exact ⟨x,_,Or.inr rfl,hx,g⟩
    obtain ⟨z,w,hs,hz,hg⟩ := h
    obtain ⟨x,v,hn,hx,hv⟩ := horizons p i z hz w hg n
    obtain ⟨j,a,b,hj,ha,hb,he,hf,ht,hu⟩ := twins p i x hx
    refine ⟨x,v,w,hn,hs,hx,hv,fun y hy => identifies p i x y hx hy v w hs,
        j,a,b,hj,ha,hb,he,hf,(ht 𝟘 _).1.mpr hv,(ht 𝟘 _).2.mpr hv,?_⟩
    intro l hl
    rw [frozen,frozen,frozen,frozen,hl,one_mul,one_mul,one_mul,one_mul]
    exact hu []

end CNNA.ActiveResponse
