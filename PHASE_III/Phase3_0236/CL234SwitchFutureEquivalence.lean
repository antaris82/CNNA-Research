import Phase3_0236.CL234Alternate

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SwitchFutureEquivalence
open StarCompression StarResonance Interleave JoinedMean SharedTicks JoinedStar

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => omegaHaarCompletion_difference p
local notation "Z" => omegaHaarCompletion_zero p
local notation "A" => W0 p
local notation "B" => W1 p i
local notation "M" => keep p i

def SameFuture (x y : H) : Prop :=
    ∀ w, M (Alternate.execute p i x w) = M (Alternate.execute p i y w)

theorem parent_twice (x : H) (h : M x = Z) (g : M (A x) = Z) :
    A (A x) = x := by
    have hh := Alternate.first_two p i x h g
    rw [DoubleDark.upper p i (A x) g hh,DoubleDark.upper p i x h g,first_square]

theorem child_twice (x : H) (h : M x = Z) (g : M (B x) = Z) :
    B (B x) = x := by
    have hh := Alternate.second_two p i x h g
    rw [DoubleDark.lower p i (B x) g hh,DoubleDark.lower p i x h g,second_square]

theorem future_iff (x y : H) : SameFuture p i x y ↔ Alternate.Dark p i (D x y) := by
    constructor
    · intro h
      have h0 := h []
      have hA := h [false]
      have hB := h [true]
      refine ⟨(Alternate.dark_iff p i _ _).mpr h0,?_,?_⟩
      · rw [Alternate.w_diff]
        exact (Alternate.dark_iff p i _ _).mpr hA
      · rw [Alternate.v_diff]
        exact (Alternate.dark_iff p i _ _).mpr hB
    · exact Alternate.future p i x y

theorem parent_child_iff (x y : H) :
    (M x = M y ∧ M (A x) = M (A y) ∧ M (B (A x)) = M (B (A y))) ↔
      SameFuture p i x y := by
    constructor
    · rintro ⟨h,g,j⟩
      apply (future_iff p i x y).mpr
      let d := D x y
      have h0 : M d = Z := (Alternate.dark_iff p i x y).mpr h
      have h1 : M (A d) = Z := by
        dsimp only [d]
        rw [Alternate.w_diff]
        exact (Alternate.dark_iff p i _ _).mpr g
      have h2 : M (B (A d)) = Z := by
        dsimp only [d]
        rw [Alternate.w_diff,Alternate.v_diff]
        exact (Alternate.dark_iff p i _ _).mpr j
      have hA : Alternate.Dark p i (A d) := ⟨h1,Alternate.first_two p i d h0 h1,h2⟩
      have hAA := Alternate.upper p i (A d) hA
      rw [parent_twice p i d h0 h1] at hAA
      exact hAA
    · intro h
      exact ⟨h [],h [false],h [true,false]⟩

theorem child_parent_iff (x y : H) :
    (M x = M y ∧ M (B x) = M (B y) ∧ M (A (B x)) = M (A (B y))) ↔
      SameFuture p i x y := by
    constructor
    · rintro ⟨h,g,j⟩
      apply (future_iff p i x y).mpr
      let d := D x y
      have h0 : M d = Z := (Alternate.dark_iff p i x y).mpr h
      have h1 : M (B d) = Z := by
        dsimp only [d]
        rw [Alternate.v_diff]
        exact (Alternate.dark_iff p i _ _).mpr g
      have h2 : M (A (B d)) = Z := by
        dsimp only [d]
        rw [Alternate.v_diff,Alternate.w_diff]
        exact (Alternate.dark_iff p i _ _).mpr j
      have hB : Alternate.Dark p i (B d) := ⟨h1,h2,Alternate.second_two p i d h0 h1⟩
      have hBB := Alternate.lower p i (B d) hB
      rw [child_twice p i d h0 h1] at hBB
      exact hBB
    · intro h
      exact ⟨h [],h [true],h [false,true]⟩

theorem orders_equivalent (x y : H) :
    (M x = M y ∧ M (A x) = M (A y) ∧ M (B (A x)) = M (B (A y))) ↔
      (M x = M y ∧ M (B x) = M (B y) ∧ M (A (B x)) = M (A (B y))) :=
    (parent_child_iff p i x y).trans (child_parent_iff p i x y).symm

end LocalStar.Rootless.SwitchFutureEquivalence
