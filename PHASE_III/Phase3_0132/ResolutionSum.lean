import Phase3_0132.ResolutionStep
import Phase3_0007.ChainCoordinates
import Foundation.RealListSums

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o
local notation "D" => omegaHaarCompletion_difference o
local notation "E" => omegaHaarCompletion_energy o
local notation "C" => (fun n : TreeN => W (p3egHostInner n) (p3egHostOuter n))

def p3ejResolutionRing (x : H) (n : TreeN) : TreeR QStar :=
  E (D (C (TreeN.succ n) x) (C n x))

theorem p3ej_resolution_ring_nonneg (x : H) (n : TreeN) :
    𝟘 ≤ p3ejResolutionRing o x n :=
  omegaHaarCompletion_energy_nonneg o _

theorem p3ej_resolution_prefix (x : H) (n : TreeN) :
    E (C n x) = E (C TreeN.zero x) + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x) := by
  induction n with
  | nil =>
    change E (C TreeN.zero x) = E (C TreeN.zero x) + 𝟘
    exact (add_zero _).symm
  | cons u n ih =>
    cases u
    change E (C (TreeN.succ n) x) = E (C TreeN.zero x) +
      (p3ejResolutionRing o x n + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x))
    calc
      _ = E (C n x) + p3ejResolutionRing o x n :=
        p3ehHost_diagonal_energy_split o (TreeN.le_of_lt (TreeN.lt_succ_self n)) x
      _ = _ := by
        rw [ih, add_assoc, add_comm (SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x)) (p3ejResolutionRing o x n)]

theorem p3ej_resolution_prefix_rest (x : H) (n : TreeN) :
    E x = (E (C TreeN.zero x) + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x)) +
      E (D x (C n x)) := by
  calc
    _ = E (C n x) + E (D x (C n x)) :=
      p3ei_window_pythagoras o _ _ (p3egHost_diagonal_nested n) x
    _ = _ := congrArg (fun y : TreeR QStar => y + E (D x (C n x))) (p3ej_resolution_prefix o x n)

theorem p3ej_unit_prefix_rest (x : H) (n : TreeN) (hx : E x = 𝟙) :
    (E (C TreeN.zero x) + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x)) +
      E (D x (C n x)) = 𝟙 :=
  (p3ej_resolution_prefix_rest o x n).symm.trans hx

theorem p3ej_resolution_prefix_bound (x : H) (n : TreeN) :
    E (C TreeN.zero x) + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x) ≤ E x := by
  rw [← p3ej_resolution_prefix o x n]
  exact p3ei_window_energy_le o _ _ (p3egHost_diagonal_nested n) x

theorem p3ej_resolution_prefix_exhaustion (x : H) (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      E x ≤ (E (C TreeN.zero x) + SComplex.sumRL (p3gPrefix n) (p3ejResolutionRing o x)) +
        (TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k)) := by
  obtain ⟨N,hN⟩ := p3ei_diagonal_energy_exhaustion o x k
  refine ⟨N,fun n hn => ?_⟩
  rw [← p3ej_resolution_prefix o x n]
  exact (hN n hn).2

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ejResolutionRing
#print axioms LocalStar.Rootless.p3ej_resolution_ring_nonneg
#print axioms LocalStar.Rootless.p3ej_resolution_prefix
#print axioms LocalStar.Rootless.p3ej_resolution_prefix_rest
#print axioms LocalStar.Rootless.p3ej_unit_prefix_rest
#print axioms LocalStar.Rootless.p3ej_resolution_prefix_bound
#print axioms LocalStar.Rootless.p3ej_resolution_prefix_exhaustion
