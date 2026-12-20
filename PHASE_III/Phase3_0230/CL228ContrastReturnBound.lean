import Phase3_0230.CL228ContrastMemory
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.ContrastReturnBound

open ContrastMemory JoinedMean JoinedStar SharedTicks MeanResponse

local notation "o" => TreeN.zero
local notation "I" => Child (r248Arity o)
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => r86C_haarDist p
local notation "S" => r73HaarSqDist p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "M" => keep p i

def radius (x : H) : F := D x (M x)

theorem radius_square (x : H) : radius p i x * radius p i x = E (C p i x) := by
  unfold radius
  rw [r86C_haarDist_square]
  unfold r73HaarSqDist
  rw [← C_square]
  exact (erased_kernel p i (C p i x) (MC p i x)).right

theorem unit_radius : radius p i (probe p i) = 𝟙 := by
  have hc : C p i (probe p i) = G (y p i) := by
    have h := congrArg Prod.snd (split_probe p i)
    rw [blank] at h
    exact h
  have he := radius_square p i (probe p i)
  rw [hc,r87C_energy_neg,← omegaHaarCompletion_pair_self,y_unit] at he
  apply TreeR.le_antisymm
  · apply r67C_le_of_sq_le _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [he,one_mul]
    exact TreeR.le_refl _
  · have hn : (𝟘 : F) ≤ radius p i (probe p i) := r86C_haarDist_nonneg p _ _
    apply r67C_le_of_sq_le _ _ hn
    rw [he,one_mul]
    exact TreeR.le_refl _

theorem exact_read_bound {K : Type} (embed : H → K) (evolve : K → K)
    (observe : K → H) (dist : K → K → F) (lip : F)
    (hLip : ∀ a b, D (observe a) (observe b) ≤ lip * dist a b)
    (initial : ∀ x, observe (embed x) = x)
    (hmatch : ∀ x n, observe (run evolve (embed x) n) = run M x n)
    (x : H) (n : TreeN) :
    radius p i x ≤ lip * dist (embed x) (run evolve (embed x) (TreeN.succ n)) := by
  have h := hLip (embed x) (run evolve (embed x) (TreeN.succ n))
  rw [initial,hmatch,reduced_run] at h
  exact h

theorem noisy_read_bound {K : Type} (embed : H → K) (evolve : K → K)
    (observe : K → H) (dist : K → K → F) (lip err0 errN : F)
    (hLip : ∀ a b, D (observe a) (observe b) ≤ lip * dist a b)
    (x : H) (n : TreeN)
    (h0 : D x (observe (embed x)) ≤ err0)
    (hN : D (observe (run evolve (embed x) (TreeN.succ n))) (M x) ≤ errN) :
    radius p i x ≤ err0 + (lip * dist (embed x) (run evolve (embed x) (TreeN.succ n)) + errN) := by
  have h₁ := r87C_haarDist_triangle p x (observe (embed x)) (M x)
  have h₂ := r87C_haarDist_triangle p (observe (embed x))
    (observe (run evolve (embed x) (TreeN.succ n))) (M x)
  exact TreeR.le_trans h₁ (TreeR.add_le_add h0
    (TreeR.le_trans h₂ (TreeR.add_le_add (hLip _ _) hN)))

theorem second_read_error (x : H) :
    D (lift p i (lift p i (x,Z))).fst (M (M x)) = radius p i x := by
  rw [lift_square,stops]
  rfl

theorem exact_return_error {K : Type} (embed : H → K) (evolve : K → K)
    (observe : K → H) (x : H) (n : TreeN)
    (h0 : observe (embed x) = x)
    (hr : run evolve (embed x) (TreeN.succ n) = embed x) :
    D (observe (run evolve (embed x) (TreeN.succ n))) (run M x (TreeN.succ n)) =
      radius p i x := by
  rw [hr,h0,reduced_run]
  rfl

end LocalStar.Rootless.ContrastReturnBound
