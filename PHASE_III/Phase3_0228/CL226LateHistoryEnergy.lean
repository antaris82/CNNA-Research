import Phase3_0228.CL226LateWords
import Phase3_0088.NamedGalerkinDensity

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.LateHistoryEnergy

open Energy Ground FTree LateWords

variable (p : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => r73HaarSqDist p
local notation "E" => omegaHaarCompletion_energy p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "A" => p3dotOut
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "t" => omegaRealTwo

def snapshot (hist : TreeN → H) (k : TreeN) : H :=
  P (A k) (hist (s k))

def debt (hist : TreeN → H) (k : TreeN) : TreeR QStar :=
  E (hist o) + -E (snapshot p hist k)

variable (hist : TreeN → OmegaHaarNamedEnergyCompletion p) (hX : History p hist)
include hist hX

theorem nested (k l : TreeN) (h : TreeN.PathLE k l) :
    P (A k) (snapshot p hist l) = snapshot p hist k := by
  unfold snapshot
  rw [omegaHaarCompletion_reminimize_nested_down p _ _ (p3dot_out_monotone k l h)]
  exact record p hist hX k (s l) (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le h))

theorem snapshot_gain (k l : TreeN) (h : TreeN.PathLE k l) :
    E (snapshot p hist l) = E (snapshot p hist k) + D (snapshot p hist l) (snapshot p hist k) := by
  have hp := omegaHaarCompletion_reminimize_pythagoras p (A k) (snapshot p hist l)
  change E (snapshot p hist l) = E (P (A k) (snapshot p hist l)) +
    D (snapshot p hist l) (P (A k) (snapshot p hist l)) at hp
  rwa [nested p hist hX k l h] at hp

theorem energy_monotone (k l : TreeN) (h : TreeN.PathLE k l) :
    E (snapshot p hist k) ≤ E (snapshot p hist l) := by
  rw [snapshot_gain p hist hX k l h]
  have h₀ := TreeR.add_le_add_left (E (snapshot p hist k))
    (r73_sqDist_nonneg p (snapshot p hist l) (snapshot p hist k))
  rwa [add_zero] at h₀

theorem later_debt (k n : TreeN) (hn : TreeN.PathLE (s k) n) :
    D (hist n) (snapshot p hist k) = debt p hist k := by
  have hp := omegaHaarCompletion_reminimize_pythagoras p (A k) (hist n)
  change E (hist n) = E (P (A k) (hist n)) + D (hist n) (P (A k) (hist n)) at hp
  rw [budget p hist hX n,record p hist hX k n hn] at hp
  change _ = E (snapshot p hist k) + D (hist n) (snapshot p hist k) at hp
  unfold debt
  rw [hp,add_comm (E (snapshot p hist k)),add_assoc,add_neg_cancel,add_zero]

theorem tail_diameter (k n m : TreeN) (hn : TreeN.PathLE (s k) n) (hm : TreeN.PathLE (s k) m) :
    D (hist n) (hist m) ≤ t * debt p hist k + t * debt p hist k := by
  have h := p3cl_sqDist_triangle p (hist n) (hist m) (snapshot p hist k)
  rwa [later_debt p hist hX k n hn,later_debt p hist hX k m hm] at h

theorem cauchy_from_budget (K : TreeN → TreeN)
    (hK : ∀ a, debt p hist (K a) ≤ ofQ (eps (K := QStar) (s (s a)))) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (hist n)) (fun a => s (K a)) := by
  apply (r73_haarCauchy_iff_sqDist p hist _).mpr
  intro a n m hn hm
  have h := tail_diameter p hist hX (K a) n m hn hm
  apply TreeR.le_trans h
  rw [← omegaRealFourEps_shift a]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hK a))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hK a))

theorem exists_limit (K : TreeN → TreeN)
    (hK : ∀ a, debt p hist (K a) ≤ ofQ (eps (K := QStar) (s (s a))))
    (rep : TreeN → OmegaHaarNamedEnergyCauchy p)
    (hrep : ∀ n, omegaHaarNamedEnergy_class p (rep n) = hist n) :
    ∃ L : H, OmegaHaarCompletionConverges p hist L :=
  omegaHaarCompletion_complete_of_named p hist (fun a => s (K a))
    (cauchy_from_budget p hist hX K hK) rep hrep

theorem budget_necessary (y : H) (hy : OmegaHaarCompletionConverges p hist y) (a : TreeN) :
    ∃ k, ∀ n, TreeN.PathLE k n → debt p hist n ≤ ofQ (eps (K := QStar) a) := by
  obtain ⟨he,hp⟩ := necessary p hist hX y hy
  obtain ⟨k,hk⟩ := p3dot_out_energy_modulus p y a
  refine ⟨k,fun n hn => ?_⟩
  have h := omegaHaarCompletion_reminimize_pythagoras p (A n) y
  change E y = E (P (A n) y) + D y (P (A n) y) at h
  unfold debt snapshot
  rw [← he,← hp n,h,add_comm (E (P (A n) y)),add_assoc,add_neg_cancel,add_zero]
  exact hk n hn

end LocalStar.Rootless.LateHistoryEnergy
