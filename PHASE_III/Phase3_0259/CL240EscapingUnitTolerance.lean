import Phase3_0259.CL240EscapingAgreement

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.EscapingUnitTolerance
open EscapingAgreement GlobalConflict

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "F" => TreeR QStar

variable (p : N)

theorem finite_passive_witness (roots : List N) :
    ∃ n, E p (states p n) = 𝟙 ∧
      (∀ v, InL v roots → Meets p (states p n) v) := by
  obtain ⟨k, hk⟩ := finite_tail p roots
  exact ⟨k, FiniteEscape.unit p k, hk k (TreeN.le_refl k)⟩

theorem unit_cost_gap (R : H p → F) (roots : List N)
    (hR : ∀ x, (∀ v, InL v roots → Meets p x v) → R x = 𝟘) :
    ∃ k, ∀ n, L k n → E p (states p n) = R (states p n) + 𝟙 := by
  obtain ⟨k, hk⟩ := finite_tail p roots
  refine ⟨k, fun n hn => ?_⟩
  rw [hR _ (hk n hn), zero_add]
  exact FiniteEscape.unit p n

theorem fails_every_subunit_error (R : H p → F) (roots : List N)
    (hR : ∀ x, (∀ v, InL v roots → Meets p x v) → R x = 𝟘)
    (t : F) (ht : t < 𝟙) :
    ∃ k, ∀ n, L k n → R (states p n) + t < E p (states p n) := by
  obtain ⟨k, hk⟩ := finite_tail p roots
  refine ⟨k, fun n hn => ?_⟩
  rw [hR _ (hk n hn), zero_add, show E p (states p n) = 𝟙 from FiniteEscape.unit p n]
  exact ht

theorem zero_infimum_not_attained (J : H p → F) (R : TreeN → H p → F)
    (hn : ∀ x, 𝟘 ≤ J x) (hu : LocalApproximants p J R)
    (detect : ∀ x, J x = 𝟘 → ∀ v, Meets p x v) :
    (∀ k, ∃ n, E p (states p n) = 𝟙 ∧ J (states p n) ≤ ofQ (eps (K := QStar) k)) ∧
    ¬ ∃ y, E p y = 𝟙 ∧ ∀ x, E p x = 𝟙 → J y ≤ J x := by
  refine ⟨fun k => ?_, no_minimum p J R hn hu detect⟩
  obtain ⟨j, hj⟩ := tend_zero p J R hn hu k
  have h := And.left (hj j (TreeN.le_refl j))
  rw [zero_add] at h
  exact ⟨j, FiniteEscape.unit p j, h⟩

end LocalStar.Rootless.EscapingUnitTolerance
