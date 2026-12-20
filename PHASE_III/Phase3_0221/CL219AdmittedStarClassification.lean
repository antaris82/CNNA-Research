import Phase3_0221.CL219StarSampling

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AdmittedStarClassification

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reminimize

def three : TreeN := s TreeN.two
def nine : TreeN := r248Arity StarSampling.seven

theorem arity_injective {k m : TreeN} (h : r248Arity k = r248Arity m) : k = m :=
  (List.cons.inj (List.cons.inj h).2).2

def admittedPairs (k m : TreeN) : Prop :=
  (r248Arity k = TreeN.two ∧ r248Arity m = three) ∨
    (r248Arity k = three ∧ r248Arity m = nine)

theorem resonant_iff_admitted (k m : TreeN) :
    StarSampling.four (StarCompression.gain k m) = 𝟙 ↔ admittedPairs k m := by
  rw [StarSampling.arity_iff]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨hk,hm⟩ | ⟨hk,hm⟩)
    · exact Or.inl ⟨arity_injective hk,arity_injective hm⟩
    · exact Or.inr ⟨arity_injective hk,arity_injective hm⟩

def factors (p : N) (k m n : TreeN) : Prop :=
  let P := R p (r249Base p k)
  ∃ L : H p → H p, ∀ x, P (StarStride.orbit p k m n x) = L (P x)

theorem positive_stride_classification (p : N) (k m : TreeN) (hk : TreeN.PathLT k m)
    (n : TreeN) :
    factors p k m (s n) ↔ admittedPairs k m ∧ ∃ j, s n = three*j := by
  have hc : factors p k m (s n) ↔
      StarSampling.four (StarCompression.gain k m) = 𝟙 ∧ ∃ j, s n = three*j :=
    StarSampling.classification p k m hk n
  rw [hc,resonant_iff_admitted]

theorem canonical_read_iff (p : N) (k m n : TreeN) :
    factors p k m n ↔
      ∀ x : H p, R p (r249Base p k) (StarStride.orbit p k m n x) =
        R p (r249Base p k) (StarStride.orbit p k m n (R p (r249Base p k) x)) := by
  unfold factors
  constructor
  · rintro ⟨L,hL⟩ x
    rw [hL x,hL (R p (r249Base p k) x),omegaHaarCompletion_reminimize_idem]
  · intro h
    exact ⟨fun z => R p (r249Base p k) (StarStride.orbit p k m n z),h⟩

theorem positive_canonical_read_iff (p : N) (k m : TreeN) (hk : TreeN.PathLT k m)
    (n : TreeN) :
    (∀ x : H p, R p (r249Base p k) (StarStride.orbit p k m (s n) x) =
      R p (r249Base p k) (StarStride.orbit p k m (s n) (R p (r249Base p k) x))) ↔
    admittedPairs k m ∧ ∃ j, s n = three*j :=
  (canonical_read_iff p k m (s n)).symm.trans (positive_stride_classification p k m hk n)

end LocalStar.Rootless.AdmittedStarClassification
