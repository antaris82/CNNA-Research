import Rootless_Global.G755FiniteArithHierarchy
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless
def r33Pi2CountableChoice : Prop :=
  ∀ P : TreeN → TreeN → TreeN → TreeN → Prop,
    (∀ k n j t, P k n j t ∨ ¬ P k n j t) →
    (∀ k, ∃ n, ∀ j, ∃ t, P k n j t) →
    ∃ f : TreeN → TreeN, ∀ k j, ∃ t, P k (f k) j t
def r33Sigma2CountableChoice : Prop :=
  ∀ P : TreeN → TreeN → TreeN → TreeN → Prop,
    (∀ k n j t, P k n j t ∨ ¬ P k n j t) →
    (∀ k, ∃ n, ∃ j, ∀ t, P k n j t) →
    ∃ f : TreeN → TreeN, ∀ k, ∃ j, ∀ t, P k (f k) j t
theorem r33Pi2Choice_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    r33Pi2CountableChoice :=
  fun P hd he => r33Pi2_choice hl hu P hd he
theorem r33Sigma2Choice_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    r33Sigma2CountableChoice :=
  fun P hd he => r33Sigma2_choice hl hu P hd he
theorem r33DecidedChoice_of_pi2Choice
    (hp : r33Pi2CountableChoice) : r32DecidedCountableChoice := by
  intro P hd he
  obtain ⟨f,hf⟩ := hp (fun k n _ _ => P k n)
    (fun k n _ _ => hd k n)
    (fun k => by
      obtain ⟨n,hn⟩ := he k
      exact ⟨n,fun _ => ⟨TreeN.zero,hn⟩⟩)
  refine ⟨f,fun k => ?_⟩
  obtain ⟨t,ht⟩ := hf k TreeN.zero
  exact ht
theorem r33DecidedChoice_of_sigma2Choice
    (hp : r33Sigma2CountableChoice) : r32DecidedCountableChoice := by
  intro P hd he
  obtain ⟨f,hf⟩ := hp (fun k n _ _ => P k n)
    (fun k n _ _ => hd k n)
    (fun k => by
      obtain ⟨n,hn⟩ := he k
      exact ⟨n,⟨TreeN.zero,fun _ => hn⟩⟩)
  refine ⟨f,fun k => ?_⟩
  obtain ⟨j,hj⟩ := hf k
  exact hj TreeN.zero
theorem r33Pi2Choice_iff_uniqueBinary_of_lpo (hl : TreeR.LPO) :
    r33Pi2CountableChoice ↔ r29UniqueBinaryChoice :=
  ⟨fun hp => r32UniqueBinaryChoice_of_decidedChoice
      (r33DecidedChoice_of_pi2Choice hp),
   fun hu => r33Pi2Choice_of_lpo_uniqueBinary hl hu⟩
theorem r33Sigma2Choice_iff_uniqueBinary_of_lpo (hl : TreeR.LPO) :
    r33Sigma2CountableChoice ↔ r29UniqueBinaryChoice :=
  ⟨fun hp => r32UniqueBinaryChoice_of_decidedChoice
      (r33DecidedChoice_of_sigma2Choice hp),
   fun hu => r33Sigma2Choice_of_lpo_uniqueBinary hl hu⟩
theorem r33Sigma2_characteristic (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t, P n j t ∨ ¬ P n j t) :
    ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (∃ j, ∀ t, P n j t) :=
  hu (fun n => ∃ j, ∀ t, P n j t)
    (r33Sigma2_decided hl hu P hd)
theorem r33Pi2_characteristic (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t, P n j t ∨ ¬ P n j t) :
    ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (∀ j, ∃ t, P n j t) :=
  hu (fun n => ∀ j, ∃ t, P n j t)
    (r33Pi2_decided hl hu P hd)
theorem r33Sigma3_characteristic (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t u, P n j t u ∨ ¬ P n j t u) :
    ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (∃ j, ∀ t, ∃ u, P n j t u) :=
  hu (fun n => ∃ j, ∀ t, ∃ u, P n j t u)
    (r33Sigma3_decided hl hu P hd)
theorem r33Pi3_characteristic (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → TreeN → TreeN → Prop)
    (hd : ∀ n j t u, P n j t u ∨ ¬ P n j t u) :
    ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (∀ j, ∃ t, ∀ u, P n j t u) :=
  hu (fun n => ∀ j, ∃ t, ∀ u, P n j t u)
    (r33Pi3_decided hl hu P hd)
end Rootless
end LocalStar
