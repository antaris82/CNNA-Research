import Rootless_Global.G753RestrictedComparisonsAndEnergyModuli

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def r32DecidedCountableChoice : Prop :=
  ∀ P : TreeN → TreeN → Prop,
    (∀ k n, P k n ∨ ¬ P k n) →
    (∀ k, ∃ n, P k n) →
    ∃ f : TreeN → TreeN, ∀ k, P k (f k)

theorem r32DecidedChoice_of_uniqueBinary
    (hu : r29UniqueBinaryChoice) : r32DecidedCountableChoice :=
  fun P hd he => r31DecidedCountableChoice hu P hd he

theorem r32UniqueBinaryChoice_of_decidedChoice
    (hc : r32DecidedCountableChoice) : r29UniqueBinaryChoice := by
  intro P hd
  let R (k n : TreeN) : Prop := Scalar.isZeroB n = true ↔ P k
  have hRdec : ∀ k n, R k n ∨ ¬ R k n := by
    intro k n
    have hb : (Scalar.isZeroB n = true) ∨ ¬ (Scalar.isZeroB n = true) := by
      cases h : Scalar.isZeroB n with
      | true => exact Or.inl rfl
      | false => exact Or.inr (by intro hh; cases hh)
    cases hd k with
    | inl hp =>
      cases hb with
      | inl htrue => exact Or.inl ⟨fun _ => hp, fun _ => htrue⟩
      | inr hfalse => exact Or.inr (fun hiff => hfalse (hiff.mpr hp))
    | inr hn =>
      cases hb with
      | inl htrue => exact Or.inr (fun hiff => hn (hiff.mp htrue))
      | inr hfalse =>
        exact Or.inl ⟨fun ht => False.elim (hfalse ht),
          fun hp => False.elim (hn hp)⟩
  have hRexists : ∀ k, ∃ n, R k n := by
    intro k
    cases hd k with
    | inl hp =>
      refine ⟨TreeN.zero, ?_⟩
      exact ⟨fun _ => hp, fun _ => rfl⟩
    | inr hn =>
      refine ⟨TreeN.one, ?_⟩
      exact ⟨(by intro h; cases h), fun hp => False.elim (hn hp)⟩
  obtain ⟨f,hf⟩ := hc R hRdec hRexists
  exact ⟨fun k => Scalar.isZeroB (f k), hf⟩

theorem r32DecidedChoice_iff_uniqueBinary :
    r32DecidedCountableChoice ↔ r29UniqueBinaryChoice :=
  ⟨r32UniqueBinaryChoice_of_decidedChoice,
   r32DecidedChoice_of_uniqueBinary⟩

def r32Pi1CountableChoice : Prop :=
  ∀ P : TreeN → TreeN → TreeN → Prop,
    (∀ k n j, P k n j ∨ ¬ P k n j) →
    (∀ k, ∃ n, ∀ j, P k n j) →
    ∃ f : TreeN → TreeN, ∀ k j, P k (f k) j

theorem r32Pi1Choice_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) : r32Pi1CountableChoice :=
  fun P hd he => r31Pi1CountableChoice hl hu P hd he

theorem r32DecidedChoice_of_pi1Choice
    (hp : r32Pi1CountableChoice) : r32DecidedCountableChoice := by
  intro P hd he
  obtain ⟨f, hf⟩ := hp (fun k n _ => P k n)
    (fun k n _ => hd k n)
    (fun k => by
      obtain ⟨n,hn⟩ := he k
      exact ⟨n,fun _ => hn⟩)
  exact ⟨f,fun k => hf k TreeN.zero⟩

theorem r32Pi1Choice_iff_uniqueBinary_of_lpo (hl : TreeR.LPO) :
    r32Pi1CountableChoice ↔ r29UniqueBinaryChoice :=
  ⟨fun hp => r32UniqueBinaryChoice_of_decidedChoice
      (r32DecidedChoice_of_pi1Choice hp),
    fun hu => r32Pi1Choice_of_lpo_uniqueBinary hl hu⟩

end Rootless
end LocalStar
