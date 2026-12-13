import Rootless_Global.G545HaarNamedLimitTruncation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarNamedEnergyEquivalent (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ n, TreeN.PathLE N n → ∀ F, NodupL F →
    omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyStages p A n).potential v +
      -(omegaHaarNamedEnergyStages p B n).potential v) F ≤ TreeR.ofQ (eps k)

theorem omegaHaarNamedEnergyEquivalent_iff_limit (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) :
    OmegaHaarNamedEnergyEquivalent p A B ↔ omegaHaarNamedEnergyLimit p A = omegaHaarNamedEnergyLimit p B := by
  constructor
  · intro h
    have hs : OmegaPinnedRealStrongConverges (omegaHaarNamedEnergyStages p B) (omegaHaarNamedEnergyLimit p A) := by
      intro k
      let j := TreeN.succ (TreeN.succ k)
      obtain ⟨N,hN⟩ := h j
      refine ⟨TreeN.maxN N (A.modulus j),?_⟩
      intro n hn F hF
      let L := (omegaHaarNamedEnergyLimit p A).potential
      let X := (omegaHaarNamedEnergyStages p A n).potential
      let Y := (omegaHaarNamedEnergyStages p B n).potential
      have ha := omegaHaarNamedEnergyLimit_error p A j n (TreeN.le_of_maxN_le_right hn) F hF
      have hb : omegaRealEnergyOn (fun v => Y v + -X v) F ≤ TreeR.ofQ (eps j) := by
        rw [omegaHaarEnergyDifference_symm Y X]
        exact hN n (TreeN.le_of_maxN_le_left hn) F hF
      have ht := omegaRealEnergyOn_difference_triangle L Y X F
      have hc := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
      change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
        omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hc
      rw [omegaRealFourEps_shift k] at hc
      exact TreeR.le_trans ht hc
    exact (omegaHaarNamedEnergyLimit_unique p B _ hs).symm
  · intro h k
    let j := TreeN.succ (TreeN.succ k)
    refine ⟨TreeN.maxN (A.modulus j) (B.modulus j),?_⟩
    intro n hn F hF
    let L := (omegaHaarNamedEnergyLimit p A).potential
    let X := (omegaHaarNamedEnergyStages p A n).potential
    let Y := (omegaHaarNamedEnergyStages p B n).potential
    have ha : omegaRealEnergyOn (fun v => X v + -L v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm X L]
      exact omegaHaarNamedEnergyLimit_error p A j n (TreeN.le_of_maxN_le_left hn) F hF
    have hb : omegaRealEnergyOn (fun v => Y v + -L v) F ≤ TreeR.ofQ (eps j) := by
      rw [omegaHaarEnergyDifference_symm Y L]
      dsimp only [L]
      rw [h]
      exact omegaHaarNamedEnergyLimit_error p B j n (TreeN.le_of_maxN_le_right hn) F hF
    have ht := omegaRealEnergyOn_difference_triangle X Y L F
    have hc := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
    change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) +
      omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k))) at hc
    rw [omegaRealFourEps_shift k] at hc
    exact TreeR.le_trans ht hc

def omegaHaarNamedEnergySetoid (p : OmegaNode TreeN.zero) : Setoid (OmegaHaarNamedEnergyCauchy p) where
  r := OmegaHaarNamedEnergyEquivalent p
  iseqv := ⟨fun a => (omegaHaarNamedEnergyEquivalent_iff_limit p a a).mpr rfl,
    fun {a b} h => (omegaHaarNamedEnergyEquivalent_iff_limit p b a).mpr ((omegaHaarNamedEnergyEquivalent_iff_limit p a b).mp h).symm,
    fun {a b c} h g => (omegaHaarNamedEnergyEquivalent_iff_limit p a c).mpr
      (((omegaHaarNamedEnergyEquivalent_iff_limit p a b).mp h).trans ((omegaHaarNamedEnergyEquivalent_iff_limit p b c).mp g))⟩

def OmegaHaarNamedEnergyCompletion (p : OmegaNode TreeN.zero) : Type := Quotient (omegaHaarNamedEnergySetoid p)

def omegaHaarNamedEnergy_class (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCompletion p :=
  Quotient.mk (omegaHaarNamedEnergySetoid p) A

def omegaHaarNamedEnergyCompletion_pinned (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p → OmegaPinnedRealEnergyCarrier p :=
  Quotient.lift (omegaHaarNamedEnergyLimit p) (fun a b h => (omegaHaarNamedEnergyEquivalent_iff_limit p a b).mp h)

theorem omegaHaarNamedEnergyCompletion_pinned_injective (p : OmegaNode TreeN.zero) : Function.Injective (omegaHaarNamedEnergyCompletion_pinned p) := by
  intro a b h
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B =>
      apply Quotient.sound
      exact (omegaHaarNamedEnergyEquivalent_iff_limit p A B).mpr h

theorem omegaHaarNamedEnergyCompletion_range (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    (∃ c : OmegaHaarNamedEnergyCompletion p, omegaHaarNamedEnergyCompletion_pinned p c = U) ↔
      Nonempty (OmegaPrimitiveTruncationData p U.potential) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := h
    induction c using Quotient.ind with
    | _ A =>
      change omegaHaarNamedEnergyLimit p A = U at hc
      rw [← hc]
      exact ⟨omegaHaarNamedEnergyLimit_truncation p A⟩
  · intro h
    obtain ⟨D⟩ := h
    exact ⟨omegaHaarNamedEnergy_class p (omegaHaarTruncationNamedSequence p U D),omegaHaarTruncationNamedSequence_limit p U D⟩

structure OmegaHaarTrackedPrimitiveEnergy (p : OmegaNode TreeN.zero) where
  potential : OmegaPinnedRealEnergyCarrier p
  data : OmegaPrimitiveTruncationData p potential.potential

def omegaHaarTrackedPrimitiveEnergySetoid (p : OmegaNode TreeN.zero) : Setoid (OmegaHaarTrackedPrimitiveEnergy p) where
  r a b := a.potential = b.potential
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

def OmegaHaarTrackedPrimitiveQuotient (p : OmegaNode TreeN.zero) : Type := Quotient (omegaHaarTrackedPrimitiveEnergySetoid p)

def omegaHaarCompletion_toPrimitive (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p → OmegaHaarTrackedPrimitiveQuotient p :=
  Quotient.lift (fun A => Quotient.mk (omegaHaarTrackedPrimitiveEnergySetoid p)
      ⟨omegaHaarNamedEnergyLimit p A,omegaHaarNamedEnergyLimit_truncation p A⟩)
    (fun A B h => Quotient.sound ((omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h))

def omegaHaarCompletion_fromPrimitive (p : OmegaNode TreeN.zero) : OmegaHaarTrackedPrimitiveQuotient p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun A => omegaHaarNamedEnergy_class p (omegaHaarTruncationNamedSequence p A.potential A.data))
    (by
      intro A B h
      apply Quotient.sound
      apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).mpr
      exact (omegaHaarTruncationNamedSequence_limit p A.potential A.data).trans
        (h.trans (omegaHaarTruncationNamedSequence_limit p B.potential B.data).symm))

theorem omegaHaarCompletion_primitive_inverse (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_fromPrimitive p (omegaHaarCompletion_toPrimitive p A) = A := by
  induction A using Quotient.ind with
  | _ B =>
    apply Quotient.sound
    apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ B).mpr
    exact omegaHaarTruncationNamedSequence_limit p (omegaHaarNamedEnergyLimit p B) (omegaHaarNamedEnergyLimit_truncation p B)

theorem omegaHaarCompletion_cauchy_inverse (p : OmegaNode TreeN.zero) (A : OmegaHaarTrackedPrimitiveQuotient p) :
    omegaHaarCompletion_toPrimitive p (omegaHaarCompletion_fromPrimitive p A) = A := by
  induction A using Quotient.ind with
  | _ B =>
    apply Quotient.sound
    exact omegaHaarTruncationNamedSequence_limit p B.potential B.data

def omegaHaarCompletion_rebase (p t : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion t :=
  Quotient.lift (fun A => omegaHaarNamedEnergy_class t (omegaHaarNamedEnergyRebase p t A)) (by
    intro A B h
    apply Quotient.sound
    apply (omegaHaarNamedEnergyEquivalent_iff_limit t _ _).mpr
    rw [omegaHaarNamedEnergyLimit_rebase,omegaHaarNamedEnergyLimit_rebase,(omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h])

theorem omegaHaarCompletion_rebase_pinned (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned t (omegaHaarCompletion_rebase p t A) =
      omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p A) t := by
  induction A using Quotient.ind with
  | _ B => exact omegaHaarNamedEnergyLimit_rebase p t B

theorem omegaHaarCompletion_rebase_comp (p t s : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase t s (omegaHaarCompletion_rebase p t A) = omegaHaarCompletion_rebase p s A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective s
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_comp]

theorem omegaHaarCompletion_rebase_id (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p p A = A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_id]

end Rootless
end LocalStar
