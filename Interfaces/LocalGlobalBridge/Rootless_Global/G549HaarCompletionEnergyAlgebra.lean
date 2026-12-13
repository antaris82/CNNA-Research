import Rootless_Global.G546HaarTrackedEnergyCompletion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarNamedSumCut (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) (n : TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  FTree.dedupL (appL (omegaHaarNamedEnergyLimit_cut p A (TreeN.succ (TreeN.succ n)))
    (omegaHaarNamedEnergyLimit_cut p B (TreeN.succ (TreeN.succ n))))

theorem omegaHaarNamedSumCut_tail (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) (n : TreeN) :
    OmegaRealPrimitiveExteriorBound (fun v => (omegaHaarNamedEnergyLimit p A).potential v +
      (omegaHaarNamedEnergyLimit p B).potential v) (omegaHaarNamedSumCut p A B n) (eps n) := by
  let j := TreeN.succ (TreeN.succ n)
  let U := (omegaHaarNamedEnergyLimit p A).potential
  let V := (omegaHaarNamedEnergyLimit p B).potential
  let F := omegaHaarNamedEnergyLimit_cut p A j
  let G := omegaHaarNamedEnergyLimit_cut p B j
  let C := omegaHaarNamedSumCut p A B n
  have hFC : ∀ e, InL e F → InL e C := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_left G he)
  have hGC : ∀ e, InL e G → InL e C := fun e he =>
    (FTree.mem_dedupL _ e).mpr (inL_appL_right F he)
  intro H hH
  have ha := omegaRealExteriorBound_cover U F C hFC (eps j) (omegaHaarNamedEnergyLimit_cut_tail p A j) H hH
  have hb := omegaRealExteriorBound_cover V G C hGC (eps j) (omegaHaarNamedEnergyLimit_cut_tail p B j) H hH
  have ht := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
  change _ ≤ omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ n))) +
    omegaRealTwo * TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ n))) at ht
  rw [omegaRealFourEps_shift n] at ht
  exact TreeR.le_trans (omegaRealExterior_sum_triangle U V C H) ht

def omegaHaarNamedSumData (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) :
    OmegaPrimitiveTruncationData p (omegaPinnedRealAdd (omegaHaarNamedEnergyLimit p A) (omegaHaarNamedEnergyLimit p B)).potential where
  cuts := fun n => omegaHaarNamedSumCut p A B (TreeN.succ (n+n))
  nodup := fun _ => FTree.nodup_dedupL _
  tail := fun n => omegaHaarNamedSumCut_tail p A B (TreeN.succ (n+n))
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(omegaPinnedRealAdd (omegaHaarNamedEnergyLimit p A) (omegaHaarNamedEnergyLimit p B)).gauge]
  edgeNames := fun _ e => addSeq (omegaHaarNamedEnergyLimit_edgeName p A e) (omegaHaarNamedEnergyLimit_edgeName p B e)
  edgeValues := by
    intro n e he
    rw [← TreeR.add_mk,omegaHaarNamedEnergyLimit_edgeName_rep,omegaHaarNamedEnergyLimit_edgeName_rep]
    change _ = omegaRealEdgeDrop (fun v => (omegaHaarNamedEnergyLimit p A).potential v + (omegaHaarNamedEnergyLimit p B).potential v) e
    rw [omegaRealEdgeDrop_add]

def omegaHaarNamedNegData (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPrimitiveTruncationData p (omegaPinnedRealNeg (omegaHaarNamedEnergyLimit p A)).potential where
  cuts := (omegaHaarNamedEnergyLimit_truncation p A).cuts
  nodup := (omegaHaarNamedEnergyLimit_truncation p A).nodup
  tail := fun n => omegaRealExteriorBound_neg _ _ _ ((omegaHaarNamedEnergyLimit_truncation p A).tail n)
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(omegaPinnedRealNeg (omegaHaarNamedEnergyLimit p A)).gauge]
  edgeNames := fun _ e => negSeq (omegaHaarNamedEnergyLimit_edgeName p A e)
  edgeValues := by
    intro n e he
    rw [← TreeR.neg_mk,omegaHaarNamedEnergyLimit_edgeName_rep]
    change _ = omegaRealEdgeDrop (fun v => -(omegaHaarNamedEnergyLimit p A).potential v) e
    rw [omegaRealEdgeDrop_neg]

def omegaHaarNamedSum (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy p :=
  omegaHaarTruncationNamedSequence p _ (omegaHaarNamedSumData p A B)

def omegaHaarNamedNeg (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy p :=
  omegaHaarTruncationNamedSequence p _ (omegaHaarNamedNegData p A)

theorem omegaHaarNamedSum_limit (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit p (omegaHaarNamedSum p A B) =
      omegaPinnedRealAdd (omegaHaarNamedEnergyLimit p A) (omegaHaarNamedEnergyLimit p B) :=
  omegaHaarTruncationNamedSequence_limit p _ (omegaHaarNamedSumData p A B)

theorem omegaHaarNamedNeg_limit (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit p (omegaHaarNamedNeg p A) = omegaPinnedRealNeg (omegaHaarNamedEnergyLimit p A) :=
  omegaHaarTruncationNamedSequence_limit p _ (omegaHaarNamedNegData p A)

def omegaHaarCompletion_addNamed (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun B => omegaHaarNamedEnergy_class p (omegaHaarNamedSum p A B)) (by
    intro B C h
    apply Quotient.sound
    apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).mpr
    rw [omegaHaarNamedSum_limit,omegaHaarNamedSum_limit,(omegaHaarNamedEnergyEquivalent_iff_limit p B C).mp h])

def omegaHaarCompletion_add (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p →
    OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (omegaHaarCompletion_addNamed p) (by
    intro A B h
    funext C
    induction C using Quotient.ind with
    | _ X =>
      apply Quotient.sound
      apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).mpr
      rw [omegaHaarNamedSum_limit,omegaHaarNamedSum_limit,(omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h])

def omegaHaarCompletion_neg (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun A => omegaHaarNamedEnergy_class p (omegaHaarNamedNeg p A)) (by
    intro A B h
    apply Quotient.sound
    apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).mpr
    rw [omegaHaarNamedNeg_limit,omegaHaarNamedNeg_limit,(omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h])

theorem omegaHaarCompletion_add_pinned (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_add p A B) =
      omegaPinnedRealAdd (omegaHaarNamedEnergyCompletion_pinned p A) (omegaHaarNamedEnergyCompletion_pinned p B) := by
  induction A using Quotient.ind with
  | _ X =>
    induction B using Quotient.ind with
    | _ Y => exact omegaHaarNamedSum_limit p X Y

theorem omegaHaarCompletion_neg_pinned (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_neg p A) =
      omegaPinnedRealNeg (omegaHaarNamedEnergyCompletion_pinned p A) := by
  induction A using Quotient.ind with
  | _ X => exact omegaHaarNamedNeg_limit p X

def omegaHaarCompletion_energy (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p → TreeR QStar :=
  Quotient.lift (fun A => (omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p A).potential
    (omegaHaarNamedEnergyLimit_truncation p A)).sup) (by
    intro A B h
    have hEq := (omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h
    apply TreeR.lub_unique
    · exact (omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p A).potential (omegaHaarNamedEnergyLimit_truncation p A)).isLUB
    · have hb := (omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p B).potential (omegaHaarNamedEnergyLimit_truncation p B)).isLUB
      rw [hEq]
      exact hb)

theorem omegaHaarCompletion_energy_exact (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarNamedEnergyCompletion_pinned p A).potential) (omegaHaarCompletion_energy p A) := by
  induction A using Quotient.ind with
  | _ X => exact (omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p X).potential (omegaHaarNamedEnergyLimit_truncation p X)).isLUB

theorem omegaHaarCompletion_energy_nonneg (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_energy p A :=
  (omegaHaarCompletion_energy_exact p A).1 _ ⟨[],trivial,rfl⟩

theorem omegaHaarCompletion_energy_zero_iff (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p A = 𝟘 ↔ omegaHaarNamedEnergyCompletion_pinned p A = omegaPinnedRealZero p := by
  constructor
  · intro h
    apply (omegaPinnedReal_zeroEnergy_iff_zero _).mp
    intro F hF
    rw [← h]
    exact (omegaHaarCompletion_energy_exact p A).1 _ ⟨F,hF,rfl⟩
  · intro h
    have hz := (omegaPinnedReal_zeroEnergy_iff_zero _).mpr h
    apply TreeR.le_antisymm _ (omegaHaarCompletion_energy_nonneg p A)
    apply (omegaHaarCompletion_energy_exact p A).2
    intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    exact hz F hF

theorem omegaHaarCompletion_energy_rebase (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy t (omegaHaarCompletion_rebase p t A) = omegaHaarCompletion_energy p A := by
  apply TreeR.lub_unique (omegaHaarCompletion_energy_exact t (omegaHaarCompletion_rebase p t A))
  rw [omegaHaarCompletion_rebase_pinned]
  constructor
  · intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [omegaPinnedRealRebase_energyOn]
    exact (omegaHaarCompletion_energy_exact p A).1 _ ⟨F,hF,rfl⟩
  · intro M hM
    apply (omegaHaarCompletion_energy_exact p A).2
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    rw [← omegaPinnedRealRebase_energyOn (omegaHaarNamedEnergyCompletion_pinned p A) t F]
    exact hM _ ⟨F,hF,rfl⟩

end Rootless
end LocalStar
