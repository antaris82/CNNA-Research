import Rootless_Global.G549HaarCompletionEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletion_tailTight (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    OmegaRealTailTight (omegaHaarNamedEnergyCompletion_pinned p A).potential := by
  induction A using Quotient.ind with
  | _ X => exact omegaHaarNamedEnergyLimit_tailTight p X

theorem omegaHaarCompletion_exhaustion_converges (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p A).potential (omegaEdgeExhaustion n))
      (omegaHaarCompletion_energy p A) := by
  let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
  let E := omegaHaarCompletion_energy p A
  have ht : OmegaRealTailTight U := omegaHaarCompletion_tailTight p A
  have hE := omegaHaarCompletion_energy_exact p A
  intro k
  obtain ⟨N,hN⟩ := (omegaRealExhaustion_tail_iff U).mp ht k
  have hL : E ≤ omegaRealEnergyOn U (omegaEdgeExhaustion N) + TreeR.ofQ (eps k) := by
    apply hE.2
    intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    exact omegaRealEnergyOn_le_probe_add_exterior U (omegaEdgeExhaustion N) F (omegaEdgeExhaustion_nodup N) hF (eps k) hN
  refine ⟨N,fun n hn => ⟨?_,?_⟩⟩
  · have he : omegaRealEnergyOn U (omegaEdgeExhaustion n) ≤ E := hE.1 _ ⟨_,omegaEdgeExhaustion_nodup n,rfl⟩
    have hz : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) := by
      rw [← TreeR.ofQ_zero]
      exact TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    exact TreeR.le_trans he (by have h := TreeR.add_le_add_left E hz; rw [add_zero] at h; exact h)
  · exact TreeR.le_trans hL (TreeR.add_le_add_right _ (omegaRealExhaustion_energy_mono U N n hn))

def omegaHaarCompletion_pair (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  TreeR.ofQ omegaHalfQ * ((omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B) +
    -omegaHaarCompletion_energy p A) + -omegaHaarCompletion_energy p B)

theorem omegaHaarCompletion_pair_converges (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
      (omegaHaarNamedEnergyCompletion_pinned p A).potential (omegaHaarNamedEnergyCompletion_pinned p B).potential)
      (omegaHaarCompletion_pair p A B) := by
  have hs := omegaHaarCompletion_exhaustion_converges p (omegaHaarCompletion_add p A B)
  rw [omegaHaarCompletion_add_pinned] at hs
  have hx := omegaHaarCompletion_exhaustion_converges p A
  have hy := omegaHaarCompletion_exhaustion_converges p B
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (TreeR.converges_add (TreeR.converges_add hs (TreeR.converges_neg hx)) (TreeR.converges_neg hy))
  let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
  let V := (omegaHaarNamedEnergyCompletion_pinned p B).potential
  have he : (fun n => TreeR.ofQ omegaHalfQ * ((omegaRealEnergyOn (fun v => U v + V v) (omegaEdgeExhaustion n) +
      -omegaRealEnergyOn U (omegaEdgeExhaustion n)) + -omegaRealEnergyOn V (omegaEdgeExhaustion n))) =
      fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V :=
    funext (fun n => omegaRealPrimitiveCross_polarize (omegaEdgeExhaustion n) U V)
  change TreeR.ConvergesTo (fun n => TreeR.ofQ omegaHalfQ * ((omegaRealEnergyOn (fun v => U v + V v) (omegaEdgeExhaustion n) +
      -omegaRealEnergyOn U (omegaEdgeExhaustion n)) + -omegaRealEnergyOn V (omegaEdgeExhaustion n))) (omegaHaarCompletion_pair p A B) at h
  rw [he] at h
  exact h

theorem omegaHaarRealCross_comm (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → TreeR QStar) : omegaRealPrimitiveCross F U V = omegaRealPrimitiveCross F V U := by
  unfold omegaRealPrimitiveCross
  apply SComplex.sumRL_congr F
  intro e _
  exact mul_comm _ _

theorem omegaHaarCompletion_pair_comm (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A B = omegaHaarCompletion_pair p B A := by
  have h := omegaHaarCompletion_pair_converges p A B
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) (omegaHaarNamedEnergyCompletion_pinned p A).potential
      (omegaHaarNamedEnergyCompletion_pinned p B).potential) = fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
      (omegaHaarNamedEnergyCompletion_pinned p B).potential (omegaHaarNamedEnergyCompletion_pinned p A).potential :=
    funext (fun n => omegaHaarRealCross_comm (omegaEdgeExhaustion n) _ _)
  rw [he] at h
  exact TreeR.limit_unique h (omegaHaarCompletion_pair_converges p B A)

theorem omegaHaarCompletion_pair_self (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A A = omegaHaarCompletion_energy p A := by
  apply TreeR.limit_unique (omegaHaarCompletion_pair_converges p A A)
  exact omegaHaarCompletion_exhaustion_converges p A

theorem omegaHaarCompletion_pair_add_right (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_add p B C) =
      omegaHaarCompletion_pair p A B + omegaHaarCompletion_pair p A C := by
  have h := omegaHaarCompletion_pair_converges p A (omegaHaarCompletion_add p B C)
  rw [omegaHaarCompletion_add_pinned] at h
  let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
  let V := (omegaHaarNamedEnergyCompletion_pinned p B).potential
  let W := (omegaHaarNamedEnergyCompletion_pinned p C).potential
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (fun v => V v + W v)) =
      fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V + omegaRealPrimitiveCross (omegaEdgeExhaustion n) U W :=
    funext (fun n => omegaRealPrimitiveCross_add_right (omegaEdgeExhaustion n) U V W)
  change TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (fun v => V v + W v)) _ at h
  rw [he] at h
  exact TreeR.limit_unique h (TreeR.converges_add (omegaHaarCompletion_pair_converges p A B) (omegaHaarCompletion_pair_converges p A C))

theorem omegaHaarCompletion_pair_add_left (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_add p A B) C =
      omegaHaarCompletion_pair p A C + omegaHaarCompletion_pair p B C := by
  rw [omegaHaarCompletion_pair_comm p (omegaHaarCompletion_add p A B) C,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_comm p C A,omegaHaarCompletion_pair_comm p C B]

theorem omegaHaarCompletion_pair_nonneg (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_pair p A A := by
  rw [omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_energy_nonneg p A

theorem omegaHaarCompletion_pair_self_zero (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A A = 𝟘 ↔ omegaHaarNamedEnergyCompletion_pinned p A = omegaPinnedRealZero p := by
  rw [omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_energy_zero_iff p A

end Rootless
end LocalStar
