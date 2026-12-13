import Phase3_0030.ParallelPath
import Rootless_Global.G749PinnedGradientGaugeEquivalence

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "E" => p3hPairE o b x ρ
local notation "T" => p3adOrientationPath o b x ρ

def p3adPairPinned (A : V) : OmegaPinnedRealEnergyCarrier o := omegaHaarNamedEnergyCompletion_pinned o (R A)

def p3adPairGradient (A : V) : r29SquareGradient := r29GradientOf o (p3adPairPinned o b x ρ A)

local notation "U" => p3adPairPinned o b x ρ
local notation "grad" => p3adPairGradient o b x ρ

theorem p3ad_gradient_integral (A : V) : r29IntegralOf o (grad A) = U A :=
  r29IntegralOf_gradient o (U A)

theorem p3ad_gradient_injective : Function.Injective grad := by
  intro A B h
  apply p3h_pair_realize_injective o b x ρ
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  exact (r29GradientOf_bijective o).1 h

theorem p3ad_gradient_energyOn (A : V) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (U A).potential F = SComplex.sumRL F (fun e => (grad A).1 e*(grad A).1 e) := by
  rw [← p3ad_gradient_integral o b x ρ A]
  exact r29IntegralOf_energyOn o (grad A) F

theorem p3ad_path_sample_bound (σ τ : TreeN → Bool) (s t : TreeR QStar) (A : V)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => (U (T σ τ s A)).potential v + -(U (T σ τ t A)).potential v) F ≤
      (omegaRealTwo*omegaRealTwo)*((omegaRealTwo*omegaRealTwo)*((s+ -t)*(s+ -t))*E A A) := by
  let B := R (T σ τ s A)
  let C := R (T σ τ t A)
  have he : omegaRealEnergyOn (fun v => (omegaHaarNamedEnergyCompletion_pinned o B).potential v + -(omegaHaarNamedEnergyCompletion_pinned o C).potential v) F ≤ δ B C := by
    rw [← omegaHaarCompletion_difference_pinned]
    exact (omegaHaarCompletion_energy_exact o (omegaHaarCompletion_difference o B C)).1 _ ⟨F,hF,rfl⟩
  exact TreeR.le_trans he (p3ad_path_lipschitz_square o b x ρ σ τ s t A)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3adPairPinned
#print axioms LocalStar.Rootless.p3adPairGradient
#print axioms LocalStar.Rootless.p3ad_gradient_integral
#print axioms LocalStar.Rootless.p3ad_gradient_injective
#print axioms LocalStar.Rootless.p3ad_gradient_energyOn
#print axioms LocalStar.Rootless.p3ad_path_sample_bound
