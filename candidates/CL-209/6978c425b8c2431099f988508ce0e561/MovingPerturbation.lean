import ConsolidatedR87.MetricComplexRoot
import Phase3_0008.LinearSeries

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingPerturbation
open Energy PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "v₀" => PE.var o
local notation "v₁" => PE.var (s o)
local notation "v₂" => PE.var (s (s o))
local notation "v₃" => PE.var (s (s (s o)))

def quotient (p : N) (R : H p → H p) (r : F) (z : H p) : H p :=
  S p r (D p (R z) z)

private theorem rearrange (p : N) (u v x y : H p) :
    D p (D p u v) (D p x y) = A p (D p u x) (D p y v) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [B p w u,B p w v,B p w x,B p w y]) (show
    polyCheck ((v₀ + -v₁) + -(v₂ + -v₃)) ((v₀ + -v₂)+(v₃ + -v₁)) = true by decide +kernel)

private theorem sqdist_swap (p : N) (u v : H p) : SD p u v = SD p v u := by
  rw [← r86C_haarDist_square,← r86C_haarDist_square,r87C_haarDist_comm p u v]

private theorem sqdist_le (p : N) (u v : H p) (η : F) (h : d p u v ≤ η) :
    SD p u v ≤ η*η := by
  have hd := r86C_haarDist_nonneg p u v
  have hη := TreeR.le_trans hd h
  rw [← r86C_haarDist_square]
  have h1 := TreeR.mul_le_mul_of_nonneg_left hd h
  rw [mul_comm (d p u v) η] at h1
  exact TreeR.le_trans h1 (TreeR.mul_le_mul_of_nonneg_left hη h)

theorem quotient_perturbation (p : N) (R : H p → H p)
    (hR : ∀ a b, SD p (R a) (R b) = SD p a b)
    (r η : F) (u v : H p) (h : d p u v ≤ η) :
    SD p (quotient p R r u) (quotient p R r v) ≤
      (r*r)*(omegaRealTwo*(η*η)+omegaRealTwo*(η*η)) := by
  unfold quotient
  rw [p3h_sqdist_scale]
  apply TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg r)
  unfold r73HaarSqDist
  rw [rearrange]
  have hh := p3h_energy_add_bound p (D p (R u) (R v)) (D p v u)
  change E p (A p (D p (R u) (R v)) (D p v u)) ≤ _
  apply TreeR.le_trans hh
  change omegaRealTwo*SD p (R u) (R v) + omegaRealTwo*SD p v u ≤ _
  rw [hR,sqdist_swap p v u]
  exact TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (sqdist_le p u v η h))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (sqdist_le p u v η h))

def perturbCap (r η : F) : F :=
  (r*r)*(omegaRealTwo*(η*η)+omegaRealTwo*(η*η))

theorem transported_target (p : N) (R : H p → H p)
    (hR : ∀ a b, SD p (R a) (R b) = SD p a b)
    (r η ε : F) (u v target : H p) (hu : d p u v ≤ η)
    (hv : SD p (quotient p R r v) target ≤ ε) :
    SD p (quotient p R r u) target ≤
      omegaRealTwo*perturbCap r η+omegaRealTwo*ε := by
  let a := quotient p R r u
  let b := quotient p R r v
  have h1 : SD p a b ≤ perturbCap r η := quotient_perturbation p R hR r η u v hu
  change SD p a target ≤ _
  unfold r73HaarSqDist
  rw [r87C_difference_chain p a b target]
  apply TreeR.le_trans (p3h_energy_add_bound p (D p a b) (D p b target))
  change omegaRealTwo*SD p a b+omegaRealTwo*SD p b target ≤ _
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hv)

end LocalStar.Rootless.MovingPerturbation
