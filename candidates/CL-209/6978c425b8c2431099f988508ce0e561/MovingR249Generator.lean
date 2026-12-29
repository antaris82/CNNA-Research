import ChordGenerator
import MovingPerturbation

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingR249Generator
open Energy ChordGenerator PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffFoilAdjacentChart
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "R" => doubleResponse
local notation "Cut" => OmegaHaarAnchorIndex
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "v₀" => PE.var o
local notation "v₁" => PE.var (s o)
local notation "v₂" => PE.var (s (s o))
local notation "v₃" => PE.var (s (s (s o)))

def quotient (p : N) (k : TreeN) (port : Child (r248Arity k)) (r : F) (z : H p) : H p :=
  S p r (D p (R p k port z) z)

private theorem response_sqdist (p : N) (k : TreeN) (port : Child (r248Arity k)) (u v : H p) :
    SD p (R p k port u) (R p k port v) = SD p u v := by
  unfold r73HaarSqDist
  have hf (x y : H p) : E p (D p x y) =
      (B p x x + -B p x y) + -(B p y x + -B p y y) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  rw [hf,hf]
  simp only [doubleResponse,omegaHaarCompletion_responseIterate_pair]

def perturbCap (r η : F) : F := MovingPerturbation.perturbCap r η

theorem quotient_perturbation (p : N) (k : TreeN) (port : Child (r248Arity k))
    (r η : F) (u v : H p) (h : d p u v ≤ η) :
    SD p (quotient p k port r u) (quotient p k port r v) ≤ perturbCap r η :=
  MovingPerturbation.quotient_perturbation p (R p k port) (response_sqdist p k port) r η u v h

def tangent (p : N) (k : TreeN) (port : Child (r248Arity k)) (r x y : F) : H p :=
  S p (-(r*tick k)) (ffFoilAdjacentJ p k port (X p k port x y))

def idealCap (k : TreeN) (r x y : F) : F :=
  ((r*tick k)*(r*tick k))*(twoF*twoF*ofQ (ffGapAdjacent k))*(x*x+y*y)

theorem transported_generator (p : N) (k : TreeN) (port : Child (r248Arity k))
    (r η x y : F) (z : H p) (hz : d p z (X p k port x y) ≤ η) :
    SD p (quotient p k port r z) (tangent p k port r x y) ≤
      omegaRealTwo*perturbCap r η+omegaRealTwo*idealCap k r x y := by
  let u := quotient p k port r z
  let v := quotient p k port r (X p k port x y)
  let w := tangent p k port r x y
  have h1 : SD p u v ≤ perturbCap r η := quotient_perturbation p k port r η z _ hz
  have h2 : SD p v w = idealCap k r x y := reference_generator_exact p k port x y r
  change SD p u w ≤ _
  unfold r73HaarSqDist
  rw [r87C_difference_chain p u v w]
  have h := p3h_energy_add_bound p (D p u v) (D p v w)
  apply TreeR.le_trans h
  change omegaRealTwo*SD p u v+omegaRealTwo*SD p v w ≤ _
  rw [h2]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1) (TreeR.le_refl _)

theorem transported_target (p : N) (k : TreeN) (port : Child (r248Arity k))
    (r η ε : F) (u v target : H p) (hu : d p u v ≤ η)
    (hv : SD p (quotient p k port r v) target ≤ ε) :
    SD p (quotient p k port r u) target ≤
      omegaRealTwo*perturbCap r η+omegaRealTwo*ε :=
  MovingPerturbation.transported_target p (R p k port) (response_sqdist p k port) r η ε u v target hu hv

theorem response_dist (p : N) (k : TreeN) (port : Child (r248Arity k)) (u v : H p) :
    d p (R p k port u) (R p k port v) = d p u v := by
  unfold r86C_haarDist r85D_energyNorm
  change r84C_sqrtR (SD p (R p k port u) (R p k port v)) = r84C_sqrtR (SD p u v)
  rw [response_sqdist]

end LocalStar.Rootless.MovingR249Generator
