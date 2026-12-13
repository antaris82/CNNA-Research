import Phase3_0075.RadialCauchy
import Rootless_Global.G548HaarCompletionDiagonal

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "V" => (fun H => omegaRadialVariation root j H (omegaGeometricVariationProfile j))
local notation "F" => (omegaRadialCarrier root j)
local notation "X" => (p3bxRadialVector p root j)

def p3bzRadialName (n : TreeN) : OmegaHaarNamedEnergyCauchy p :=
  omegaHaarTruncationNamedSequence p
    (r163FiniteRationalCarrier p (F n) (V n) (omegaRadialVariation_drop_off_carrier root j n _))
    (r163FiniteRationalTruncation p (F n) (omegaRadialCarrier_nodup root j n) (V n)
      (omegaRadialVariation_drop_off_carrier root j n _))

theorem p3bz_radial_name_class (n : TreeN) : omegaHaarNamedEnergy_class p (p3bzRadialName p root b n) = X n := by
  apply r164EdgeCoord_ext p
  intro e
  change r164EdgeCoord p (r163FiniteRationalCompletion p (F n) (omegaRadialCarrier_nodup root j n)
    (V n) (omegaRadialVariation_drop_off_carrier root j n _)) e = _
  rw [r164EdgeCoord_drop,r163FiniteRationalCompletion_drop,p3bx_radial_vector_coordinate]

theorem p3bz_radial_stage_cauchy : OmegaPinnedRealEnergyCauchy
    (fun n => omegaHaarNamedEnergyCompletion_pinned p (X n)) (fun k => k) := by
  intro k n m hn hm G hG
  rw [← omegaHaarCompletion_difference_pinned,p3bx_radial_difference_energy]
  exact TreeR.ofQ_le_ofQ (p3by_radial_cauchy root b k n m hn hm G hG)

theorem p3bz_radial_names_cauchy : OmegaPinnedRealEnergyCauchy
    (fun n => omegaHaarNamedEnergyLimit p (p3bzRadialName p root b n)) (fun k => k) := by
  have he : (fun n => omegaHaarNamedEnergyLimit p (p3bzRadialName p root b n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned p (X n) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned p) (p3bz_radial_name_class p root b n)
  rw [he]
  exact p3bz_radial_stage_cauchy p root b

def p3bzRadialLimit : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarNamedEnergy_class p (omegaHaarNamedDiagonal p (p3bzRadialName p root b)
    (fun k => k) (p3bz_radial_names_cauchy p root b))

theorem p3bz_radial_limit_converges : OmegaHaarCompletionConverges p X (p3bzRadialLimit p root b) := by
  have he : (fun n => omegaHaarNamedEnergyLimit p (p3bzRadialName p root b n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned p (X n) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned p) (p3bz_radial_name_class p root b n)
  unfold OmegaHaarCompletionConverges
  rw [← he]
  exact omegaHaarNamedDiagonal_strong p (p3bzRadialName p root b) _ (p3bz_radial_names_cauchy p root b)

theorem p3bz_radial_limit_unique (L : OmegaHaarNamedEnergyCompletion p) (hL : OmegaHaarCompletionConverges p X L) :
    L = p3bzRadialLimit p root b :=
  omegaHaarCompletion_limit_unique p X L _ hL (p3bz_radial_limit_converges p root b)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bzRadialName
#print axioms LocalStar.Rootless.p3bz_radial_name_class
#print axioms LocalStar.Rootless.p3bz_radial_stage_cauchy
#print axioms LocalStar.Rootless.p3bz_radial_names_cauchy
#print axioms LocalStar.Rootless.p3bzRadialLimit
#print axioms LocalStar.Rootless.p3bz_radial_limit_converges
#print axioms LocalStar.Rootless.p3bz_radial_limit_unique
