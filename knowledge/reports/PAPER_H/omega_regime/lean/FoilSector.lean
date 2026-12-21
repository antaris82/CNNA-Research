import SectorRead
import Phase3_0200.FoilNativeFlow
import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TreeR
namespace LocalStar.Rootless.FoilSector
open SectorRead

variable (p : OmegaNode TreeN.zero)
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "S" => omegaHaarCompletion_scale p
local notation "B" => omegaHaarCompletion_pair p
local notation "C" => ffFoilAdjacentChart p
local notation "J" => ffFoilAdjacentJ p
local notation "U" => omegaHaarCompletion_responseIterate p
local notation "o" => TreeN.zero
local notation "k" => p3daBinaryChild
local notation "u" => r249Eta p
local notation "a" => r249Base p
local notation "f" => (fun (b : TreeN) (c : Child (r248Arity b)) => r249Deep p b (TreeN.succ b) [c])

theorem project_chart (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
        P (a b) (C b c x y) = S x (u b [c]) := by
    have hm := p3cy_adjacent_angle_mode p b c
    have hz : P (a b) (J b c (u b [c])) = omegaHaarCompletion_zero p :=
        omegaHaarSpectralComplex_mode_transverse p _ _ _ _ _ hm
    change P (a b) (omegaHaarCompletion_add p (S x (u b [c])) (S y (J b c (u b [c])))) = _
    rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale, hm.1,
        omegaHaarCompletion_reminimize_scale, hz, omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]

theorem chart_read (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
        read p (a b) (C b c x y) = x*x := by
    unfold SectorRead.read
    rw [project_chart, omegaHaarCompletion_energy_scale, p3cy_adjacent_angle_unit, mul_one]

theorem chart_contrast (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
        read p (a b) (C b c x y) = x*x ∧ read p (a b) (J b c (C b c x y)) = y*y := by
    exact ⟨chart_read p b c x y, by rw [ff_foil_adjacent_chart_complex, chart_read, neg_mul_neg]⟩

theorem chart_observable (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (x y : F) :
        let v := U (a b) (f b c) n (C b c x y)
        let z := r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y)
        let X := r181AlgebraClass p (.sector (a b))
        r185RegionAlgebra p (r185ConeRegion (a b)) X ∧
        r185VectorState p v X = z.1*z.1 ∧ r185VectorState p (J b c v) X = z.2*z.2 := by
    refine ⟨r185RegionAlgebra_sector p _ _ (omegaHaarAnchorLE_refl _), ?_⟩
    dsimp only
    rw [ff_foil_adjacent_actual_iterate]
    have h := chart_contrast p b c (r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y)).1
        (r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y)).2
    rw [read_pair, read_pair] at h
    exact h

theorem binary_seed : C o k 𝟙 𝟘 = p3daBinaryMode p [] := by
    change omegaHaarCompletion_add p (S 𝟙 (u o [k])) (S 𝟘 (J o k (u o [k]))) = _
    rw [omegaHaarCompletion_scale_one, omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero, p3cw_eta_root]
    rfl

theorem binary_coefficient (v : H) :
        shell p [] v = (ffFoilAdjacentRead p o k v).1 * (ffFoilAdjacentRead p o k v).1 := by
    change shell p [] v = B (u o [k]) v * B (u o [k]) v
    rw [shell_square, omegaHaarCompletion_pair_comm p v, p3cw_eta_root]
    rfl

theorem binary_orbit (n : TreeN) (x y : F) :
        let v := U (a o) (f o k) n (C o k x y)
        let z := r173RotationMul (r240Powers (ffFoilAdjacentCoord o) n) (x,y)
        shell p [] v = z.1*z.1 ∧ shell p [] (J o k v) = z.2*z.2 := by
    dsimp only
    rw [ff_foil_adjacent_actual_iterate, ff_foil_adjacent_chart_complex,
        binary_coefficient, binary_coefficient, ff_foil_adjacent_read_chart, ff_foil_adjacent_read_chart]
    exact ⟨rfl, neg_mul_neg _ _⟩

end LocalStar.Rootless.FoilSector

#print axioms LocalStar.Rootless.FoilSector.project_chart
#print axioms LocalStar.Rootless.FoilSector.chart_read
#print axioms LocalStar.Rootless.FoilSector.chart_contrast
#print axioms LocalStar.Rootless.FoilSector.chart_observable
#print axioms LocalStar.Rootless.FoilSector.binary_seed
#print axioms LocalStar.Rootless.FoilSector.binary_coefficient
#print axioms LocalStar.Rootless.FoilSector.binary_orbit
