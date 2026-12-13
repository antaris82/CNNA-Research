import Phase3_0200.FoilNativeFlow

open CSR CRing TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize

theorem ff_foil_base_cut_on_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    P p (r249Base p b) (ffFoilAdjacentChart p b c x y) = ffFoilAdjacentChart p b c x 𝟘 := by
  let a := r249Base p b
  let d := r249Deep p b (TreeN.succ b) [c]
  let r := ffFoilAdjacentNormalizer b
  let u := r249Eta p b [c]
  have h := p3cy_adjacent_angle_mode p b c
  have h0 := omegaHaarSpectralComplex_mode_transverse p a d r _ u h
  have hu : P p a u = u := h.1
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane
  change P p a (omegaHaarCompletion_add p (omegaHaarCompletion_scale p x u)
      (omegaHaarCompletion_scale p y (omegaHaarSpectralComplex p a d r u))) =
    omegaHaarCompletion_add p (omegaHaarCompletion_scale p x u)
      (omegaHaarCompletion_scale p 𝟘 (omegaHaarSpectralComplex p a d r u))
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,hu,h0,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_scale_zeroVector]

theorem ff_foil_base_cut_transport (p : N) (b d : TreeN)
    (c : Child (r248Arity b)) (e : Child (r248Arity d)) (x y : F) :
    ffFoilAdjacentTransport p b d c e (P p (r249Base p b) (ffFoilAdjacentChart p b c x y)) =
    P p (r249Base p d) (ffFoilAdjacentTransport p b d c e (ffFoilAdjacentChart p b c x y)) := by
  rw [ff_foil_base_cut_on_chart,ff_foil_adjacent_transport_chart,ff_foil_adjacent_transport_chart,
    ff_foil_base_cut_on_chart]

theorem ff_foil_base_cut_iterate_read (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    ffFoilAdjacentRead p b c
      (P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
        (r249Deep p b (TreeN.succ b) [c]) n (ffFoilAdjacentChart p b c x y))) =
      ((r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y)).1,𝟘) := by
  rw [ff_foil_adjacent_actual_iterate,ff_foil_base_cut_on_chart,ff_foil_adjacent_read_chart]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_base_cut_on_chart
#print axioms LocalStar.Rootless.ff_foil_base_cut_transport
#print axioms LocalStar.Rootless.ff_foil_base_cut_iterate_read
