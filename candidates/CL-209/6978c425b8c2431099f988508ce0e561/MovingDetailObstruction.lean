import Phase3_0199.GenesisFoilAdjacentTransport
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.MovingDetailObstruction
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffFoilAdjacentChart
local notation "J" => ffFoilAdjacentJ
local notation "d" => r86C_haarDist
local notation "SD" => r73HaarSqDist
local notation "twoF" => ((𝟙 : F)+𝟙)

def detail (p : N) (b : TreeN) (port : Child (r248Arity b)) : H p :=
  J p b port (r249Eta p b [port])

theorem chart_detail (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    X p b port 𝟘 𝟙 = detail p b port := by
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane detail ffFoilAdjacentJ
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem detail_unit (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    B p (detail p b port) (detail p b port) = 𝟙 := by
  rw [← chart_detail,ff_foil_adjacent_chart_pair]
  simp only [zero_mul,one_mul,zero_add]

private theorem deep_le_next (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    OmegaHaarAnchorLE (r249Deep p b (s b) [port]) (r249Base p (s b)) := by
  refine ⟨TreeN.le_refl _,?_⟩
  exact OmegaSelectedWordReach.next p .origin
    (omegaHaarStageChildIncl b (s b) (TreeN.le_succ _) port)

theorem detail_in_next (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    P p (r249Base p (s b)) (detail p b port) = detail p b port := by
  unfold detail ffFoilAdjacentJ omegaHaarSpectralComplex omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_up p _ _ (show
      OmegaHaarAnchorLE (r249Base p b) (r249Base p (s b)) from ⟨TreeN.le_succ _,.origin⟩),
    omegaHaarCompletion_reminimize_nested_up p _ _ (deep_le_next p b port)]

theorem zero_at_birth (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    P p (r249Base p b) (detail p b port) = Z p := by
  unfold detail ffFoilAdjacentJ
  exact omegaHaarSpectralComplex_mode_transverse p _ _ _ _
    _ (p3cy_adjacent_angle_mode p b port)

theorem base_in_next (p : N) (b : TreeN) (port : Child (r248Arity b)) :
    P p (r249Base p (s b)) (r249Eta p b [port]) = r249Eta p b [port] := by
  have he := omegaHaarCompletion_reminimize_nested_up p (r249Base p b) (r249Base p (s b))
    (show OmegaHaarAnchorLE (r249Base p b) (r249Base p (s b)) from ⟨TreeN.le_succ _,.origin⟩)
    (r249Eta p b [port])
  rw [r249_eta_fixed] at he
  exact he

theorem chart_in_next (p : N) (b : TreeN) (port : Child (r248Arity b)) (x y : F) :
    P p (r249Base p (s b)) (X p b port x y) = X p b port x y := by
  change P p (r249Base p (s b)) (omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p x (r249Eta p b [port]))
    (omegaHaarCompletion_scale p y (detail p b port))) = _
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,base_in_next,detail_in_next]
  rfl

theorem next_detail_orthogonal (p : N) (b : TreeN) (kp : Child (r248Arity (s b)))
    (x : H p) (hx : P p (r249Base p (s b)) x = x) :
    B p x (detail p (s b) kp) = 𝟘 := by
  have h := omegaHaarCompletion_reminimize_selfAdjoint p (r249Base p (s b))
    x (detail p (s b) kp)
  rw [hx,zero_at_birth,omegaHaarCompletion_pair_zero_right] at h
  exact h

theorem next_detail_orthogonal_chart (p : N) (b : TreeN) (port : Child (r248Arity b))
    (kp : Child (r248Arity (s b))) (x y : F) :
    B p (X p b port x y) (detail p (s b) kp) = 𝟘 :=
  next_detail_orthogonal p b kp _ (chart_in_next p b port x y)

theorem adjacent_details_orthogonal (p : N) (b : TreeN) (port : Child (r248Arity b))
    (kp : Child (r248Arity (s b))) :
    B p (detail p b port) (detail p (s b) kp) = 𝟘 :=
  next_detail_orthogonal p b kp _ (detail_in_next p b port)

theorem moving_detail_sqdist (p : N) (b : TreeN) (port : Child (r248Arity b))
    (kp : Child (r248Arity (s b))) :
    SD p (X p b port 𝟘 𝟙) (X p (s b) kp 𝟘 𝟙) = twoF := by
  rw [chart_detail,chart_detail]
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    detail_unit p b port,detail_unit p (s b) kp,
    adjacent_details_orthogonal,omegaHaarCompletion_pair_comm p (detail p (s b) kp) (detail p b port),
    adjacent_details_orthogonal]
  simp only [neg_zero,add_zero,zero_add,neg_neg]

end LocalStar.Rootless.MovingDetailObstruction
