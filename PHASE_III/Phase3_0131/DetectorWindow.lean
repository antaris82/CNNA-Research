import Phase3_0131.ResolutionEnergy
import Phase3_0100.DetectorResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "W" => p3ebIncrement o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "E" => omegaHaarCompletion_energy o
local notation "D" => omegaHaarCompletion_difference o
local notation "ω" => r185VectorState o

theorem p3ei_detector_middle_window (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) :
    ω x (p3cxResponseMiddle o a d) = E (W a d x) := by
  rw [p3cx_response_middle]
  change E (D (P d x) (P a (P d x))) = E (D (P d x) (P a x))
  rw [omegaHaarCompletion_reminimize_nested_down o a d h x]

theorem p3ei_detector_last_inner (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) :
    ω x (p3cxResponseLast o a d) = E (P a x) := by
  rw [p3cx_response_last,omegaHaarCompletion_reminimize_nested_down o a d h x]

theorem p3ei_detector_rest_exact (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (x : H) :
    ω x (p3cxResponseFirst o d) + ω x (p3cxResponseLast o a d) =
      E (D x (W a d x)) := by
  rw [p3cx_response_first,p3ei_detector_last_inner o a d h x,
    p3ed_window_error o a d h x,add_comm]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ei_detector_middle_window
#print axioms LocalStar.Rootless.p3ei_detector_last_inner
#print axioms LocalStar.Rootless.p3ei_detector_rest_exact
