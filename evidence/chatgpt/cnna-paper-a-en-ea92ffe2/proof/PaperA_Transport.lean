import Phase3_0251.CR270e0dabHaarFlight

open CSR CRing TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.NullScreen CNNA.PairedRadiation

namespace CNNA.PaperATransport

set_option warningAsError true
set_option maxHeartbeats 1000000

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "T" => CNNA.PaperFO6Concurrent.run
local notation "s" => TreeN.succ
variable (p : N) (c : Ports) (b : TreeN)

def advance (z : V p) : TreeN → V p
    | [] => z
    | _ :: n => T p c b (advance z n)

theorem stream (L : Lorentz) (z : V p) (n : TreeN) :
    view p c L (advance p c b z (s n)) n = view p c L (T p c b z) TreeN.zero := by
    induction n with
    | nil => rfl
    | cons t n ih =>
        cases t
        change view p c L (T p c b (advance p c b z (s n))) (s n) = _
        rw [view_stream, ih]

theorem prepare_and_transport (k : R175Coordinates)
    (hn : metric k k = 𝟘) (hp : 𝟘 < k.y1) :
    ∃ (L : Lorentz) (hl : L.run ray = k), ∀ w : Screen k, ∃ z : V p,
        (∀ i, atOut p c z i = (𝟘,𝟘)) ∧
        omegaHaarCompletion_pair p z z = pair k w w ∧
        ∀ n, move L ray k hl (point (atOut p c (advance p c b z (s n)) n)) = w := by
    obtain ⟨L,hl⟩ := reaches k hn hp
    subst k
    refine ⟨L,rfl,?_⟩
    intro w
    obtain ⟨z,hz,hw,he⟩ := reaches_screen p c b L w
    exact ⟨z,hz,he,fun n => (stream p c b L z n).trans hw⟩

end CNNA.PaperATransport
