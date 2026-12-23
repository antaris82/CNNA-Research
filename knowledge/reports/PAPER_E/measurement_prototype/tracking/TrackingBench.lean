import TrackingTape
import FiniteBench

/-!
Draft by the reviewer (Claude).  The tracking bound on the actual finite bench:
the state reached by `step` after t ticks, with any transport W and any gain K
such that 1 ≤ K*price.  The four hypotheses concern only the local drive.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.SixArm CNNA.PaperEFront
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

theorem bench_tracking (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) {K : F}
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*price) (x : H p) (i : Bool)
    (h0 : 𝟘 ≤ drive p c W x i o) (h1 : drive p c W x i o ≤ price)
    (hm : ∀ t, drive p c W x i t ≤ drive p c W x i (s t))
    (hi : ∀ t, drive p c W x i (s t) ≤ drive p c W x i t + price) (t r : TreeN) :
    mass p g ((travel (step p c g W K) (start p g x (t+r)) t).used i) * price ≤ drive p c W x i t ∧
    drive p c W x i t ≤
      mass p g ((travel (step p c g W K) (start p g x (t+r)) t).used i) * price + price := by
  rw [realization]
  exact tracking p g hk (TreeR.le_of_lt price_pos) hg (drive p c W x i) h0 h1 hm hi t

end CNNA.PaperEActivation
