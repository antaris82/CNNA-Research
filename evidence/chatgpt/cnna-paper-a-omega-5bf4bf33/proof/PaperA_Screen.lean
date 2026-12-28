import Phase3_0251.CR270e0dabHaarFlight
import LocalStar.ResponseLorentzB13BasisNondegenerate
import LocalStar.ResponseLorentzB13SignAmbiguity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

namespace CNNA.PaperAScreen

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "S" => NullScreen.Screen NullScreen.ray

def toScreen (p : N) (z : H p) : S :=
  NullScreen.point (HaarScreen.readX p z, HaarScreen.readY p z)

def back (p : N) (w : S) : H p :=
  HaarScreen.put p (NullScreen.read w).1 (NullScreen.read w).2

theorem to_put (p : N) (x y : F) :
    toScreen p (HaarScreen.put p x y) = NullScreen.point (x,y) := by
  unfold toScreen
  rw [(HaarScreen.read_put p x y).1, (HaarScreen.read_put p x y).2]

theorem to_back (p : N) (w : S) : toScreen p (back p w) = w := by
  unfold back
  rw [to_put]
  exact NullScreen.point_read w

theorem back_to_visible (p : N) (w : Child (r248Arity TreeN.one) → F) :
    back p (toScreen p (StarCompression.visible p TreeN.one w)) =
      StarCompression.visible p TreeN.one w := by
  unfold back toScreen
  rw [NullScreen.read_point]
  exact HaarScreen.recover p w

theorem gram_on_chart (p : N) (x y u v : F) :
    NullScreen.pair NullScreen.ray (toScreen p (HaarScreen.put p x y))
        (toScreen p (HaarScreen.put p u v)) =
      omegaHaarCompletion_pair p (HaarScreen.put p x y) (HaarScreen.put p u v) := by
  rw [to_put, to_put, NullScreen.pair_point, HaarScreen.gram]

theorem quarter (p : N) (x y : F) :
    toScreen p (StarCompression.visible p TreeN.one
      (HaarScreen.oriented (HaarScreen.modes x y))) = NullScreen.point (-y,x) := by
  rw [HaarScreen.oriented_put, to_put]

theorem mirror (p : N) (x y : F) :
    toScreen p (StarCompression.visible p TreeN.one
      (HaarScreen.mirror (HaarScreen.modes x y))) = NullScreen.point (x,-y) := by
  rw [HaarScreen.mirror_put, to_put]

#print axioms to_put
#print axioms to_back
#print axioms back_to_visible
#print axioms gram_on_chart
#print axioms quarter
#print axioms mirror

end CNNA.PaperAScreen
