import ChannelErrors
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

variable (p q r : QStar) (w v z : Word)
def rests (k : TreeN) := res p w k + res q v k + res r z k
def obs (f : F → F → F → F) (k : TreeN) := f (mark p w k) (mark q v k) (mark r z k)

theorem triple_balance (k : TreeN) (h : eval (w k)+eval (v k)+eval (z k)=𝟙) :
    obs p q r w v z err k + rests p q r w v z k =
    (obs p q r w v z pairs k + obs p q r w v z doubles k) + rests p q r w v z (s k) := by
  have a : (mark p w k + mark q v k + mark r z k) + rests p q r w v z (s k) =
      rests p q r w v z k + 𝟙 := by
    unfold rests
    rw [add_add_add_comm (_+_) (mark r z k),add_add_add_comm (mark p w k) (mark q v k),
        step,step,step,add_add_add_comm (res p w k) _ (res q v k),add_add_add_comm (_+_) _ (res r z k),h]
  have b := (binary_id (emits p w k) (emits q v k) (emits r z k)).1
  unfold obs
  apply add_right_cancel (c := (𝟙:F))
  rw [add_assoc _ (rests _ _ _ _ _ _ k),← a,← add_assoc,b,add_assoc 𝟙,add_assoc 𝟙,
    add_comm 𝟙]

theorem error_count (n : TreeN) (h : ∀ k, eval (w k)+eval (v k)+eval (z k)=𝟙) :
    total (obs p q r w v z err) n + rests p q r w v z o =
    (total (obs p q r w v z pairs) n + total (obs p q r w v z doubles) n) +
      rests p q r w v z n := by
  induction n with
  | nil =>
    change 𝟘 + rests p q r w v z o = (𝟘+𝟘) + rests p q r w v z o
    rw [zero_add (𝟘:F)]
  | cons d n ih =>
    cases d
    change total _ (s n) + _ = (total _ (s n) + total _ (s n)) + rests p q r w v z (s n)
    rw [total_next,total_next,total_next,add_comm (total _ n),add_assoc,ih,
      add_add_add_comm (total _ n) (obs _ _ _ _ _ _ pairs n),add_assoc (total _ n + _),
      ← triple_balance p q r w v z n (h n),add_left_comm]

end CNNA.PaperEChannels
