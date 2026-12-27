import Phase3_0271.TrainReader

/-! No incoming amplitude past the finite preparation. Old records
    continue to propagate after the last source contact. -/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperETrain

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus

variable (p : N) (q : C)

theorem tail (n a : TreeN) :
    state p q n (tick n + a) =
      ffDRPStoredTrain p g (s (s (ffDRPProtectedAge a))) (program p q n).reverse := by
  induction a with
  | nil =>
    change state p q n (tick n + o) = _
    rw [TreeN.add_zero,← length_program p q n]
    exact AutonomousWrites.finish p g u rfl (TreeN.zero_le u) (program p q n)
  | cons d a ih =>
    cases d
    change state p q n (tick n + s a) = _
    rw [TreeN.add_succ]
    change ffDRPProtectedRound p g u (state p q n (tick n + a)) = _
    rw [ih,ff_drp_protected_train_advance p g rfl]
    rfl

theorem after_zero (n a : TreeN) (i : Bool) :
    ffDRPRecordCoordinates p g (state p q n (s (tick n + a))) i o = 𝟘 := by
  change ffDRPRecordCoordinates p g
    (ffDRPProtectedRound p g u (state p q n (tick n + a))) i o = _
  rw [ff_drp_exact_regional_update p g rfl,tail]
  exact MemoryTrain.source_dark p g rfl _ _ i

theorem after_horizon (n a : TreeN) (i : Bool) (j : TreeN) :
    PacketAge.sample p g (state p q n (s (tick n + a) + j)) i j = 𝟘 := by
  rw [delayed_value,after_zero]

end CNNA.PaperETrain
