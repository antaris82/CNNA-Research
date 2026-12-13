import Phase3_0199.GenesisFoilAdjacentTransport
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer

open CSR CRing TField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

def ffFoilAdjacentCoord (b : TreeN) : r173RotationCoord :=
  r240ModeCoord (TreeR.ofQ (ffGapAdjacent b)) (ffFoilAdjacentNormalizer b)

theorem ff_foil_adjacent_actual_iterate (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    let z := r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y)
    omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (s b) [c]) n
      (ffFoilAdjacentChart p b c x y) = ffFoilAdjacentChart p b c z.1 z.2 :=
  r240_mode_iterate p _ _ _ _ _ (p3cy_adjacent_angle_mode p b c) (ff_foil_adjacent_normalizes b c) n (x,y)

theorem ff_foil_adjacent_actual_read (p : N) (b : TreeN) (c : Child (r248Arity b))
    (n : TreeN) (x y : F) :
    ffFoilAdjacentRead p b c
      (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (s b) [c]) n
         (ffFoilAdjacentChart p b c x y)) =
      r173RotationMul (r240Powers (ffFoilAdjacentCoord b) n) (x,y) := by
  rw [ff_foil_adjacent_actual_iterate, ff_foil_adjacent_read_chart]

theorem ff_foil_adjacent_native_lambda (b : TreeN) :
    ffGapAdjacent b = (inv (r249P b)*inv (r249P b))*(r249M b*inv (r249P b)) := by
  unfold ffGapAdjacent r249Lambda
  have hn : r249NormSq b TreeN.one = 𝟙 := by
    change (inv (r249P b)*inv (r249P b))*𝟘+𝟙 = 𝟙
    rw [mul_zero,zero_add]
  rw [hn,one_mul]
  unfold r248CEnergy
  have he : natCast (K := QStar) (r248Arity (s b))+ -natCast (r248Arity b) = 𝟙 := by
    change (𝟙+(natCast (r248Arity b):QStar)) + -natCast (r248Arity b) = 𝟙
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [he,one_mul]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_foil_adjacent_actual_iterate
#print axioms LocalStar.Rootless.ff_foil_adjacent_actual_read
#print axioms LocalStar.Rootless.ff_foil_adjacent_native_lambda
