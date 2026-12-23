import Unit16FInput
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Tag
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

def proj (v : H p) := S p (J*B p (R p g) v) (R p g)
def off (v : H p) := D p v (proj p g v)
def mix (x y : H p) := A p (proj p g x) (off p g y)

theorem proj_test (x z : H p) : B p (proj p g x) z = B p x (proj p g z) := by
  rw [proj,proj,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm _ x,mul_right_comm]

theorem off_test (x z : H p) : B p (off p g x) z = B p x (off p g z) := by
  rw [off,off,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      proj_test]

theorem mix_test (x y z : H p) :
    B p (mix p g x y) z = B p x (proj p g z) + B p y (off p g z) := by
  rw [mix,omegaHaarCompletion_pair_add_left,proj_test,off_test]

theorem picked (x : H p) : B p (R p g) (proj p g x) = B p (R p g) x := by
  rw [proj,omegaHaarCompletion_pair_scale_right,ready_norm,mul_right_comm,
      left_distrib,mul_one,c109_half_double,one_mul]

theorem proj_mix (x y : H p) : proj p g (mix p g x y) = proj p g x := by
  have hn : B p (R p g) (mix p g x y) = B p (R p g) x := by
    rw [mix,off,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
       picked,picked,add_neg_cancel,add_zero]
  rw [proj,proj,hn]

theorem off_mix (x y : H p) : off p g (mix p g x y) = off p g y := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [off,proj_mix,omegaHaarCompletion_pair_difference_right,mix,
    omegaHaarCompletion_pair_add_right,add_right_comm,add_neg_cancel,zero_add]

theorem recover (x : H p) : A p (proj p g x) (off p g x) = x := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [off,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    add_left_comm,add_neg_cancel,add_zero]

theorem twice (x y : H p) : mix p g (mix p g x y) (mix p g y x) = x := by
  rw [mix,proj_mix,off_mix,recover]

theorem mix_sum (x y z w : H p) :
    mix p g (A p x y) (A p z w) = A p (mix p g x z) (mix p g y w) := by
  apply omegaHaarCompletion_pair_ext
  intro v
  rw [omegaHaarCompletion_pair_comm _ v,omegaHaarCompletion_pair_comm _ v,
      mix_test,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_left,mix_test,mix_test,add_add_add_comm]

theorem mix_scale (a : F) (x y : H p) :
    mix p g (S p a x) (S p a y) = S p a (mix p g x y) := by
  apply omegaHaarCompletion_pair_ext
  intro v
  rw [omegaHaarCompletion_pair_comm _ v,omegaHaarCompletion_pair_comm _ v,mix_test,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,mix_test,left_distrib]

theorem mix_pair (x y z w : H p) :
    B p (mix p g x y) (mix p g z w) + B p (mix p g y x) (mix p g w z) = B p x z + B p y w := by
  rw [mix_test,mix_test,proj_mix,proj_mix,off_mix,off_mix,
      add_comm (B p y (proj p g w)),add_add_add_comm,← omegaHaarCompletion_pair_add_right,
      ← omegaHaarCompletion_pair_add_right,recover,omegaHaarCompletion_add_comm,recover]

end CNNA.PaperEUnit.Tag
