import Unit15Coupling
import Unit15DAttain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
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

theorem full_cost {n : TreeN} {lit rest : Bank p n → Bank p n → F}
    (h : Channels p n lit rest) (x y : Bank p n)
    (hy : kernel p n y y = 𝟙) (hf : lit y y = 𝟙) :
    kernel p n x y * kernel p n x y ≤ lit x x := by
  have hr := h.split y y
  rw [hy,hf] at hr
  have hd : rest y y = 𝟘 := add_left_cancel (hr.trans (add_zero _).symm)
  have he := h.no x y
  rw [hd,mul_zero] at he
  have hz := (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm he (omegaReal_square_nonneg _))
  have hs := h.split x y
  rw [hz,add_zero] at hs
  have ha := h.yes x y
  rwa [hs,hf,mul_one] at ha

private theorem squares (a b : F) :
    (a+b)*(a+b) ≤ (a*a+b*b)+(a*a+b*b) := by
  have he : (a+b)*(a+b)+(a+ -b)*(a+ -b) = (a*a+b*b)+(a*a+b*b) := by
    rw [right_distrib,right_distrib (a) (-b),add_add_add_comm,
        ← left_distrib,neg_mul,left_distrib b,left_distrib b a (-b),
        mul_neg,neg_add,neg_neg,add_add_add_comm (b*a),add_neg_cancel,zero_add,
        add_add_add_comm a b,add_neg_cancel,add_zero,left_distrib,add_add_add_comm (a*a)]
  have hs := TreeR.add_le_add_left ((a+b)*(a+b)) (omegaReal_square_nonneg (a+ -b))
  rwa [add_zero,he] at hs

theorem error_floor (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (n : TreeN) {lit rest : Bank p n → Bank p n → F} (hc : Channels p n lit rest)
    (hd : 𝟘 ≤ lit (dark p g n) (dark p g n))
    (hf : 𝟘 ≤ rest (supply p v a b n 𝟙) (supply p v a b n 𝟙)) :
    let x := dark p g n
    let y := supply p v a b n 𝟙
    let error := lit x x + rest y y
    repeatProduct (a*a) n * (𝟙 + -lamp p g v) ≤ error + error := by
  let x := dark p g n
  let y := supply p v a b n 𝟙
  have hx : kernel p n x x = 𝟙 := Detector.normalized_dark p g n
  have hy : kernel p n y y = 𝟙 := normalized_kernel p g _ hv _ _ h n
  have hi := TreeR.add_le_add_right (rest x x) hd
  rw [zero_add,hc.split,hx] at hi
  have hj := TreeR.add_le_add_left (lit y y) hf
  rw [add_zero,hc.split,hy] at hj
  have hl := TreeR.mul_le_mul_of_nonneg_left hd hj
  have hr := TreeR.mul_le_mul_of_nonneg_left hf hi
  rw [mul_one] at hl
  rw [mul_one,mul_comm] at hr
  have ht := TreeR.add_le_add (TreeR.le_trans (hc.yes x y) hl) (TreeR.le_trans (hc.no x y) hr)
  have hb := squares (lit x y) (rest x y)
  rw [hc.split] at hb
  rw [← overlap p g v hv a b n]
  exact TreeR.le_trans hb (TreeR.add_le_add ht ht)

end CNNA.PaperEUnit
