import Unit15Product
import Unit15Observable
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

def kernel (n : TreeN) (x y : Bank p n) := J*(form p n x y).1

structure Channels (n : TreeN) (lit rest : Bank p n → Bank p n → F) : Prop where
  split : ∀ x y, lit x y + rest x y = kernel p n x y
  yes : ∀ x y, lit x y * lit x y ≤ lit x x * lit y y
  no : ∀ x y, rest x y * rest x y ≤ rest x x * rest y y

theorem limit {n : TreeN} {lit rest : Bank p n → Bank p n → F}
    (h : Channels p n lit rest) (x y : Bank p n)
    (hx : kernel p n x x = 𝟙) (hy : kernel p n y y = 𝟙) (hd : lit x x = 𝟘) :
    lit y y + kernel p n x y * kernel p n x y ≤ 𝟙 := by
  have hc := h.yes x y
  rw [hd,zero_mul] at hc
  have hz := (omegaReal_square_eq_zero_iff _).1 (TreeR.le_antisymm hc (omegaReal_square_nonneg _))
  have hs := h.split x x
  rw [hd,zero_add,hx] at hs
  have hu := h.split x y
  rw [hz,zero_add] at hu
  have hr := h.no x y
  rw [hs,one_mul,hu] at hr
  have hw := TreeR.add_le_add_left (lit y y) hr
  rwa [h.split,hy] at hw

def dark (n : TreeN) := supply p (R p g) 𝟙 𝟘 n 𝟙

theorem dark_control (n : TreeN) : outcome p g (R p g) 𝟙 𝟘 n = 𝟘 := by
  have hl := actual_yield p g _ (ready_live p g) 𝟙 𝟘 (by rw [mul_one,mul_zero,add_zero]) n
  rw [mul_one,ones,lamp_ready,neg_zero,add_zero,one_mul] at hl
  exact add_right_cancel (hl.trans (zero_add _).symm)

theorem normalized_kernel (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙) (n : TreeN) :
    let y := supply p v a b n 𝟙
    kernel p n y y = 𝟙 := by
  dsimp only [kernel]
  rw [input_norm _ _ _ _ h,hv.2,left_distrib,mul_one,c109_half_double]

theorem overlap (v : H p) (hv : Live p g v) (a b : F) (n : TreeN) :
    let z := kernel p n (dark p g n) (supply p v a b n 𝟙)
    z*z = repeatProduct (a*a) n * (𝟙 + -lamp p g v) := by
  obtain ⟨t,w,hw,e⟩ := as_split p g hv.1
  have he : J*B p (R p g) v = t := by
    rw [e,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      stored_orthogonal p g hw,add_zero,ready_norm,mul_left_comm,left_distrib,mul_one,
      c109_half_double,mul_one]
  have hl := split_balance p g hv.2 t hw e
  have ht : 𝟙 + -lamp p g v = t*t := by rw [← hl,add_right_comm,add_neg_cancel,zero_add]
  have hk : kernel p n (dark p g n) (supply p v a b n 𝟙) = repeatProduct a n*t := by
    rw [kernel,dark,product_law,one_mul,one_mul,zero_mul,add_zero,one_mul,mul_left_comm,he]
  dsimp only
  rw [hk,mul_mul_mul_comm,power_square,ht]

theorem optimal (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (n : TreeN) {lit rest : Bank p n → Bank p n → F}
    (hc : Channels p n lit rest) (hd : lit (dark p g n) (dark p g n) = 𝟘) :
    let y := supply p v a b n 𝟙
    lit y y ≤ outcome p g v a b n := by
  have hi := limit p hc (dark p g n) (supply p v a b n 𝟙)
    (normalized_kernel p g _ (ready_live p g) _ _ (by rw [mul_one,mul_zero,add_zero]) n)
    (normalized_kernel p g _ hv _ _ h n) hd
  have he := overlap p g v hv a b n
  let k := repeatProduct (a*a) n * (𝟙 + -lamp p g v)
  change _ + _ ≤ 𝟙 at hi
  rw [he] at hi
  have ht := TreeR.add_le_add_right (-k) hi
  change _ + k + -k ≤ _ at ht
  rw [add_assoc,add_neg_cancel,add_zero] at ht
  have ha : outcome p g v a b n + k = 𝟙 := actual_yield p g v hv a b h n
  have hsub : 𝟙 + -k = outcome p g v a b n := by
    calc
      _ = (outcome p g v a b n + k) + -k := congrArg (fun z : F => z + -k) ha.symm
      _ = _ := by rw [add_assoc,add_neg_cancel,add_zero]
  rw [hsub] at ht
  exact ht

end CNNA.PaperEUnit
