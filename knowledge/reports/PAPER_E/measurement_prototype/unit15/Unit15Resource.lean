import Unit15Optimal
import RegrowthEnd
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

theorem matched (v : H p) (a b : F) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) : a*a = 𝟙 + -lamp p g v := by
  rw [← hb,← h,add_assoc,add_neg_cancel,add_zero]

theorem more (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙)
    (n : TreeN) :
    outcome p g v a b n < outcome p g v a b (s n) := by
  have ha := matched p g v a b h hb
  have hg := gap_pos hs
  have hp := partial_unfinished p g v hv a b h n (by rw [ha];exact hg) hs
  have ht := TreeR.mul_pos hl (gap_pos hp)
  have he := actual_yield p g v hv a b h (s n)
  change outcome p g v a b (s n) + (a*a*repeatProduct (a*a) n) * (𝟙 + -lamp p g v) = 𝟙 at he
  rw [mul_assoc,← output p g v hv a b h n,ha,right_distrib,one_mul,neg_mul,
    ← add_assoc,add_right_comm,add_assoc,← add_left_comm 𝟙] at he
  have eq : outcome p g v a b (s n) = outcome p g v a b n +
      lamp p g v * (𝟙 + -outcome p g v a b n) := by
    apply add_right_cancel (c := -(outcome p g v a b n) + -(lamp p g v * (𝟙 + -outcome p g v a b n)))
    rw [add_add_add_comm (outcome p g v a b n),add_neg_cancel,add_neg_cancel,add_zero]
    exact add_left_cancel (a := 𝟙) (by rwa [add_zero,add_left_comm,add_comm (-outcome p g v a b n)])
  rw [eq]
  have hw := TreeR.add_lt_add_right (outcome p g v a b n) ht
  rwa [zero_add,add_comm _ (outcome p g v a b n)] at hw

theorem two_necessary (v : H p) (hv : Live p g v) (a b : F) (h : a*a+b*b=𝟙)
    (hb : b*b = lamp p g v) (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙)
    {lit rest : Bank p u → Bank p u → F} (hc : Channels p u lit rest)
    (hd : lit (dark p g u) (dark p g u) = 𝟘) :
    let y := supply p v a b u 𝟙
    lit y y < lamp p g (renew p g 𝟙 v) := by
  rw [← cubic p g v hv a b h hb]
  exact TreeR.lt_of_le_of_lt (optimal p g v hv a b h u hc hd) (more p g v hv a b h hb hl hs u)

theorem no_finite_bank {κ : F} (hk : 𝟙 < κ) (v : H p) (hv : Live p g v)
    (a b : F) (h : a*a+b*b=𝟙) (ha : 𝟘 < a*a)
    (hl : 𝟘 < lamp p g v) (hs : lamp p g v < 𝟙) :
    ∃ t : TreeN, ∀ (m n : TreeN) (lit rest : Bank p n → Bank p n → F),
      Channels p n lit rest → lit (dark p g n) (dark p g n) = 𝟘 →
      let y := supply p v a b n 𝟙
      lit y y < lamp p g (orbit p g κ v (t+m)) := by
  obtain ⟨t,ht⟩ := finished p g hk hv hl
  refine ⟨t,?_⟩
  intro m n lit rest hc hd
  rw [(ht m).2.1]
  exact TreeR.lt_of_le_of_lt (optimal p g v hv a b h n hc hd) (partial_unfinished p g v hv a b h n ha hs)

end CNNA.PaperEUnit
