import H17Settlement
import LiveLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ContactTreeN (turn denominator recip recip_spec turn_unit)
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperEPrototype CNNA.PaperELimit CNNA.PaperETemporal
open CNNA.PaperELive
open LocalStar.Rootless.PortBridge

namespace CNNA.RadiativeBridge
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "M" => r173RotationMul
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "G" => ffDRPRecordGain apparatus u
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def lateA (p : N) (k : TreeN) := (writePair p (turn ideal k) (s two)).2

theorem first_both_positive (p : N) :
    𝟘 < lateA p o * lateA p o ∧ 𝟘 < lateB p o * lateB p o := by
    have ha := (CNNA.PaperETrain.prices p ideal o false).2.2.2
    rw [calibrated_deposit] at ha
    change lateA p o * lateA p o * (𝟙+𝟙) = ofQ lateQ*((G+G)*eval (weight o)) at ha
    have hb := weighted_late p o
    rw [initial_weights.1,eval_const,halfR_agree] at ha
    rw [initial_weights.2,eval_const,halfR_agree] at hb
    have hp : (𝟘:F) < ofQ lateQ := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ splitQ_pos.2
    have hg : (𝟘:F) < G+G := CNNA.Elastic.sum_pos site_gain.2 site_gain.2
    have hpos := TreeR.mul_pos hp (TreeR.mul_pos hg c109_half_pos)
    have ht : (𝟘:F) < 𝟙+𝟙 := CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one
    refine ⟨?_,?_⟩
    · apply c109_pos_of_mul_pos ht
      rw [ha]
      exact hpos
    · apply c109_pos_of_mul_pos ht
      rw [hb]
      exact hpos

theorem charge_split (r k : F) :
    let v := M (turn k) (r,𝟘)
    v.1*v.1 + v.2*v.2 = r*r := by
    have h := r173Rotation_norm_mul (turn k) (r,𝟘)
    rw [show r173RotationNorm (turn k) = 𝟙 from turn_unit k,one_mul] at h
    change (M (turn k) (r,𝟘)).1*(M (turn k) (r,𝟘)).1 +
        (M (turn k) (r,𝟘)).2*(M (turn k) (r,𝟘)).2 = r*r+𝟘*𝟘 at h
    rwa [zero_mul,add_zero] at h

theorem signed_bank (r k : F) :
    (M (turn (-k)) (r,𝟘)).1 = (M (turn k) (r,𝟘)).1 ∧
    (M (turn (-k)) (r,𝟘)).2 = -(M (turn k) (r,𝟘)).2 := by
    have hd : denominator (-k) = denominator k := by rw [denominator,denominator,neg_mul_neg]
    have he := recip_spec (-k)
    rw [hd] at he
    have hi := TreeR.inv_unique he (recip_spec k)
    unfold CNNA.ContactTreeN.turn
    simp only [hi,r173RotationMul,mul_zero,neg_zero,add_zero,← neg_add,neg_mul,mul_neg,neg_neg,true_and]

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "O" => CNNA.Radiative.orbit p c b
local notation "P" => CNNA.LoadedContact.pulse p c
local notation "J" => CNNA.Radiative.occupation p c

theorem full_supply (r v t : F) (d n : TreeN) :
    E p (O (P r v t d) n) = r*r+v*v+t*t := by
    rw [CNNA.Radiative.orbit_energy,← omegaHaarCompletion_pair_self,CNNA.LoadedContact.input_pair]

theorem depletion_and_radiation (r v t : F) (d n : TreeN) :
    let a := M (turn (v*t)) (r,𝟘)
    let z := B p L (O (P r v t d) (s (s d)+n))
    z*z+a.2*a.2 = r*r ∧
    ConvergesTo (fun j => J (O (P r v t d) (s (s d)+j)) (s j)) (a.2*a.2+t*t) := by
    dsimp only
    rw [CNNA.Radiative.isolate]
    exact ⟨charge_split r (v*t),CNNA.Radiative.emitted_limit p c b r v t d⟩

theorem opposite_phase_charge (r v t : F) (d n : TreeN) :
    B p L (O (P r v t d) (s (s d)+n)) =
      B p L (O (P r v (-t) d) (s (s d)+n)) := by
    rw [CNNA.Radiative.isolate,CNNA.Radiative.isolate,mul_neg,(signed_bank r (v*t)).1]

theorem funded_read (x : OmegaHaarNamedEnergyCompletion p) (n j : TreeN) :
    B p (ffLateralOut p c.g.second (s j)) (O x (s n+j)) =
      CNNA.ClosedReturn.fresh p c.toPorts (O x (s n)) :=
    CNNA.Radiative.permanent p c b x n j

end CNNA.RadiativeBridge
