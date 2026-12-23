import PreloadedResponse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
open CNNA.PaperETracking CNNA.DotSameInstrumentMix
namespace CNNA.PaperEAncillary

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z j k : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
local notation "J" => c109Half
local notation "V" => recordStep p c T j k
local notation "Σt" => CNNA.PaperELag.total
local notation "μ" => CNNA.PaperELag.average
open CNNA.PaperEPrototype.ReturnStep
variable {xs : Bool → List (H p)}

private theorem estimate (hh : Native p c U U T R) (hc : Captures p c q n V z i a)
    (hx : liveTape p g (xs i)) (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    Tiny (newMass p c g V K q z xs i a n + -(num n*(J*capacity q)))
      ((mass p g (xs i) + 𝟙)+(reciprocal*capacity q+reciprocal*capacity q)) := by
  obtain ⟨hl,hu⟩ := measured_weight g hh hc hx hq hk hg
  let m := newMass p c g V K q z xs i a n
  let b := mass p g (xs i) + 𝟙
  have ha : Tiny (m+ -acc i q n) b := by
    have h₁ := TreeR.add_le_add_right (-acc i q n) hl
    have h₂ := TreeR.add_le_add_right (-acc i q n) hu
    rw [add_neg_cancel] at h₁
    rw [add_neg_cancel,add_right_comm] at h₂
    have h₃ := TreeR.add_le_add_right (-b) h₂
    rw [zero_add,add_assoc,add_neg_cancel,add_zero] at h₃
    have hn : 𝟘 ≤ b := c109_add_nonneg (mass_pos_or_zero g _) (TreeR.le_of_lt TreeR.zero_lt_one)
    exact ⟨h₃,TreeR.le_trans h₁ hn⟩
  have hb := potential_change i q n
  have ht := TreeR.neg_le_neg hb.2
  rw [neg_neg] at ht
  have hd := ha.plus (show Tiny (CNNA.PaperEPrototype.increment i q (turn q n))
    (reciprocal*capacity q+reciprocal*capacity q) from ⟨ht,hb.1⟩)
  rw [CNNA.PaperEPrototype.endpoints,halfMeasure,neg_add,add_assoc,add_assoc,neg_add_cancel,add_zero,mul_assoc] at hd
  exact hd

private theorem telescopes (f : TreeN → F) (e : f o = 𝟘) (n : TreeN) :
    Σt (fun t => f (s t) + -f t) n = f n := by
  induction n with
  | nil => exact e.symm
  | cons d n ih =>
    cases d
    change Σt _ n + (f (s n) + -f n) = _
    rw [ih,add_left_comm,add_neg_cancel,add_zero]
    rfl

def normalized (f : TreeN → F) (n : TreeN) := ofQ (Wired.binv n) * f n

theorem arm_limit (hh : Native p c U U T R)
    (hc : ∀ l, Captures p c q l V z i a) (hx : liveTape p g (xs i))
    (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    ConvergesTo (normalized (newMass p c g V K q z xs i a)) (J*capacity q) := by
  let f := newMass p c g V K q z xs i a
  have h0 : f o = 𝟘 := by
    obtain ⟨h₁,_⟩ := measured_weight g hh (hc o) hx hq hk hg
    apply TreeR.le_antisymm h₁
    have hl (t : TreeN) :
        mass p g (xs i) ≤ mass p g (tape p g K (Y p c V (launchAt p c q o z) i) (xs i) t) := by
      induction t with
      | nil => exact TreeR.le_refl _
      | cons d t ih =>
        cases d
        rw [show (UnitChild.only :: t : TreeN) = s t from rfl, tape_update g hx]
        exact TreeR.le_trans ih (by
          have ht := TreeR.add_le_add_right (mass p g (tape p g K (Y p c V (launchAt p c q o z) i) (xs i) t))
            (yield_nonneg (K*(Y p c V (launchAt p c q o z) i (s t) +
              -((mass p g (tape p g K (Y p c V (launchAt p c q o z) i) (xs i) t)+𝟙)*P))))
          rwa [zero_add] at ht)
    have ht := TreeR.add_le_add_right (-mass p g (xs i)) (hl (tick o + a))
    rw [add_neg_cancel] at ht
    unfold newMass
    rw [replay g hh]
    exact ht
  have ee : normalized f = μ (fun t => f (s t) + -f t) := by
    funext l
    rw [normalized,CNNA.PaperELag.average,telescopes f h0]
  rw [show normalized (newMass p c g V K q z xs i a) = _ from ee]
  apply CNNA.PaperELag.Mean.converges
  apply CNNA.PaperELag.Mean.replace (CNNA.PaperELag.Mean.const (J*capacity q))
    (K := (mass p g (xs i) + 𝟙)+(reciprocal*capacity q+reciprocal*capacity q))
  intro l
  rw [telescopes f h0,CNNA.PaperELag.total_const]
  exact estimate g hh (hc l) hx hq hk hg

end CNNA.PaperEAncillary
