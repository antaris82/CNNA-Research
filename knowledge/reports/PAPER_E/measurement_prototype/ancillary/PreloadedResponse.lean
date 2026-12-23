import PreloadedTape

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

variable {xs : Bool → List (H p)}

theorem arm_tracking (hh : Native p c U U T R) (hc : Captures p c q n V z i a)
    (hx : liveTape p g (xs i)) (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (t r : TreeN) :
    let v := observe p c g V K q n z xs t r
    let m := mass p g (v.used i)
    let y := bank p c i v.wire o t
    m * P ≤ y + mass p g (xs i) * P ∧ y ≤ m * P + P := by
  obtain ⟨hz,hi⟩ := drive_window hc
  rw [replay g hh]
  exact tracking_with_tape g hx hk hg hz
    (fun l => ⟨(hi l).1,TreeR.le_trans (hi l).2 (TreeR.add_le_add_left _ hq)⟩) t

theorem fresh_gap (hh : Native p c U U T R) (hc : Captures p c q n V z i a)
    (hx : liveTape p g (xs i)) (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hu : K*ceiling q ≤ 𝟙) (t r : TreeN) :
    let v := observe p c g V K q n z xs (s t) r
    lamp p g (face p g v i) + gap (K*ceiling q) ≤ 𝟙 := by
  have ht := (arm_tracking g hh hc hx hq hk hg t r).2
  rw [replay g hh] at ht
  let y := Y p c V (launchAt p c q n z) i
  let m := mass p g (tape p g K y (xs i) t)
  change y t ≤ m*P + P at ht
  have hm : m*P + P = (m+𝟙)*P := by rw [right_distrib,one_mul]
  rw [hm] at ht
  have hs := TreeR.add_le_add_right (-((m+𝟙)*P))
    (TreeR.le_trans ((drive_window hc).2 t).2 (TreeR.add_le_add_right (ceiling q) ht))
  rw [add_right_comm ((m+𝟙)*P),add_neg_cancel,zero_add] at hs
  rw [replay g hh]
  change lamp p g (fresh p g P K (y (s t)) (tape p g K y (xs i) t)) + _ ≤ _
  rw [CNNA.PaperEActivation.fresh,lamp_fresh]
  exact under_cap (TreeR.mul_le_mul_of_nonneg_left hk hs) (prod_nonneg hk (ceiling_nonneg q)) hu

theorem dim_preloaded (hh : Native p c U U T R) (hc : Captures p c q n V z i a)
    (hx : liveTape p g (xs i)) (hd : Dim K q) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (t r : TreeN) :
    let v := observe p c g V K q n z xs (s t) r
    lamp p g (face p g v i) + J*J ≤ 𝟙 := by
  obtain ⟨hq,hu,hl⟩ := dim_source hk hd.1 hd.2.1 hd.2.2
  exact TreeR.le_trans (TreeR.add_le_add_left _ hl)
    (fresh_gap g hh hc hx hq hk hg (TreeR.le_of_lt hu) t r)

private theorem cancel_price {x y : F} (h : x*P ≤ y*P) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  have ht := TreeR.mul_lt_mul_of_pos_left price_pos hl
  rw [mul_comm P y,mul_comm P x] at ht
  exact TreeR.not_lt_of_le h ht

def newMass (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (q : C) (z : TreeZ) (xs : Bool → List (H p)) (i : Bool) (a : TreeN) (n : TreeN) :=
  mass p g ((observe p c g W K q n z xs (tick n+a) o).used i) + -mass p g (xs i)

theorem measured_weight (hh : Native p c U U T R) (hc : Captures p c q n V z i a)
    (hx : liveTape p g (xs i)) (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    let m := newMass p c g V K q z xs i a n
    m ≤ acc i q n ∧ acc i q n ≤ m + (mass p g (xs i) + 𝟙) := by
  have ht := arm_tracking g hh hc hx hq hk hg (tick n+a) o
  simp only [newMass,replay g hh,current_bank hc,CNNA.PaperETrain.delay,
    settled p q (TreeN.le_refl n)] at ht ⊢
  let v := tape p g K (Y p c V (launchAt p c q n z) i) (xs i) (tick n+a)
  let m := mass p g v
  let m₀ := mass p g (xs i)
  change m * P ≤ P * acc i q n + m₀ * P ∧ P * acc i q n ≤ m * P + P at ht
  rw [mul_comm P (acc i q n),← right_distrib] at ht
  have hl := TreeR.add_le_add_right (-m₀) (cancel_price ht.1)
  rw [add_assoc,add_neg_cancel,add_zero] at hl
  refine ⟨hl,?_⟩
  change acc i q n ≤ m + -m₀ + (m₀+𝟙)
  rw [← add_assoc,add_assoc m,neg_add_cancel,add_zero]
  apply cancel_price
  rw [right_distrib,one_mul]
  exact ht.2

end CNNA.PaperEAncillary
