import GainBridge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
namespace CNNA.PaperETracking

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
  {q : C} {n a b : TreeN} {z : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}

private theorem strict_drive {x d : F} (hk : 𝟘 ≤ K) (hd : d < P)
    (hu : K*x ≤ 𝟙 + K*(d + -P)) : K*x < 𝟙 := by
  rcases TreeR.lt_cotrans (K*x) TreeR.zero_lt_one with h|h
  · have hp : 𝟘 < K := by
      rcases TreeR.apart_of_apart_mul_left (Or.inr h : RApart (K*x) 𝟘) with hm|hm
      · exact False.elim (TreeR.not_lt_of_le hk hm)
      · exact hm
    have ha := TreeR.add_lt_add_right (-P) hd
    rw [add_neg_cancel] at ha
    have hb := TreeR.add_lt_add_right 𝟙 (TreeR.mul_lt_mul_of_pos_left hp ha)
    rw [mul_zero,zero_add,add_comm] at hb
    exact TreeR.lt_of_le_of_lt hu hb
  · exact h

private theorem update_cap {x : F} (hg : K*P ≤ 𝟙) (hz : x < 𝟙) :
    x + K*P*(𝟙 + -fraction x) ≤ 𝟙 := by
  have ha := TreeR.le_trans (clamp_dominates (TreeR.le_of_lt hz)) (fraction_ge_response x)
  have he := TreeR.add_le_add_right (-fraction x) (fraction_hi x)
  rw [add_neg_cancel] at he
  have hb := TreeR.mul_le_mul_of_nonneg_left he hg
  rw [mul_one,mul_comm] at hb
  have hh := TreeR.add_le_add ha hb
  rw [add_left_comm,add_neg_cancel,add_zero] at hh
  exact hh

private theorem weak_step {x y m : F} (hk : 𝟘 ≤ K) (hg : K*P ≤ 𝟙)
    (hu : K*(x + -(m*P)) ≤ 𝟙) (hd : y + -x < P) :
    let w := K*(y + -((m+𝟙)*P))
    w < 𝟙 ∧ K*(y + -((m + fraction w)*P)) ≤ 𝟙 := by
  let w := K*(y + -((m+𝟙)*P))
  have he : w = K*(x + -(m*P))+K*((y+ -x) + -P) := by
    unfold w
    rw [← left_distrib,right_distrib,one_mul,neg_add,add_add_add_comm x (-(m*P)),
      add_left_comm x y (-x),add_neg_cancel,add_zero]
  have hw : w < 𝟙 := strict_drive hk hd (by change w ≤ _; rw [he]; exact TreeR.add_le_add_right _ hu)
  have ha : K*(y + -((m + fraction w)*P)) = w + K*P*(𝟙 + -fraction w) := by
    unfold w
    rw [mul_assoc K P,← left_distrib,right_distrib,right_distrib,left_distrib P,mul_one,one_mul,
      mul_neg,neg_add,neg_add,add_assoc y,add_assoc (-(m*P)),← add_assoc (-P),neg_add_cancel,zero_add,mul_comm P]
  refine ⟨hw,?_⟩
  rw [ha]
  exact update_cap hg hw

theorem weak_tape (p : N) (V : TreeN → F) (hk : 𝟘 ≤ K) (hg : K*P ≤ 𝟙)
    (h0 : V o = 𝟘) (hd : ∀ t, V (s t) + -V t < P) (t : TreeN) :
    K*(V t + -(mass p g (walk p g P K V t)*P)) ≤ 𝟙 ∧
    ∀ x ∈ walk p g P K V t, lamp p g x < 𝟙 := by
  induction t with
  | nil =>
    refine ⟨?_,fun _ h => by cases h⟩
    change K*(V o + -(𝟘*P)) ≤ 𝟙
    rw [h0,zero_mul,neg_zero,zero_add,mul_zero]
    exact TreeR.le_of_lt TreeR.zero_lt_one
  | cons d t ih =>
    cases d
    obtain ⟨h₁,h₂⟩ := weak_step hk hg ih.1 (hd t)
    constructor
    · change K*(V (s t) + -(mass p g (walk p g P K V (s t))*P)) ≤ 𝟙
      rw [mass_recurrence]
      exact h₂
    · intro v hv
      change v ∈ CNNA.PaperEActivation.fresh p g P K (V (s t)) (walk p g P K V t) ::
        shift p g (walk p g P K V t) at hv
      rcases List.mem_cons.mp hv with e|e
      · rw [e,CNNA.PaperEActivation.fresh,lamp_fresh]
        exact fraction_strict h₁
      · exact shifted_dark_fraction p g _ (walk_packed p g P K V t) ih.2 v e

theorem weak_captured (hc : Captures p c q n W z i a) (hq : ceiling q < P)
    (hk : 𝟘 ≤ K) (hg : K*P ≤ 𝟙) (t r : TreeN) :
    ∀ x ∈ (snapshot p c g W K q n z t r).used i, lamp p g x < 𝟙 := by
  obtain ⟨hz,hi⟩ := drive_window hc
  rw [snapshot,realization]
  apply (weak_tape g p _ hk hg hz _ t).2
  intro j
  have h := TreeR.add_le_add_right (-(Y p c W (launchAt p c q n z) i j)) (hi j).2
  rw [add_right_comm,add_neg_cancel,zero_add] at h
  exact TreeR.lt_of_le_of_lt h hq

theorem weak_settings (hh : Native p c U U T R) (hq : ceiling q < P)
    (hk : 𝟘 ≤ K) (hg : K*P ≤ 𝟙) (n m d t r : TreeN) :
    let j := m+d
    let V := recordStep p c T (Z j) (-Z j)
    let off := fun z => ∀ i, ∀ x ∈ (snapshot p c g V K q n z t r).used i, lamp p g x < 𝟙
    off 𝟘 ∧ off (-Z d) := by
  obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q n m d
  constructor
  · intro i
    cases i
    · exact weak_captured g ha hq hk hg t r
    · exact weak_captured g hb hq hk hg t r
  · intro i
    cases i
    · exact weak_captured g hc hq hk hg t r
    · exact weak_captured g hd hq hk hg t r

end CNNA.PaperETracking
