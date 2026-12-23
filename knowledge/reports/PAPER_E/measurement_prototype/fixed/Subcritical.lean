import TrackingBench
import DotUnitGain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
namespace CNNA.PaperETracking

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion

def gap (z : F) : F := (𝟙 + -z)*(𝟙 + -z)

theorem gap_pos {z : F} (hz : z < 𝟙) : 𝟘 < gap z := by
  have ht := TreeR.add_lt_add_right (-z) hz
  rw [add_neg_cancel] at ht
  exact TreeR.mul_pos ht ht

private theorem clamp_cap {x z : F} (hx : x ≤ z) (hz : 𝟘 ≤ z) : response x ≤ z := by
  apply TreeR.le_of_not_lt
  intro h
  obtain ⟨q,hq,hl⟩ := TreeR.exists_rat_between h
  have h0 := TreeR.lt_of_le_of_lt hz hq
  rw [← ofQ_zero] at h0
  exact TreeR.not_lt_of_le (Scalar.clampR_le_of TOField.zero_le_one
    (TOField.le_of_lt (TreeR.lt_of_ofQ_lt h0)) (TreeR.le_trans hx (TreeR.le_of_lt hq))) hl

theorem under_cap {x z : F} (hx : x ≤ z) (hz : 𝟘 ≤ z) (hu : z ≤ 𝟙) :
    fraction x + gap z ≤ 𝟙 := by
  have hl := TreeR.add_le_add_right (-z) hu
  rw [add_neg_cancel] at hl
  have hm : 𝟙 + -z ≤ reserve x := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg (clamp_cap hx hz))
  have hs := TreeR.mul_le_mul_of_nonneg_left hl hm
  rw [mul_comm _ (reserve x)] at hs
  have ht := TreeR.add_le_add_left (fraction x)
    (TreeR.le_trans hs (TreeR.mul_le_mul_of_nonneg_left (reserve_lo x) hm))
  rwa [fraction_complement] at ht

variable (p : N) (g : FFLateralSite)

private theorem shifted_bound {b : F} {xs : List (H p)} (hl : liveTape p g xs)
    (hx : ∀ v ∈ xs, lamp p g v + b ≤ 𝟙) :
    ∀ v ∈ shift p g xs, lamp p g v + b ≤ 𝟙 := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  have hs : ∀ y ∈ xs, Span p g True y := by
    clear hx hw hv
    induction xs with
    | nil => intro y hy; cases hy
    | cons x xs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · rw [e]; exact hl.1
      · exact ih hl.2 y e
  rw [roll_lamp p g (hs w hw)]
  exact hx w hw

theorem tape_gap {K D : F} (Y : TreeN → F)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*price)
    (hd : 𝟘 ≤ D) (hp : D ≤ price) (hu : K*D ≤ 𝟙)
    (h0 : Y o = 𝟘)
    (hinc : ∀ t, Y t ≤ Y (s t) ∧ Y (s t) ≤ Y t + D) (t : TreeN) :
    ∀ v ∈ walk p g price K Y t, lamp p g v + gap (K*D) ≤ 𝟙 := by
  induction t with
  | nil => intro v hv; cases hv
  | cons d t ih =>
    cases d
    intro v hv
    change v ∈ fresh p g price K (Y (s t)) (walk p g price K Y t) ::
      shift p g (walk p g price K Y t) at hv
    rcases List.mem_cons.mp hv with e|e
    · have h := (tracking p g hk (TreeR.le_of_lt price_pos) hg Y
        (by rw [h0]; exact TreeR.le_refl _) (by rw [h0]; exact TreeR.le_of_lt price_pos)
        (fun j => (hinc j).1)
        (fun j => TreeR.le_trans (hinc j).2 (TreeR.add_le_add_left _ hp)) t).2
      let m := mass p g (walk p g price K Y t)
      change Y t ≤ m*price + price at h
      have hm : m*price + price = (m+𝟙)*price := by rw [right_distrib,one_mul]
      rw [hm] at h
      have hh := TreeR.add_le_add_right (-((m+𝟙)*price))
        (TreeR.le_trans (hinc t).2 (TreeR.add_le_add_right D h))
      rw [add_right_comm ((m+𝟙)*price),add_neg_cancel,zero_add] at hh
      rw [e,fresh,lamp_fresh]
      exact under_cap (TreeR.mul_le_mul_of_nonneg_left hk hh) (prod_nonneg hk hd) hu
    · exact shifted_bound p g (live_walk p g price K Y t) ih v e

theorem gap_excludes {v : H p} {z : F} (hu : z < 𝟙)
    (hv : lamp p g v + gap z ≤ 𝟙) : lamp p g v < 𝟙 := by
  have h := TreeR.add_lt_add_right (lamp p g v) (gap_pos hu)
  rw [zero_add,add_comm (gap z)] at h
  exact TreeR.lt_of_lt_of_le h hv

end CNNA.PaperETracking
