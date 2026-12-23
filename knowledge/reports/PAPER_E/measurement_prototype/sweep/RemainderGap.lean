import UniformSweep
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
open CNNA.PaperEBarrier CNNA.DotWindowCounting
namespace CNNA.PaperEEmpty
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Lt" => TreeN.PathLT
local notation "Y" => CNNA.PaperEActivation.drive
variable {p : N} {c : Site} {g : FFLateralSite} {W : H p → H p}
  {a b k n B h m : TreeN} {K δ : F} {z : TreeZ} {i : Bool}

open CNNA.PaperECalibration CNNA.PaperESweep
theorem offset_push {j : TreeN} {X A A' η v : F} {l : TreeN}
    (hk : 𝟘 ≤ K) (hr : Above 𝟙 K (X + -(P*A'))) (hu : X + -(P*A') ≤ P)
    (hx : X = P*(A+num l+v)) (hv : (K+K)*(P*v)+(K+K)*(P*v) < 𝟙)
    (he : η ≤ v) (hy : A+num j ≤ A'+η) : A+num j+v ≤ A' := by
  let d := A + -η
  let f := A' + -(num j)
  have heq : A' = num j + f := by
    unfold f
    rw [add_left_comm,add_neg_cancel,add_zero]
  have hdf : d ≤ f := by
    apply suble.mpr
    unfold f
    rw [add_right_comm]
    have h := TreeR.add_le_add_right (-(num j)) hy
    rwa [add_assoc,add_neg_cancel,add_zero] at h
  have he' : X = P*d + num l*P + P*(v+η) := by
    unfold d
    rw [hx,mul_comm (num l),← left_distrib,← left_distrib,add_right_comm A (-η),
      add_assoc _ (-η),add_left_comm (-η),neg_add_cancel,add_zero]
  have hsmall : K*(P*(v+η))+K*(P*(v+η)) < 𝟙 := by
    have h := TreeR.mul_le_mul_of_nonneg_left hk
      (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) (TreeR.add_le_add_left v he))
    rw [left_distrib P v v,left_distrib K,← right_distrib K K] at h
    exact TreeR.lt_of_le_of_lt (TreeR.add_le_add h h) hv
  have h := TreeR.le_of_not_lt (changed_offset hk heq hr hu he' hsmall hdf)
  unfold d at h
  rw [← left_distrib,add_assoc A,add_left_comm (-η),neg_add_cancel,add_zero] at h
  have ht : A+v ≤ f := TreeR.le_of_not_lt (fun hf =>
    TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left price_pos hf))
  rw [add_right_comm A,add_comm _ (num j)]
  exact TreeR.le_trans (TreeR.add_le_add_left _ ht) (by rw [← heq]; exact TreeR.le_refl _)

def loss (n : TreeN) (ε : F) := num n * (ε+ε)

theorem tolerance (B : TreeN) (δ : F) (hd : 𝟘 < δ) :
    ∃ ε : F, 𝟘 < ε ∧ ε < 𝟙 ∧ loss B ε ≤ δ := by
  have h₀ := ltplus (CNNA.PaperEActivation.nonneg B) (TreeR.zero_lt_one (K:=QStar))
  rw [zero_add] at h₀
  obtain ⟨x,hx⟩ := TreeR.exists_inv_of_apart (Or.inr h₀ : RApart _ 𝟘)
  have hp := c109_pos_of_mul_pos h₀ (by rw [mul_comm,hx]; exact TreeR.zero_lt_one)
  obtain ⟨ε,he,he',he1⟩ := CNNA.PaperECalibration.shrink (TreeR.mul_pos hp hd)
    (TreeR.zero_lt_one (K:=QStar))
  have hl := TreeR.add_lt_add_right ε he
  rw [zero_add] at hl
  refine ⟨ε,he,TreeR.lt_trans hl he1,?_⟩
  have ht := TreeR.mul_lt_mul_of_pos_left h₀ he'
  rw [← mul_assoc,hx,one_mul,right_distrib,one_mul] at ht
  have hf := TreeR.add_le_add_left (loss B ε) (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he))
  rw [add_zero] at hf
  exact TreeR.le_trans hf (TreeR.le_of_lt ht)

theorem loss_mono {l : TreeN} {ε : F} (he : 𝟘 < ε) (hl : L l B) : loss l ε ≤ loss B ε := by
  unfold loss
  rw [mul_comm,mul_comm (num B)]
  exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he)) (cast_le hl)

theorem add_budget {A D A' D' x y e : F}
    (ha : A+x ≤ A'+e) (hb : D+y ≤ D'+e) : A+D+(x+y) ≤ A'+D'+(e+e) := by
  have h := TreeR.add_le_add ha hb
  rwa [add_add_add_comm A,add_add_add_comm A'] at h

theorem gain_budget {A D A' D' A'' D'' x y j l e v : F}
    (ha : A+x+v ≤ A') (hb : D+y ≤ D'+e)
    (h₂ : A'+D'+l ≤ A''+D''+(e+e)) (hj : x+y=j)
    (hv : e+e+(e+e) ≤ v) :
    A+D+(j+l)+e ≤ A''+D'' := by
  have h := TreeR.add_le_add ha hb
  rw [add_right_comm (A+x),add_add_add_comm A,hj] at h
  have h' := TreeR.add_le_add_right l h
  rw [add_right_comm _ v,← add_assoc A',add_right_comm (A'+D'),add_assoc (A+D)] at h'
  have ht := TreeR.le_trans h' (TreeR.add_le_add_right e h₂)
  have hh := TreeR.le_trans (TreeR.add_le_add_left _ hv) ht
  rw [← add_assoc (e+e) e e,add_comm (e+e+e) e,← add_assoc _ e (e+e+e)] at hh
  have h₃ := TreeR.add_le_add_right (-(e+e+e)) hh
  rwa [add_assoc _ (e+e+e),add_neg_cancel,add_zero,add_assoc (A''+D''),add_assoc _ (e+e+e),
    add_neg_cancel,add_zero] at h₃

end CNNA.PaperEEmpty
