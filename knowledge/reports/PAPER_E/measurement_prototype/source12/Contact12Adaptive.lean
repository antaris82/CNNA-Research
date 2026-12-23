import Contact12Live
import Rot12Lock
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

variable (q : C) (b : TreeN → Bool) (n : TreeN)

theorem resolved (hc : 𝟙 ≤ K*capacity q) {k : TreeN} (hk : lt k n) :
    let x := cycle m g K q b n k
    let z := cycle m g K q b n (s k)
    responseAt (c:=c) g K x = (if b k then 𝟙 else 𝟘) ∧
    tape p c z o = (if b k then turn q (prior b k) else (𝟘,𝟘)) ∧
    E p z = E p x ∧ ∀ j, tape p c z (s j) = tape p c x j := by
  have iv := inv m g K q b n hc (TreeN.le_of_lt hk)
  have hi := now m g K q b n iv hk
  have hh := typed g K _ _ _ (by rwa [capacity_same]) hi
  refine ⟨hh,?_⟩
  rw [next]
  cases he : b k
  · rw [he] at hh hi
    rw [held m g K _ hh]
    refine ⟨(hold_fresh p c _).trans hi,?_,hold_kept p c _⟩
    rw [← omegaHaarCompletion_pair_self,hold_pair,omegaHaarCompletion_pair_self]
  · rw [he] at hh hi
    rw [chosen m g K _ hh]
    refine ⟨(CNNA.PaperESource.advance m _ _ iv.1 hi).2,?_,kept m _⟩
    rw [← omegaHaarCompletion_pair_self,step_pair,omegaHaarCompletion_pair_self]

def tick (x : Monitor p (H p)) :=
  match x.free with
  | [] => x
  | v::vs =>
    let w := contact p g K (sense p c x.data) v
    Monitor.mk (select m x.data (lamp p g w)) (w::CNNA.PaperEActivation.shift p g x.past) vs

def live (x : H p) (h : TreeN) := travel (tick m g K) ⟨x,[],load p g h⟩

theorem equivalent (x : H p) (h t : TreeN) (ht : L t h) :
    live m g K x h t = watch p g (advance m g K) (sense p c) K x h t := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    cases j
    change L (s t) h at ht
    change tick m g K (live m g K x h t) =
      fire g (advance m g K) (sense p c) K (watch p g (advance m g K) (sense p c) K x h t)
    rw [ih (TreeN.le_trans (TreeN.le_succ _) ht)]
    obtain ⟨r,hr⟩ := TreeN.exists_of_le ht
    rw [TreeN.succ_add,← TreeN.add_succ] at hr
    rw [hr,tick,fire,remains]
    rfl

def actual := live m g K (seed m q b n) n

theorem data {t : TreeN} (ht : L t n) :
    (actual m g K q b n t).data = cycle m g K q b n t := by
  rw [actual,equivalent m g K _ _ _ ht,unaltered]
  rfl

theorem record (hc : 𝟙 ≤ K*capacity q) {k a : TreeN} (ht : L (s k + a) n) :
    atAge p g (actual m g K q b n (s k+a)).past a = if b k then R p g (s a) else V p g := by
  have hk := TreeN.lt_of_succ_le (TreeN.le_trans (TreeN.le_add_right (s k) a) ht)
  have hi := now m g K q b n (inv m g K q b n hc (TreeN.le_of_lt hk)) hk
  rw [actual,equivalent m g K _ _ _ ht]
  cases he : b k
  · rw [he] at hi
    refine dark g (advance m g K) (sense p c) K p (seed m q b n) ht ?_
    change K * capacity (inlet p c (cycle m g K q b n k) o) ≤ 𝟘
    rw [hi]
    change K * (c109Half*(𝟘*𝟘+𝟘*𝟘)) ≤ 𝟘
    rw [zero_mul,zero_add,mul_zero,mul_zero]
    exact TreeR.le_refl _
  · rw [he] at hi
    refine bright g (advance m g K) (sense p c) K p (seed m q b n) ht ?_
    change 𝟙 ≤ K*capacity (inlet p c (cycle m g K q b n k) o)
    rw [hi]
    let v := turn q (prior b k)
    change 𝟙 ≤ K*(c109Half*((-v.1)*(-v.1)+(-v.2)*(-v.2)))
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
    change 𝟙 ≤ K*capacity (turn q (prior b k))
    rwa [capacity_same]

end CNNA.PaperETrigger.Live
