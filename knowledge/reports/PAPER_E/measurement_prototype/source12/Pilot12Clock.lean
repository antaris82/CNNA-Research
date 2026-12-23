import Pilot12Failure
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
namespace CNNA.PaperEPilot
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
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

open CNNA.PaperEActivation (depth shift)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock CNNA.NullScreen CNNA.PaperESpace

variable (q : C) (n : TreeN)

def event (t : TreeN) := freshLamp g (system m g K q n t).1 (system m g K q n (s t)).1

theorem frozen (t : TreeN) : (system m g K q n (n+t)).1.free = [] := by
  induction t with
  | nil =>
    change (system m g K q n (n+o)).1.free = []
    rw [TreeN.add_zero,independent m g K q (TreeN.le_refl n)]
    have h := remains g (blade p) (bias p) K p (startPort p) n o
    rw [TreeN.add_zero] at h
    exact h
  | cons j t ih =>
    cases j
    change (system m g K q n (n+s t)).1.free = []
    rw [TreeN.add_succ]
    change (tick m g K (system m g K q n (n+t))).1.free = []
    rw [tick,ih]
    exact ih

theorem event_iff (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    event m g K q n t ↔ lt t n ∧ cut t = true := by
  rcases TreeN.le_or_lt n t with h|h
  · have hh := TreeN.not_lt_of_le h
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le h
    exact ⟨fun e => False.elim (e.1 (frozen m g K q n j)),fun e => False.elim (hh e.1)⟩
  have hr : (system m g K q n t).1.free ≠ [] := by
    rw [independent m g K q (TreeN.le_of_lt h),supply,free_iff]
    exact TreeN.succ_le_of_lt h
  exact ⟨fun e => ⟨h,(iff_cut m g K q n hk h).mp e.2⟩,
    fun e => ⟨hr,(iff_cut m g K q n hk h).mpr e.2⟩⟩

def age (x : Coupled p) := depth p x.1.past

theorem depth_read {k : TreeN} (ht : L k n) : age (system m g K q n k) = k := by
  rw [age,independent m g K q ht]
  have hm (xs : List (H p)) : depth p (shift p g xs) = depth p xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih => exact congrArg s ih
  induction k with
  | nil => rfl
  | cons d t ih =>
    cases d
    have h := TreeN.lt_of_succ_le ht
    have hj := ih (TreeN.le_of_lt h)
    have hh := (free_iff (p:=p) g (blade p) (bias p) K (startPort p) n t).mpr ht
    change depth p (fire g (blade p) (bias p) K (watch p g (blade p) (bias p) K (startPort p) n t)).past = s t
    rw [fire]
    split
    · contradiction
    exact congrArg s ((hm _).trans hj)

def stamp (Λ : Lorentz) (z : R175Coordinates) (x : F) (t : TreeN) :=
  frame Λ z (line x (num (age (system m g K q n (s t)))))

theorem duration {i j d : TreeN} (hi : event m g K q n i) (hj : event m g K q n j)
    (hj' : j = i+d) (hk : ofQ (gain n) ≤ K)
    (Λ : Lorentz) (z : R175Coordinates) (x : F)
    (f : TreeN → F) (hf : ∀ a b, f (a+b) = f a+f b) :
    let Z := stamp m g K q n Λ z x
    interval (Z i) (Z j) = num d*num d ∧
    f u * (metric (delta z (Z j)) (Λ.run unitTime) + -metric (delta z (Z i)) (Λ.run unitTime)) = f d := by
  have a := depth_read m g K q n (TreeN.succ_le_of_lt (((event_iff m g K q n hk i).mp hi).1))
  have b := depth_read m g K q n (TreeN.succ_le_of_lt (((event_iff m g K q n hk j).mp hj).1))
  have e : s j = s i + d := by rw [hj',TreeN.succ_add]
  dsimp only [stamp]
  constructor
  · rw [covariance,CNNA.PaperESpace.axial,add_neg_cancel,neg_zero,add_zero,a,b,e,natR_add,
        add_comm _ (num d),add_assoc,add_neg_cancel,add_zero]
  · rw [CNNA.PaperESpace.frame,CNNA.PaperESpace.frame,remove_origin,remove_origin,
      observer,observer,one_factor f hf d,units,a,b]
    change f u * (num (s j) + -num (s i)) = _
    rw [e,natR_add,add_comm _ (num d),add_assoc,add_neg_cancel,add_zero]

theorem intervals (hk : ofQ (gain n) ≤ K) {i j : TreeN}
    (hi : event m g K q n i) (hj : event m g K q n j)
    (hh : prior cut j = s (prior cut i)) :
    j = s (s (s (s i))) ∨ j = s (s (s (s (s i)))) :=
  spacing (k:=prior cut i) ⟨((event_iff m g K q n hk i).mp hi).2,rfl⟩
    ⟨((event_iff m g K q n hk j).mp hj).2,hh⟩

end CNNA.PaperEPilot
