import Sync12Ordinal
import Long11Faults

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperELagCoding CNNA.PaperELag CNNA.PaperELag.Long
open CNNA.PaperFOutletLimit
namespace CNNA.PaperESync

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN → F)
local notation "Word" => TreeN → Bool
local notation "Lt" => TreeN.PathLT

variable (p : N) (h : Word)

theorem by_rank (k l : TreeN) {endTime : TreeN} (ht : Lt (s (k+l)) (prior h endTime)) :
    found p h ideal false (s (k+l)) ∧ found p h ideal true (s k) ↔ event l k = 𝟙 := by
  obtain ⟨ta,_,ha⟩ := accepted_before h ht
  have kb : Lt (s k) (prior h endTime) :=
    TreeN.lt_of_le_of_lt (TreeN.PathLE.succ_le _ _ (TreeN.le_add k l)) ht
  obtain ⟨tb,_,hb⟩ := accepted_before h kb
  rw [found_iff p h _ _ ⟨ta,ha⟩,found_iff p h _ _ ⟨tb,hb⟩,event_iff p]

def Captured (a : Bool) (x bad : Word) :=
  ∀ k, bad k = false → (x k = true ↔ found p h ideal a (s k))

def clean (a : Bool) (k : TreeN) := decide (pulse (feed a) k = u)

theorem witnessed (a : Bool) (hu : Unbounded h) (e : Word) :
    Captured p h a (clean a) e := by
  intro k _
  rw [clean,decide_eq_true_iff,ordinal_pulse p h a _ (available h hu _)]

theorem bit_at {a : Bool} (k : TreeN) {b : Bool} (he : b=true ↔ pulse (feed a) k = u) :
    bit b = num (pulse (feed a) k) := by
  have cases0 : pulse (feed a) k = u ∨ pulse (feed a) k = o := by
    cases a
    · rcases pulse_pair apparatus.out k with t | t
      · exact Or.inl t.1
      · exact Or.inr t.1
    · rcases pulse_pair apparatus.out k with t | t
      · exact Or.inr t.2
      · exact Or.inl t.2
  rcases cases0 with t|t
  · rw [he.mpr t,bit_one,t,TreeR.natR_one]
  · have nz : o ≠ u := fun h => nomatch h
    have hh := Bool.eq_false_iff.mpr (fun x => nz (t.symm.trans (he.mp x)))
    rw [hh,bit_zero,t]
    rfl

def Ratio (a b : Word) (l : TreeN) (w : F) :=
  LimitRatio (average (flag (observed a b l)))
    (fun n => average (flag b) n * average (fun i => flag a (i+l)) n) w

theorem transmits (hu : Unbounded h) {a b e : Word} (hz : Mean (flag e) 𝟘)
    (ha : Captured p h false a e) (hb : Captured p h true b e)
    {l : TreeN} {v : F} (hv : Mean (event l) v) :
    Ratio a b l (ratio v) := by
  refine sparse_ratio hz ?_ ?_ hv
  · intro k hk
    exact bit_at (a:=false) k ((ha k hk).trans (ordinal_pulse p h false k (available h hu _)))
  · intro k hk
    exact bit_at (a:=true) k ((hb k hk).trans (ordinal_pulse p h true k (available h hu _)))

theorem returns (hu : Unbounded h) {a b e : Word} (hz : Mean (flag e) 𝟘)
    (ha : Captured p h false a e) (hb : Captured p h true b e) :
    Ratio a b lag100 (ratio C100) ∧ Ratio a b lag752 (ratio C752) :=
  ⟨transmits p h hu hz ha hb mean100,transmits p h hu hz ha hb mean752⟩

theorem realized (hu : Unbounded h) :
    ∃ a b, Captured p h false a (fun _ => false) ∧ Captured p h true b (fun _ => false) ∧
      Ratio a b lag100 (ratio C100) ∧ Ratio a b lag752 (ratio C752) := by
  have ha := witnessed p h false hu (fun _ => false)
  have hb := witnessed p h true hu (fun _ => false)
  exact ⟨_,_,ha,hb,returns p h hu (e:=fun _ => false) (Mean.const 𝟘) ha hb⟩

end CNNA.PaperESync
