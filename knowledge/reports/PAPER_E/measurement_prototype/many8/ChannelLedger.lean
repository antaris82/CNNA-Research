import GridComparison
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

def mark (p : QStar) (w : Word) (k : TreeN) := num (countStep (R p w k).2 (w k)).1

def res (p : QStar) (w : Word) (k : TreeN) := eval (R p w k).2

def count (p : QStar) (w : Word) (k : TreeN) := num (R p w k).1

def Valid (p : QStar) := 𝟘 ≤ p ∧ p < 𝟙

theorem half_open {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w) (k : TreeN) :
    𝟘 ≤ res p w k ∧ res p w k < 𝟙 := by
    refine ⟨(run_bounds p w ⟨hp.1,TOField.le_of_lt hp.2⟩ hw k).1,?_⟩
    exact strict_run p w (by rw [← ofQ_one];exact ofQ_lt_ofQ hp.2) (fun n => (hw n).2) k

theorem increment (p : QStar) (w : Word) (k : TreeN) :
    count p w (s k) = count p w k + mark p w k := TreeR.natR_add _ _

theorem step (p : QStar) (w : Word) (k : TreeN) :
    mark p w k + res p w (s k) = res p w k + eval (w k) :=
    countStep_ledger (R p w k).2 (w k)

theorem emits (p : QStar) (w : Word) (k : TreeN) :
    mark p w k = 𝟘 ∨ mark p w k = 𝟙 := by
    let t := qadd (R p w k).2 (w k)
    unfold mark countStep
    letI := decideGEOne t
    by_cases h : 𝟙 ≤ eval t
    · rw [ite_eq_left h]
      exact Or.inr TreeR.natR_one
    · rw [ite_eq_right h]
      exact Or.inl rfl

theorem joint_ledger (n : TreeN) (p : TreeN → QStar) (w : TreeN → Word) (k : TreeN) :
    total (fun i => mark (p i) (w i) k) n + total (fun i => res (p i) (w i) (s k)) n =
    total (fun i => res (p i) (w i) k) n + total (fun i => eval (w i k)) n := by
    have e : (fun i => mark (p i) (w i) k + res (p i) (w i) (s k)) =
        (fun i => res (p i) (w i) k + eval (w i k)) := funext (fun i => step _ _ _)
    rw [← total_add,e,total_add]

theorem one_iff (n : TreeN) (p : TreeN → QStar) (w : TreeN → Word) (k : TreeN)
    (h : total (fun i => eval (w i k)) n = 𝟙) :
    total (fun i => mark (p i) (w i) k) n = 𝟙 ↔
    total (fun i => res (p i) (w i) (s k)) n = total (fun i => res (p i) (w i) k) n := by
    have e := joint_ledger n p w k
    rw [h,add_comm _ 𝟙] at e
    constructor
    · intro a
      rw [a] at e
      exact add_left_cancel e
    · intro a
      rw [a] at e
      exact add_right_cancel e

theorem no_dose {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w) {k : TreeN}
    (h : eval (w k) = 𝟘) : mark p w k = 𝟘 ∧ res p w (s k) = res p w k := by
    have a := (half_open hp hw k).2
    have b := step p w k
    rw [h,add_zero] at b
    rcases emits p w k with e|e
    · rw [e,zero_add] at b
      exact ⟨e,b⟩
    · rw [e] at b
      have hh := TreeR.add_le_add_left (𝟙:F) (half_open hp hw (s k)).1
      rw [add_zero,b] at hh
      exact False.elim (TreeR.not_lt_of_le hh a)

end CNNA.PaperEChannels

