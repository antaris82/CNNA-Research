import GridMargins

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag
namespace CNNA.PaperEGrid

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
set_option maxHeartbeats 600000

local notation "R" => CNNA.PaperFNativeBinary.run

/-- Shift the grid by one quarter cell. Even grid sizes can then never put
a seed at 1/2, and the endpoints zero and one are avoided as well. -/
def shift (n j : TreeN) := (cn j + quarterQ) * inv (cn n)

def seed (i : Bool) (n j : TreeN) := if i then 𝟙 + -shift n j else shift n j

def pairedHit (i : Bool) (n k j : TreeN) : F := num (pulse i (seed i n j) k)

theorem shift_range {n j : TreeN} (hj : Lt j n) : 𝟘 < shift n j ∧ shift n j < 𝟙 := by
  have hn : 𝟘 < cn n := TOField.natCast_lt (TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj)
  have p := TOField.inv_pos hn
  have a : 𝟘 ≤ cn j := TOField.natCast_le (TreeN.zero_le j)
  have b : cn (s j) ≤ cn n := TOField.natCast_le (TreeN.succ_le_of_lt hj)
  rw [← TreeN.add_one,natCast_add,natCast_one,add_comm] at b
  have c := TOField.add_le_add_right quarterQ a
  rw [zero_add] at c
  have d := TOField.lt_of_lt_of_le (TOField.add_lt_add_right (cn j) quarter_lt_one) b
  have e := TOField.mul_lt_mul_of_pos_right p d
  rw [add_comm quarterQ,TField.mul_inv_cancel' (TOField.ne_of_lt hn).symm] at e
  exact ⟨TOField.mul_pos (TOField.lt_of_lt_of_le quarter_pos c) p,e⟩

theorem shift_cut {n : TreeN} (hn : Lt o n) (j r m : TreeN) :
    shift n j + cn r * halfQ ≠ cn m := by
  intro h
  have p : 𝟘 < cn n := TOField.natCast_lt hn
  have e := congrArg (fun x => cn n*x) h
  change cn n*(shift n j + cn r*halfQ) = cn n*cn m at e
  rw [left_distrib,shift,mul_left_comm,TField.mul_inv_cancel' (TOField.ne_of_lt p).symm,
    mul_one,← mul_assoc,← natCast_mul,← natCast_mul] at e
  have d := congrArg (fun x : QStar => x+x) e
  change cn j + quarterQ + cn (n*r)*halfQ + (cn j + quarterQ + cn (n*r)*halfQ) =
      cn (n*m) + cn (n*m) at d
  rw [add_add_add_comm,add_add_add_comm (cn j),quarter_double,← left_distrib,half_double,
    mul_one,add_right_comm,← natCast_add,← natCast_add,← natCast_add] at d
  exact ff_ew_no_count_between _ _ _ ff_ew_half_facts.2.1 ff_ew_half_facts.2.2 d

theorem shift_no_tie {n : TreeN} (hn : Lt o n) (j k : TreeN) :
    eval (qadd (R (shift n j) weight k).2 (weight k)) ≠ 𝟙 := by
  intro h
  let a := shift n j
  let m := (R a weight k).1 + u
  have g : ofQ a + eval (weightPrefix weight (s k)) = ofQ (cn m) := by
    have e := congrArg (fun x : F => x + eval (weight k)) (run_ledger a weight k)
    change ofQ (cn (R a weight k).1) + eval (R a weight k).2 + eval (weight k) =
        ofQ a + eval (weightPrefix weight k) + eval (weight k) at e
    rw [add_assoc,add_assoc,← eval_add,← eval_add,show
      eval (qadd (R a weight k).2 (weight k)) = 𝟙 from h,
      ← ofQ_one,← ofQ_add,← natCast_one,← natCast_add] at e
    exact e.symm
  have e := congrArg (fun x : F => x + -ofQ (cn m)) g
  rw [add_neg_cancel] at e
  change ofQ a + (ofQ (weightPrefix weight (s k)).1 +
    ofQ (weightPrefix weight (s k)).2*r162SqrtSevenReal) + -ofQ (cn m) = 𝟘 at e
  rw [← add_assoc,← ofQ_add,add_right_comm,← ofQ_neg,← ofQ_add] at e
  have q := congrArg (fun x : QStar => x+cn m) (eval_injective_zero _ _ e).1
  rw [add_assoc,neg_add_cancel,add_zero,zero_add,prefix_first] at q
  exact shift_cut hn j (s k) m q

theorem residues_coupled {n j : TreeN} (hj : Lt j n) (k : TreeN) :
    eval (R (seed false n j) weight k).2 + eval (R (seed true n j) counterWeight k).2 = 𝟙 := by
  induction k with
  | nil =>
    change eval (qconst (shift n j)) + eval (qconst (𝟙+ -shift n j)) = 𝟙
    rw [eval_const,eval_const,← ofQ_add,add_left_comm,add_neg_cancel,add_zero,ofQ_one]
  | cons d k ih =>
    cases d
    exact parallel_residue _ _ _ _ ih (show eval (weight k) + eval (counterWeight k) = 𝟙 by
      rw [← eval_add,weights_complement,eval_const,ofQ_one])
      (shift_no_tie (TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj) j k)

theorem paired_exclusive {n j : TreeN} (hj : Lt j n) (k : TreeN) :
    (pairedHit false n k j = 𝟙 ∧ pairedHit true n k j = 𝟘) ∨
    (pairedHit false n k j = 𝟘 ∧ pairedHit true n k j = 𝟙) := by
  have h := parallel_exactly_one _ _ _ _ (residues_coupled hj k)
    (show eval (weight k) + eval (counterWeight k) = 𝟙 by
      rw [← eval_add,weights_complement,eval_const,ofQ_one])
    (shift_no_tie (TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj) j k)
  change (pulse false (seed false n j) k = u ∧ pulse true (seed true n j) k = o) ∨
    (pulse false (seed false n j) k = o ∧ pulse true (seed true n j) k = u) at h
  rcases h with a|a
  · left
    rw [pairedHit,pairedHit,a.1,a.2,TreeR.natR_one]
    exact ⟨rfl,rfl⟩
  · right
    rw [pairedHit,pairedHit,a.1,a.2,TreeR.natR_one]
    exact ⟨rfl,rfl⟩

end CNNA.PaperEGrid
