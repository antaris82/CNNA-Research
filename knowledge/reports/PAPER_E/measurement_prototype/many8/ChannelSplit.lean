import ChannelLedger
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

def splitSeed (p : QStar) (n j : TreeN) := (cn j+p) * inv (cn n)
def splitDose (w : Word) (n : TreeN) (k : TreeN) := portion (inv (cn n)) (w k)

theorem split_valid {p : QStar} (hp : Valid p) {n j : TreeN} (hj : Lt j n) :
    Valid (splitSeed p n j) := by
  have hn : 𝟘 < cn n := TOField.natCast_lt (TreeN.lt_of_le_of_lt (TreeN.zero_le j) hj)
  have hi := TOField.inv_pos hn
  have a : 𝟘 ≤ cn j := TOField.natCast_le (TreeN.zero_le j)
  have b : cn (s j) ≤ cn n := TOField.natCast_le (TreeN.succ_le_of_lt hj)
  rw [← TreeN.add_one,natCast_add,natCast_one,add_comm] at b
  have c := TOField.add_le_add_right p a
  rw [zero_add] at c
  have d := TOField.lt_of_lt_of_le (TOField.add_lt_add_right (cn j) hp.2) b
  have e := TOField.mul_lt_mul_of_pos_right hi d
  rw [add_comm p,TField.mul_inv_cancel' (TOField.ne_of_lt hn).symm] at e
  exact ⟨TOField.mul_nonneg (TOField.le_trans hp.1 c) (TOField.le_of_lt hi),e⟩

theorem split_bounded {w : Word} (hw : boundedWord w) {n : TreeN} (hn : Lt o n) :
    boundedWord (splitDose w n) := by
  intro k
  obtain ⟨ha,hb⟩ := mesh_law hn
  have h : (𝟙 : F) ≤ num n := by
    rw [← TreeR.natR_one]
    exact ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt hn))
  have g := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha) h
  rw [mul_one,mul_comm,hb] at g
  have e := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha) (hw k).2
  rw [mul_one] at e
  rw [splitDose,portion_eval]
  exact ⟨r84C_mul_nonneg (TreeR.le_of_lt ha) (hw k).1,TreeR.le_trans e g⟩

theorem prefix_eval (w : Word) (n k : TreeN) :
    eval (weightPrefix (splitDose w n) k) = eval (weightPrefix w k)*mesh n := by
  induction k with
  | nil =>
    change eval (qconst 𝟘) = eval (qconst 𝟘)*_
    rw [eval_const,ofQ_zero,zero_mul]
  | cons d k ih =>
    cases d
    rw [weightPrefix,weightPrefix,eval_add,eval_add,ih,splitDose,portion_eval,right_distrib]
    rw [mul_comm (eval (w _))]
    rfl

theorem count_cell {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w) (k : TreeN) :
    Cell 𝟙 (ofQ p+eval (weightPrefix w k)) (R p w k).1 := by
  apply of_spec (r := res p w k)
  refine ⟨?_,half_open hp hw k⟩
  rw [mul_one]
  exact run_ledger p w k

def sc (p : QStar) (w : Word) (n k j : TreeN) := (R (splitSeed p n j) (splitDose w n) k).1

theorem split_cells {p : QStar} {w : Word} (hp : Valid p) (hw : boundedWord w)
    {n : TreeN} (hn : Lt o n) (k : TreeN) :
    Reads n ((ofQ p + eval (weightPrefix w k))*mesh n) (mesh n) (sc p w n k) := by
  intro j hj
  have h := count_cell (split_valid hp hj) (split_bounded hw hn) k
  rw [prefix_eval,splitSeed,ofQ_mul,ofQ_add,right_distrib,add_assoc,add_comm (ofQ (cn j)*_)] at h
  rw [right_distrib]
  exact h

end CNNA.PaperEChannels
