import GridCoupled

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

def shifted (n k j : TreeN) := (R (shift n j) weight k).1
def shiftedSum (n k : TreeN) := total (fun j => num (shifted n k j)) n
def offset (n k : TreeN) := acc false ideal k + ofQ quarterQ*mesh n
def marginal (i : Bool) (n k : TreeN) := average n (pairedHit i n k)
def locked (n k : TreeN) := average n (fun j => pairedHit false n k j * pairedHit true n k j)
def shuffled (n k : TreeN) :=
  average n (fun j => average n (fun l => pairedHit false n k j * pairedHit true n k l))

theorem shifted_cells {n : TreeN} (k : TreeN) :
    Reads n (offset n k) (mesh n) (shifted n k) := by
  intro j hj
  obtain ⟨hl,hu⟩ := shift_range hj
  have g : ofQ (shift n j) < 𝟙 := by rw [← ofQ_one]; exact ofQ_lt_ofQ hu
  have h : boundedWord weight := port_word false
  have a := (run_bounds _ _ ⟨TOField.le_of_lt hl,TOField.le_of_lt hu⟩ h k).1
  apply of_spec (r := eval (R (shift n j) weight k).2)
  refine ⟨?_,a,strict_run _ _ g (fun t => (h t).2) k⟩
  rw [mul_one,offset,ideal_history]
  change ofQ (cn (R (shift n j) weight k).1) + _ =
    eval (weightPrefix weight k) + ofQ quarterQ*mesh n + num j*mesh n
  rw [run_ledger,shift,ofQ_mul,ofQ_add,right_distrib,add_comm (ofQ (cn j)*_),
    add_comm (_+_) (eval _),add_assoc]
  rfl

theorem shifted_hermite {n : TreeN} (hn : Lt o n) (k : TreeN) :
    shiftedSum n k ≤ num n*offset n k ∧ num n*offset n k < shiftedSum n k + 𝟙 :=
  hermite hn (mesh_law hn).1 (mesh_law hn).2 (shifted_cells k)

theorem shifted_step (n k : TreeN) :
    shiftedSum n (s k) = shiftedSum n k + total (pairedHit false n k) n := by
  have g : (fun j => num (shifted n (s k) j)) =
      (fun j => num (shifted n k j) + pairedHit false n k j) := by
    funext j
    exact TreeR.natR_add _ _
  unfold shiftedSum
  rw [g,total_add]

theorem shifted_block {n : TreeN} (hn : Lt o n) (k : TreeN) :
    marginal false n k < deposit false (turn ideal k)+mesh n ∧
    deposit false (turn ideal k) < marginal false n k+mesh n := by
  obtain ⟨a,b⟩ := shifted_hermite hn k
  obtain ⟨c,d⟩ := shifted_hermite hn (s k)
  have e : offset n (s k) = offset n k + deposit false (turn ideal k) :=
    add_right_comm _ _ _
  rw [e,left_distrib,shifted_step] at c d
  have p := TreeR.lt_of_le_of_lt c (TreeR.add_lt_add_right _ b)
  rw [add_assoc,add_comm 𝟙 (num n*deposit false (turn ideal k))] at p
  have q := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right _ a) d
  rw [add_assoc] at q
  obtain ⟨hp,he⟩ := mesh_law hn
  have g := TreeR.mul_lt_mul_of_pos_left hp (cancel_added p)
  have h := TreeR.mul_lt_mul_of_pos_left hp (cancel_added q)
  rw [mul_comm] at he
  rw [left_distrib,mul_one,← mul_assoc,he,one_mul] at g h
  exact ⟨g,h⟩

theorem finite_congr {f g : TreeN → F} (n : TreeN)
    (h : ∀ j, Lt j n → f j = g j) : total f n = total g n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change total f n + f n = total g n + g n
    rw [ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n))),
      h n (TreeN.lt_succ_self n)]

theorem pair_statistics {n : TreeN} (hn : Lt o n) (k : TreeN) :
    marginal false n k + marginal true n k = 𝟙 ∧ locked n k = 𝟘 ∧
    shuffled n k = marginal false n k * marginal true n k := by
  constructor
  · have g := finite_congr (f := fun j => pairedHit false n k j + pairedHit true n k j)
      (g := fun _ => 𝟙) n (fun j hj => by
        rcases paired_exclusive hj k with h|h
        · rw [h.1,h.2,add_zero]
        · rw [h.1,h.2,zero_add])
    rw [total_add,total_const,mul_one] at g
    rw [marginal,marginal,average,average,← left_distrib,g,mul_comm,(mesh_law hn).2]
  constructor
  · have g := finite_congr (f := fun j => pairedHit false n k j * pairedHit true n k j)
      (g := fun _ => 𝟘) n (fun j hj => by
        rcases paired_exclusive hj k with h|h
        · rw [h.2,mul_zero]
        · rw [h.1,zero_mul])
    rw [locked,average,g,total_const,mul_zero,mul_zero]
  · have g : (fun j => average n (fun l => pairedHit false n k j * pairedHit true n k l)) =
        (fun j => marginal true n k * pairedHit false n k j) := by
      funext j
      rw [average_scale,mul_comm]
      rfl
    rw [shuffled,g,average_scale,mul_comm]
    rfl

theorem reverse_block {x y a b e : F} (h : x+y = a+b) (g : x < a+e) : b < y+e := by
  have q := TreeR.add_lt_add_right y g
  rw [h,add_assoc,add_comm e y] at q
  exact cancel_added q

theorem paired_marginal (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    marginal i n k < deposit i (turn ideal k)+mesh n ∧
    deposit i (turn ideal k) < marginal i n k+mesh n := by
  cases i
  · exact shifted_block hn k
  · have h := (pair_statistics hn k).1.trans
      ((sum_deposit ideal k).trans ideal_unit).symm
    exact ⟨reverse_block h.symm (shifted_block hn k).2,reverse_block h (shifted_block hn k).1⟩

theorem marginal_range (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    𝟘 ≤ marginal i n k ∧ marginal i n k ≤ 𝟙 := by
  have g : Bdd (pairedHit i n k) := by
    intro j
    let t := qadd (R (seed i n j) (feed i) k).2 (feed i k)
    unfold pairedHit pulse countStep
    letI := decideGEOne t
    by_cases h : 𝟙 ≤ eval t
    · rw [ite_eq_left h]
      change 𝟘 ≤ num u ∧ num u ≤ 𝟙
      rw [TreeR.natR_one]
      exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩
    · rw [ite_eq_right h]
      exact ⟨TreeR.le_refl 𝟘,TreeR.le_of_lt TreeR.zero_lt_one⟩
  obtain ⟨hl,hu⟩ := total_bounds g n
  obtain ⟨hp,he⟩ := mesh_law hn
  have m := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hu
  rw [mul_comm (mesh n) (num n),he] at m
  exact ⟨r84C_mul_nonneg (TreeR.le_of_lt hp) hl,m⟩

end CNNA.PaperEGrid
