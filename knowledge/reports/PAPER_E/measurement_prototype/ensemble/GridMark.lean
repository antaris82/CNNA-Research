import GridRun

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

/-- Count emitted at the native decision, on the same initial grid point
at all times. No renewed draws. -/
def hit (w : TreeN → Quad) (n k j : TreeN) : F :=
  num (countStep (R (preload n j) w k).2 (w k)).1

def average (n : TreeN) (f : TreeN → F) := mesh n*total f n
def rate (w : TreeN → Quad) (n k : TreeN) := average n (hit w n k)

theorem binary (w : TreeN → Quad) (n k j : TreeN) :
    hit w n k j = 𝟘 ∨ hit w n k j = 𝟙 := by
  let t := qadd (R (preload n j) w k).2 (w k)
  unfold hit countStep
  letI := decideGEOne t
  by_cases h : 𝟙 ≤ eval t
  · rw [ite_eq_left h]
    exact Or.inr TreeR.natR_one
  · rw [ite_eq_right h]
    exact Or.inl rfl

theorem hit_range (w : TreeN → Quad) (n k : TreeN) : Bdd (hit w n k) := by
  intro j
  rcases binary w n k j with h|h
  · rw [h]
    exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
  · rw [h]
    exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩

theorem rate_range (w : TreeN → Quad) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    𝟘 ≤ rate w n k ∧ rate w n k ≤ 𝟙 := by
  obtain ⟨hl,hu⟩ := total_bounds (hit_range w n k) n
  obtain ⟨hp,he⟩ := mesh_law hn
  have g := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hu
  rw [mul_comm (mesh n) (num n),he] at g
  exact ⟨r84C_mul_nonneg (TreeR.le_of_lt hp) hl,g⟩

theorem cum_step (w : TreeN → Quad) (n k : TreeN) :
    cum w n (s k) = cum w n k + total (hit w n k) n := by
  have g : (fun j => num (counts w n (s k) j)) =
      (fun j => num (counts w n k j) + hit w n k j) := by
    funext j
    exact TreeR.natR_add _ _
  unfold cum
  rw [g,total_add]

theorem cancel_added {x y z : F} (h : x+y < x+z) : y < z := by
  have g := TreeR.add_lt_add_right (-x) h
  rwa [add_right_comm,add_neg_cancel,zero_add,add_right_comm,add_neg_cancel,zero_add] at g

theorem one_block (w : TreeN → Quad) (hw : boundedWord w) {n : TreeN}
    (hn : Lt o n) (k : TreeN) :
    rate w n k < eval (w k)+mesh n ∧ eval (w k) < rate w n k+mesh n := by
  obtain ⟨a,b⟩ := cumulative w hw hn k
  obtain ⟨c,d⟩ := cumulative w hw hn (s k)
  have e : eval (weightPrefix w (s k)) = eval (weightPrefix w k) + eval (w k) :=
    eval_add _ _
  rw [e,left_distrib,cum_step] at c d
  have p := TreeR.lt_of_le_of_lt c (TreeR.add_lt_add_right _ b)
  rw [add_assoc,add_comm 𝟙 (num n*eval (w k))] at p
  have q := TreeR.lt_of_le_of_lt (TreeR.add_le_add_right _ a) d
  rw [add_assoc] at q
  obtain ⟨hp,he⟩ := mesh_law hn
  have g := TreeR.mul_lt_mul_of_pos_left hp (cancel_added p)
  have h := TreeR.mul_lt_mul_of_pos_left hp (cancel_added q)
  rw [mul_comm] at he
  rw [left_distrib,mul_one,← mul_assoc,he,one_mul] at g h
  exact ⟨g,h⟩

theorem total_scale (f : TreeN → F) (x : F) (n : TreeN) :
    total (fun j => x*f j) n = x*total f n := by
  induction n with
  | nil => exact (mul_zero _).symm
  | cons d n ih =>
    cases d
    change total _ n + x*f n = x*(total f n + f n)
    rw [ih,left_distrib]

theorem average_scale (f : TreeN → F) (x : F) (n : TreeN) :
    average n (fun j => x*f j) = x*average n f := by
  rw [average,average,total_scale,mul_left_comm]

/-- Independently sampled seeds, i.e. every ordered pair has the same
multiplicity. This does not claim independence of different blocks. -/
def joint (v w : TreeN → Quad) (n k : TreeN) :=
  average n (fun j => average n (fun l => hit v n k j * hit w n k l))

theorem product (v w : TreeN → Quad) (n k : TreeN) :
    joint v w n k = rate v n k * rate w n k := by
  have g : (fun j => average n (fun l => hit v n k j * hit w n k l)) =
      (fun j => rate w n k * hit v n k j) := by
    funext j
    rw [average_scale,mul_comm]
    rfl
  rw [joint,g,average_scale,mul_comm]
  rfl

theorem port_block (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    rate (feed i) n k < deposit i (turn ideal k)+mesh n ∧
    deposit i (turn ideal k) < rate (feed i) n k+mesh n := by
  rw [calibrated_deposit]
  exact one_block _ (port_word i) hn k

end CNNA.PaperEGrid
