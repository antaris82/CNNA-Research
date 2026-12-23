import GridHermite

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

theorem under_one (t : Quad) (h : ¬ (𝟙 ≤ eval t)) : eval t < 𝟙 := by
  let v := qadd t (qconst (-𝟙))
  have e : eval v = eval t + -𝟙 := by
    unfold v
    rw [eval_add,eval_const,ofQ_neg,ofQ_one]
  have z : eval v ≠ 𝟘 := by
    intro g
    apply h
    apply legap.mp
    rw [← e,g]
    exact TreeR.le_refl _
  rcases eval_apart_zero v z with g|g
  · rw [e,sublt,zero_add] at g
    exact g
  · rw [e] at g
    exact False.elim (h (TreeR.le_of_lt (ltgap.mp g)))

theorem strict_step (r a : Quad) (hr : eval r < 𝟙) (ha : eval a ≤ 𝟙) :
    eval (countStep r a).2 < 𝟙 := by
  let t := qadd r a
  unfold countStep
  letI := decideGEOne t
  by_cases h : 𝟙 ≤ eval t
  · rw [ite_eq_left h]
    change eval (qadd t (qconst (-𝟙))) < 𝟙
    rw [eval_add,eval_const,ofQ_neg,ofQ_one,sublt,eval_add]
    exact pluslt hr ha
  · rw [ite_eq_right h]
    exact under_one t h

theorem strict_run (a : QStar) (w : TreeN → Quad)
    (ha : ofQ a < 𝟙) (hw : ∀ k, eval (w k) ≤ 𝟙)
    (k : TreeN) : eval (R a w k).2 < 𝟙 := by
  induction k with
  | nil =>
    change eval (qconst a) < 𝟙
    rwa [eval_const]
  | cons d n ih =>
    cases d
    exact strict_step (R a w n).2 (w n) ih (hw n)

def mesh (n : TreeN) : F := ofQ (inv (cn n))
def preload (n j : TreeN) := cn j * inv (cn n)
def counts (w : TreeN → Quad) (n k j : TreeN) := (R (preload n j) w k).1
def boundedWord (w : TreeN → Quad) := ∀ k, 𝟘 ≤ eval (w k) ∧ eval (w k) ≤ 𝟙

theorem mesh_law {n : TreeN} (hn : Lt o n) : 𝟘 < mesh n ∧ num n*mesh n = 𝟙 := by
  have p : 𝟘 < cn n := TOField.natCast_lt hn
  constructor
  · rw [mesh,← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.inv_pos p)
  · change ofQ (cn n)*ofQ (inv (cn n)) = 𝟙
    rw [← ofQ_mul,TField.mul_inv_cancel' (TOField.ne_of_lt p).symm,ofQ_one]

theorem preload_value (n j : TreeN) : ofQ (preload n j) = num j*mesh n := ofQ_mul _ _

theorem actual_cells (w : TreeN → Quad) (hw : boundedWord w) {n : TreeN}
    (hn : Lt o n) (k : TreeN) :
    Reads n (eval (weightPrefix w k)) (mesh n) (counts w n k) := by
  intro j hj
  obtain ⟨hp,he⟩ := mesh_law hn
  have g := load_range hp he hj
  rw [← preload_value] at g
  have a : 𝟘 ≤ preload n j ∧ preload n j ≤ 𝟙 := by
    rw [← ofQ_zero,← ofQ_one] at g
    exact ⟨TreeR.le_of_ofQ_le g.1,TOField.le_of_lt (TreeR.lt_of_ofQ_lt g.2)⟩
  apply of_spec (r := eval (R (preload n j) w k).2)
  refine ⟨?_,(run_bounds _ _ a hw k).1,strict_run _ _ g.2 (fun t => (hw t).2) k⟩
  rw [mul_one,add_comm (eval (weightPrefix w k)),← preload_value]
  exact run_ledger (preload n j) w k

def cum (w : TreeN → Quad) (n k : TreeN) := total (fun j => num (counts w n k j)) n

theorem cumulative (w : TreeN → Quad) (hw : boundedWord w) {n : TreeN}
    (hn : Lt o n) (k : TreeN) :
    cum w n k ≤ num n*eval (weightPrefix w k) ∧
    num n*eval (weightPrefix w k) < cum w n k + 𝟙 :=
  hermite hn (mesh_law hn).1 (mesh_law hn).2 (actual_cells w hw hn k)

theorem port_word (i : Bool) : boundedWord (feed i) := by
  intro k
  rw [← calibrated_deposit]
  have g := CNNA.PaperEPrototype.bounds i ideal k
  rwa [ideal_unit] at g

theorem port_cumulative (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    cum (feed i) n k ≤ num n*acc i ideal k ∧
    num n*acc i ideal k < cum (feed i) n k + 𝟙 := by
  rw [ideal_history]
  exact cumulative _ (port_word i) hn k

end CNNA.PaperEGrid
