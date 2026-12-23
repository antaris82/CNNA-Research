import GridMark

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

theorem product_gap {a b c d e : F} (he : 𝟘 < e)
    (hb : 𝟘 ≤ b ∧ b ≤ 𝟙) (hc : 𝟘 ≤ c ∧ c ≤ 𝟙)
    (ha : a < c+e) (hd : b < d+e) :
    a*b ≤ c*d + (e+e) := by
  have x := TreeR.mul_le_mul_of_nonneg_left hb.1 (TreeR.le_of_lt ha)
  have y := TreeR.mul_le_mul_of_nonneg_left hc.1 (TreeR.le_of_lt hd)
  have p := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt he) hb.2
  have q := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt he) hc.2
  rw [mul_one,mul_comm] at p q
  rw [left_distrib,mul_comm b a,mul_comm b c] at x
  rw [left_distrib] at y
  rw [← add_assoc]
  exact TreeR.le_trans x (TreeR.add_le_add (TreeR.le_trans y (TreeR.add_le_add
    (TreeR.le_refl _) q)) p)

theorem joint_approx (v w : TreeN → Quad) (hv : boundedWord v) (hw : boundedWord w)
    {n : TreeN} (hn : Lt o n) (k : TreeN) :
    joint v w n k ≤ eval (v k)*eval (w k)+(mesh n+mesh n) ∧
    eval (v k)*eval (w k) ≤ joint v w n k+(mesh n+mesh n) := by
  rw [product]
  obtain ⟨a,b⟩ := one_block v hv hn k
  obtain ⟨c,d⟩ := one_block w hw hn k
  exact ⟨product_gap (mesh_law hn).1 (rate_range w hn k) (hv k) a c,
    product_gap (mesh_law hn).1 (hw k) (rate_range v hn k) b d⟩

def powerProduct (k : TreeN) := deposit false (turn ideal k) * deposit true (turn ideal k)

theorem port_joint {n : TreeN} (hn : Lt o n) (k : TreeN) :
    joint (feed false) (feed true) n k ≤ powerProduct k+(mesh n+mesh n) ∧
    powerProduct k ≤ joint (feed false) (feed true) n k+(mesh n+mesh n) := by
  rw [powerProduct,calibrated_deposit,calibrated_deposit]
  exact joint_approx _ _ (port_word false) (port_word true) hn k

def pulse (i : Bool) (a : QStar) (k : TreeN) :=
  (countStep (R a (feed i) k).2 (feed i k)).1

theorem quarter_exclusive (a : QStar) (ha : a = quarterQ ∨ a = threeQuarterQ) (k : TreeN) :
    (pulse false a k = u ∧ pulse true (𝟙+ -a) k = o) ∨
    (pulse false a k = o ∧ pulse true (𝟙+ -a) k = u) := each_tick a ha k

theorem half_tie (i : Bool) : pulse i halfQ o = u := by
  have h : eval (qadd (R halfQ (feed i) o).2 (feed i o)) = 𝟙 := by
    change eval (qadd (qconst halfQ) (feed i o)) = 𝟙
    rw [eval_add,eval_const]
    have h0 : phaseOrbit o = (𝟙,𝟘) := rfl
    cases i <;>
      simp only [feed,weight,counterWeight,ite_true,Bool.false_eq_true,ite_false,h0,
        eval,mul_zero,neg_zero,ofQ_zero,zero_mul,add_zero,← ofQ_add,half_double,ofQ_one]
  letI := decideGEOne (qadd (R halfQ (feed i) o).2 (feed i o))
  unfold pulse countStep
  have ge : 𝟙 ≤ eval (qadd (R halfQ (feed i) o).2 (feed i o)) := by rw [h]; exact TreeR.le_refl _
  rw [ite_eq_left ge]

/-- Complementary seeds alone do not ensure one mark per block. -/
theorem coupled_tie :
    halfQ+halfQ = 𝟙 ∧ pulse false halfQ o = u ∧ pulse true halfQ o = u :=
  ⟨half_double,half_tie false,half_tie true⟩

end CNNA.PaperEGrid
