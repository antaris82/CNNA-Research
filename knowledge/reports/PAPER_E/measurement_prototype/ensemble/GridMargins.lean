import GridLimit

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

open CNNA.PaperEPrototype.ReturnStep
local notation "H" => c109Half

theorem single_sum (w : TreeN → Quad) (n k : TreeN) :
    total (rate w n) k = mesh n * cum w n k := by
  induction k with
  | nil =>
    have e : (fun j => num (counts w n o j)) = fun _ => 𝟘 := rfl
    change 𝟘 = mesh n * cum w n o
    rw [cum,e,total_const,mul_zero,mul_zero]
  | cons d k ih =>
    cases d
    change total (rate w n) (s k) = mesh n * cum w n (s k)
    rw [total_next,ih,cum_step,left_distrib]
    rfl

theorem single_cumulative_gap (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    total (rate (feed i) n) k ≤ acc i ideal k ∧
    acc i ideal k < total (rate (feed i) n) k + mesh n := by
  obtain ⟨hl,hu⟩ := port_cumulative i hn k
  obtain ⟨hp,he⟩ := mesh_law hn
  rw [mul_comm] at he
  have a := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hl
  have b := TreeR.mul_lt_mul_of_pos_left hp hu
  rw [← mul_assoc,he,one_mul] at a b
  rw [left_distrib,mul_one] at b
  rw [single_sum]
  exact ⟨a,b⟩

theorem phase_error (i : Bool) (k : TreeN) :
    Tiny (acc i ideal k + -(num k*H)) 𝟙 := by
  obtain ⟨p,q⟩ := potential_change i ideal k
  rw [ideal_unit] at p q
  have g := TreeR.le_of_lt (change_strict _ (TreeR.zero_lt_one (K := QStar)))
  have l := negative (TreeR.le_trans q g)
  rw [neg_neg] at l
  rw [endpoints,ideal_unit,mul_one,halfMeasure,add_right_comm,add_neg_cancel,zero_add]
  exact ⟨l,TreeR.le_trans p g⟩

theorem mesh_cap {n : TreeN} (hn : Lt o n) : mesh n ≤ 𝟙 := by
  have a : L u n := TreeN.succ_le_of_lt hn
  obtain ⟨hp,he⟩ := mesh_law hn
  have g := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) (cast_le a)
  rw [TreeR.natR_one,mul_one,mul_comm,he] at g
  exact g

theorem single_error (i : Bool) {n : TreeN} (hn : Lt o n) (k : TreeN) :
    Tiny (total (rate (feed i) n) k + -(num k*H)) (mesh n + 𝟙) := by
  obtain ⟨a,b⟩ := single_cumulative_gap i hn k
  have g := TreeR.add_le_add a (TreeR.le_of_lt (mesh_law hn).1)
  rw [add_zero] at g
  have c := (tiny_of_gap ⟨g,TreeR.le_of_lt b⟩).plus (phase_error i k)
  rwa [← add_assoc,add_assoc (total (rate (feed i) n) k),neg_add_cancel,add_zero] at c

theorem single_limit (i : Bool) {e : F} (he : 𝟘 < e) :
    ∃ t : TreeN, ∀ n k : TreeN, Lt o n → L t k →
      Tiny (average k (rate (feed i) n) + -H) e := by
  obtain ⟨t,ht⟩ := small_mesh (𝟙+𝟙) he
  refine ⟨t,fun n k hn hk => ?_⟩
  obtain ⟨a,b⟩ := ht k hk
  have g := (single_error i hn k).widen (TreeR.add_le_add_right 𝟙 (mesh_cap hn))
  exact (normalize a g).widen b

theorem normalized_limit_value : eighth = H*(H*H) ∧ (𝟘 : F) < H*H :=
  ⟨rfl,TreeR.mul_pos c109_half_pos c109_half_pos⟩

end CNNA.PaperEGrid
