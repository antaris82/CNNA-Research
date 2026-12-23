import Rot12Steady

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.PaperFNativeSampling CNNA.PaperEPrototype
namespace CNNA.PaperESource

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "X" => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (r : Machine p c)
local notation "a" => cl104A r.b
local notation "β" => cl104Beta r.b
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm


theorem fresh_mass (x : V p) (z : C) (h : inlet p c x o = (-z.1,-z.2)) :
    tape p c (step r x) o = (β*(bank p c x).1 + -(a*z.1),β*(bank p c x).2 + -(a*z.2)) := by
    have e := congrArg Prod.snd (bank_write r x)
    rw [h] at e
    change tape p c (step r x) o = (β*(bank p c x).1 + a*(-z.1),β*(bank p c x).2 + a*(-z.2)) at e
    rw [mul_neg,mul_neg] at e
    exact e

theorem dropout (x : V p) (z : C)
    (hb : bank p c x = S r.charge z) (hi : inlet p c x o = (𝟘,𝟘)) :
    tape p c (step r x) o = S (𝟙+a) z ∧ bank p c (step r x) = S (a*r.charge) (M O z) := by
    have hf : inlet p c x o = (-(𝟘 : F),-(𝟘 : F)) := by rw [neg_zero,hi]
    have h := fresh_mass r x (𝟘,𝟘) hf
    have e := bank_update r x (𝟘,𝟘) hf
    simp only [hb,r179ComplexScale,advanceBank,mul_zero,neg_zero,add_zero] at h e
    rw [← mul_assoc,← mul_assoc,r.tuned] at h
    rw [← mul_assoc,← mul_assoc] at e
    refine ⟨h,?_⟩
    rw [← rotate_scale]
    exact e

theorem recover (x : V p) (z : C)
    (hb : bank p c x = S (a*r.charge) z) (hi : inlet p c x o = (-z.1,-z.2)) :
    tape p c (step r x) o = S (a*a) z := by
    have h := fresh_mass r x z hi
    have f (w : F) : β*(a*r.charge*w)+ -(a*w) = a*a*w := by
      rw [← mul_assoc,mul_left_comm β a,r.tuned,left_distrib,mul_one,right_distrib,
          add_comm (a*w),add_assoc,add_neg_cancel,add_zero]
    rw [hb,r179ComplexScale] at h
    dsimp only at h
    rw [f,f] at h
    exact h

theorem at_gap (x : V p) (q : C) (k : TreeN) (hb : bank p c x = S r.charge q)
    (hu : uniform c x q k) (hg : inlet p c x k = (𝟘,𝟘)) :
    tape p c (evolve r x (s k)) o = S (𝟙+a) (turn q k) ∧
    bank p c (evolve r x (s k)) = S (a*r.charge) (turn q (s k)) := by
    have hi := reaches r x (𝟘,𝟘) k o (by rwa [TreeN.add_zero])
    simp only [turn,r173RotationMul,mul_zero,neg_zero,add_zero] at hi
    rw [turn_succ,evolve_succ]
    exact dropout r _ _ (entrained r x q hu hb (TreeN.le_refl k)) hi

theorem after_supply (q : C) (n : TreeN) : pulse r q n n = S (𝟙+a) (turn q n) :=
    (dropout r _ _ (sustained r q (TreeN.le_refl n)) (absent r q (TreeN.le_refl n))).1

def hole (q : C) (n k : TreeN) := replace p c (start r q n) k (𝟘,𝟘)

theorem missing (q : C) {n k : TreeN} (h : X (s k) n) :
    let x := hole r q n k
    (∀ i, X i k → tape p c (evolve r x (s i)) o = turn q i) ∧
    tape p c (evolve r x (s k)) o = S (𝟙+a) (turn q k) ∧
    tape p c (evolve r x (s (s k))) o = S (a*a) (turn q (s k)) := by
    let x := hole r q n k
    have hu : uniform c x q k := by
      intro i hi
      unfold x hole
      rw [other_inlet p c _ (TreeN.ne_of_lt hi)]
      exact prepared_train r q (TreeN.lt_trans hi (TreeN.lt_trans (TreeN.lt_succ_self k) h))
    have hb : bank p c x = S r.charge q := by
      unfold x hole
      rw [same_source,bank_initial]
    have hz := at_gap r x q k hb hu (same_inlet _ _ _ _ _)
    refine ⟨fun i hi => ?_,hz.1,?_⟩
    · exact (advance r _ _ (entrained r x q hu hb (TreeN.le_of_lt hi)) (advance_supply r x q i (hu i hi))).2
    · have hpost : inlet p c x (s k) = (-q.1,-q.2) := by
        unfold x hole
        rw [other_inlet p c _ (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self k))),prepared_train r q h]
      exact recover r _ _ hz.2 (advance_supply r x q _ hpost)

theorem squared_costs (q : C) (hq : 𝟘 < D q) {n k : TreeN} (h : X (s k) n) :
    let x := hole r q n k
    D (tape p c (evolve r x (s (s k))) o) < D q ∧
    D q < D (tape p c (evolve r x (s k)) o) := by
    have hf : a*a < 𝟙 := (native_outlet_survival_interval r.b).2
    have hp : 𝟘 < a*a := (native_outlet_survival_interval r.b).1
    have hs : a*a*(a*a) < 𝟙 := by
      have hh := TreeR.mul_lt_mul_of_pos_left hp hf
      rw [mul_one] at hh
      exact TreeR.lt_trans hh hf
    have hl : (𝟙 : F) < 𝟙+a := by
      have hh := TreeR.add_lt_add_right 𝟙 (native_outlet_amplitude_pos r.b)
      rwa [zero_add,add_comm a] at hh
    have ht := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans TreeR.zero_lt_one hl) hl
    rw [mul_one] at ht
    have e := TreeR.mul_lt_mul_of_pos_left hq (TreeR.lt_trans hl ht)
    have f := TreeR.mul_lt_mul_of_pos_left hq hs
    rw [mul_one,mul_comm (D q)] at e f
    dsimp only
    rw [(missing r q h).2.2,(missing r q h).2.1,norm_scale,norm_scale,turn_norm,turn_norm]
    exact ⟨f,e⟩

end CNNA.PaperESource
