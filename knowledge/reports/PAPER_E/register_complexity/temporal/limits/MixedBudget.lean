import ActualBorn
import TailCounts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperEHidden CNNA.PaperEActual CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.JointStep CNNA.JointReduction
namespace CNNA.PaperELimit.MixedBudget

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "H" => c109Half
local notation "g" => apparatus

def split (p : N) (a b : V p) (n : TreeN) :=
  read p g u a n false + read p g u b n true

theorem shared_bound (p : N) (a b : TreeN → V p) (q : F) (hr : response p a b q)
    (n : TreeN → TreeN) (k : TreeN) :
    ∃ J, ∀ j, TreeN.PathLE J j → split p (a j) (b j) (n j) ≤ q + ofQ (eps k) := by
  have hd := (hr.2.2.2.2 (fun _ => g) (fun _ => rfl) (fun _ => u) n).1 (fun _ => true) 𝟙
  simp only [one_mul] at hd
  have hc := TreeR.converges_add hr.1 hd
  rw [add_zero] at hc
  obtain ⟨J,hJ⟩ := hc k
  refine ⟨J,?_⟩
  intro j hj
  have hm := TreeR.add_le_add_right
    (read p g u (b j) (n j) true + -read p g u (a j) (n j) true)
    (register_budget p g u rfl (a j) (n j)).2.2
  rw [add_assoc,add_left_comm (read p g u (a j) (n j) true),add_neg_cancel,add_zero] at hm
  exact TreeR.le_trans hm (hJ j hj).1

private theorem scale_range : 𝟘 ≤ normalizer ∧ normalizer ≤ 𝟙 := by
  have hm : (𝟙 : QStar) ≤ qc*qc*(𝟙+𝟙) := by decide +kernel
  have hp := TOField.le_of_lt (TOField.lt_trans TOField.zero_lt_one
    (TOField.lt_add_of_pos_right (TOField.zero_lt_one (K := QStar))))
  have hh : (𝟙:QStar) ≤ qGain := TOField.le_trans hm
    (TOField.le_add_of_nonneg_right (TOField.mul_nonneg (mul_self_nonneg (qc*qc*qc)) hp))
  have hg := TOField.le_trans hh (TOField.le_add_of_nonneg_right (TOField.le_trans TOField.zero_le_one hh))
  have hl := TOField.le_of_lt (TOField.inv_pos (TOField.lt_of_lt_of_le TOField.zero_lt_one hg))
  have hu := TOField.inv_le_inv TOField.zero_lt_one hg
  rw [inv_one] at hu
  rw [normalizer,← ofQ_zero,← ofQ_one]
  exact ⟨ofQ_le_ofQ hl,ofQ_le_ofQ hu⟩

theorem cannot_precharge (p : N) (a b : TreeN → V p) (hr : response p a b (H*H))
    (n : TreeN → TreeN) :
    ∃ J, ∀ j, TreeN.PathLE J j →
      normalizer*split p (a j) (b j) (n j) ≤ H ∧
      normalizer*split p (a j) (b j) (n j) ≠ 𝟙 := by
  obtain ⟨J,hJ⟩ := shared_bound p a b _ hr n (TreeN.succ u)
  have hq : H*H+ofQ quarterQ = H := by
    have hh : H*H+H*H = H := by rw [← left_distrib,c109_half_double,mul_one]
    have ht : ofQ quarterQ + ofQ quarterQ = H := by rw [← ofQ_add,quarter_double,halfR_agree]
    have he := congrArg (fun x : F => H*x) (hh.trans ht.symm)
    have h (x : F) : H*(x+x) = x := by rw [left_distrib,← right_distrib,c109_half_double,one_mul]
    rw [h,h] at he
    rw [he,ht]
  have hl : H < 𝟙 := by
    rw [← halfR_agree,← ofQ_one]
    exact ofQ_lt_ofQ ff_ew_half_facts.2.2
  refine ⟨J,?_⟩
  intro j hj
  have hb : split p (a j) (b j) (n j) ≤ H*H+ofQ quarterQ := hJ j hj
  rw [hq] at hb
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) scale_range.2
  rw [mul_one,mul_comm] at hm
  have ht := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left scale_range.1 hb) hm
  exact ⟨ht,fun h => TreeR.not_lt_of_le (h ▸ ht) hl⟩

theorem actual (p : N) :
    ∃ y z : TreeN → V p,
      (∀ j, CNNA.BornTerminal.Graph p SixArm.six j (rotor j)
        false (CNNA.PaperEActual.source p) (y j)) ∧
      (∀ j, CNNA.BornTerminal.Graph p SixArm.six j (rotor j)
        true (CNNA.PaperEActual.source p) (z j)) ∧
      let a := fun j => CNNA.BornBoth.residual p SixArm.six (r248Arity j) (y j)
      let b := fun j => CNNA.BornBoth.residual p SixArm.six (r248Arity j) (z j)
      response p a b (H*H) ∧
      ∀ n : TreeN → TreeN, ∃ J, ∀ j, TreeN.PathLE J j →
        normalizer*split p (a j) (b j) (n j) ≤ H ∧
        normalizer*split p (a j) (b j) (n j) ≠ 𝟙 := by
  obtain ⟨y,z,hy,hz,_,hr⟩ := (quarter p).2.2.2
  exact ⟨y,z,hy,hz,hr,cannot_precharge p _ _ hr⟩

end CNNA.PaperELimit.MixedBudget
