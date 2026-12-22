import BornSequence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.BornSparse CNNA.BornBounds
namespace CNNA.BornRate

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "R" => (TreeR.natR : TreeN → F)
local notation "W" => omegaHaarCompletion_energy

def count (m : TreeN → TreeN) : TreeN → TreeN
    | [] => o
    | _::n => m n + count m n

def rate (r : TreeN → TreeN) (n : TreeN) : F := R (r (s n)) * ofQ (inv (natCast (s n)))

theorem budget (p : N) (x : V p) (b : TreeN) (c : SixArm.Site) (u : C)
        (hu : r173RotationUnit u) (d : F) (m : TreeN → TreeN)
        (h : ∀ i, R (m i) * d ≤ D (pulse b u (SixArm.read p c x) i)) (n : TreeN) :
        R (count m n) * d ≤ W p x := by
    let w := SixArm.read p c x
    have hh : R (count m n) * d ≤ book plus b u w n + book minus b u w n := by
        induction n with
        | nil =>
            change R o*d ≤ 𝟘+𝟘
            rw [natR_zero,zero_mul,zero_add]
            exact TreeR.le_refl _
        | cons z n ih =>
            cases z
            change R (m n+count m n)*d ≤ book plus b u w (s n) + book minus b u w (s n)
            rw [natR_add,right_distrib,book_succ,book_succ,add_add_add_comm (plus _),split]
            exact TreeR.add_le_add (h n) ih
    rw [← omegaHaarCompletion_pair_self]
    exact TreeR.le_trans hh (TreeR.le_trans (prefix_bound b u hu w n)
        (ReadBudget.joint_budget p c x n))

theorem uniform {d : F} (hd : 𝟘 < d) (w : F) (j : TreeN) :
        ∃ M : TreeN, ∀ n, M ≤ₚ n → ∀ r : TreeN → TreeN,
        R (r (s n)) * d ≤ w → rate r n ≤ E j ∧ 𝟘 ≤ rate r n := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hd)
    have hi0 := TreeR.le_of_lt (c109_pos_of_mul_pos hd
        (by rw [mul_comm,hi]; exact TreeR.zero_lt_one : 𝟘 < i*d))
    obtain ⟨l,hl⟩ := ReducedScores.dyadic (w*i) j
    refine ⟨twoPow l,?_⟩
    intro n hn r hr
    have hm := mul_right hi0 hr
    rw [mul_assoc,hi,mul_one] at hm
    have hp : (𝟘 : QStar) < natCast (twoPow l) := TOField.natCast_pos
        (TreeN.lt_of_le_of_lt (TreeN.zero_le l) (lt_twoPow l))
    have ht : (ofQ (inv (natCast (s n))) : F) ≤ E l := ofQ_le_ofQ
        (TOField.inv_le_inv hp (TOField.natCast_le (TreeN.le_trans hn (TreeN.le_succ n))))
    have h0 : (𝟘 : F) ≤ ofQ (inv (natCast (s n))) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos
            (TOField.natCast_pos (TreeN.zero_lt_succ n))))
    exact ⟨TreeR.le_trans (mul_right h0 hm) (TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left
        (TreeR.le_trans (cast_nn _) hm) ht) hl),c109_mul_nonneg (cast_nn _) h0⟩

theorem vanishes {d : F} (hd : 𝟘 < d) (w : F) (r : TreeN → TreeN)
        (h : ∀ n, R (r n) * d ≤ w) : ConvergesTo (rate r) 𝟘 := by
    intro j
    obtain ⟨M,hM⟩ := uniform hd w j
    refine ⟨M,?_⟩
    intro n hn
    obtain ⟨ha,hb⟩ := hM n hn r (h _)
    rw [zero_add]
    exact ⟨ha,add_nn hb (by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg _))⟩

theorem pulse_rate (p : N) (x : V p) {d : F} (hd : 𝟘 < d) (j : TreeN) :
        ∃ M : TreeN, ∀ n, M ≤ₚ n → ∀ (b : TreeN) (c : SixArm.Site) (u : C),
        r173RotationUnit u → ∀ m : TreeN → TreeN,
        (∀ i, R (m i) * d ≤ D (pulse b u (SixArm.read p c x) i)) →
        rate (count m) n ≤ E j ∧ 𝟘 ≤ rate (count m) n := by
    obtain ⟨M,hM⟩ := uniform hd (W p x) j
    exact ⟨M,fun n hn b c u hu m h => hM n hn _ (budget p x b c u hu d m h _)⟩

end CNNA.BornRate
