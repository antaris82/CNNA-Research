import PolarRecovery

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Shift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" => OmegaHaarNamedEnergyCauchy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "F" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_scale
local notation "q" => omegaHaarNamedEnergy_class
local notation "ε" => (fun n => (ofQ (eps n) : R))
variable {p : OmegaNode o}

namespace Realization
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

def upperEnergy (a : Y p) (k : TreeN) : QStar :=
    (omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p a).potential
        (omegaHaarNamedEnergyLimit_truncation p a)).u k

theorem upperEnergy_bounds (a : Y p) (k : TreeN) :
        energy (q p a) ≤ ofQ (upperEnergy a k) ∧
        ofQ (upperEnergy a k) ≤ energy (q p a) + ε k := by
    let data := omegaPrimitiveTruncation_supData p (omegaHaarNamedEnergyLimit p a).potential
        (omegaHaarNamedEnergyLimit_truncation p a)
    rw [energy,omegaHaarCompletion_pair_self]
    exact ⟨data.isLUB.2 _ (data.upper k),TreeR.le_trans (data.approx k)
        (TreeR.add_le_add_right _ (data.le_sup (data.mem k)))⟩

def sizeIndex (a : Y p) : TreeN := epsIndex (inv (𝟙 + upperEnergy a o))

theorem sizeIndex_bound (a : Y p) :
        energy (q p a) * ε (sizeIndex a) ≤ 𝟙 := by
    let w := upperEnergy a o
    have hu : energy (q p a) ≤ ofQ w := (upperEnergy_bounds a o).1
    have hw : 𝟘 ≤ w := TreeR.le_of_ofQ_le (by
        rw [TreeR.ofQ_zero]
        exact TreeR.le_trans (energy_pos _) hu)
    have hpos : 𝟘 < 𝟙 + w := TOField.lt_of_lt_of_le TOField.zero_lt_one
        (TOField.le_add_of_nonneg_right hw)
    have he : eps (sizeIndex a) ≤ inv (𝟙 + w) :=
        TOField.le_of_lt (eps_epsIndex_lt (TOField.inv_pos hpos))
    have hb : w ≤ 𝟙 + w := by
        rw [add_comm]
        exact TOField.le_add_of_nonneg_right (TOField.le_of_lt TOField.zero_lt_one)
    rw [mul_comm]
    refine TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (eps_pos_le _)
        (TreeR.le_trans hu (TreeR.ofQ_le_ofQ hb))) ?_
    change ofQ (eps (sizeIndex a)) * ofQ (𝟙+w) ≤ (𝟙:R)
    rw [mul_comm,← TreeR.ofQ_mul,← TreeR.ofQ_one]
    apply TreeR.ofQ_le_ofQ
    have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hpos) he
    rw [TField.mul_inv_cancel _ (Ne.symm (TOField.ne_of_lt hpos))] at h
    exact h

def passes (P : Realization L) (c : CSeq QStar) (a : Y p) (k n : TreeN) : Bool :=
    decide (upperEnergy a (s (s k)) ≤ upperEnergy (P.squareCut c a n) (s k) + eps (s k))

namespace Recovers

theorem good_exists (d : Recovers P c) (a : Y p) (k : TreeN) :
        ∃ n, P.passes c a k n = true := by
    obtain ⟨n,hn⟩ := d.tends (q p a) (s (s k))
    refine ⟨n,decide_eq_true ?_⟩
    have h := TreeR.le_trans (upperEnergy_bounds a (s (s k))).2
        (TreeR.add_le_add_right _ (hn n (TreeN.le_refl n)).2)
    rw [add_assoc,twice] at h
    apply TreeR.le_of_ofQ_le
    rw [TreeR.ofQ_add]
    exact TreeR.le_trans h (TreeR.add_le_add_right _ (upperEnergy_bounds (P.squareCut c a n) (s k)).1)

def firstCut (d : Recovers P c) (a : Y p) (k : TreeN) : TreeN :=
    omegaBooleanSearch_first (P.passes c a k) (d.good_exists a k)

theorem firstCut_bound (d : Recovers P c) (a : Y p) (k : TreeN) :
        energy (q p a) ≤ energy (P.op c (d.firstCut a k) (q p a)) + ε k := by
    let n := d.firstCut a k
    have hh : P.passes c a k n = true := omegaBooleanSearch_first_true _ (d.good_exists a k)
    unfold passes at hh
    have h := TreeR.ofQ_le_ofQ (of_decide_eq_true hh)
    rw [TreeR.ofQ_add] at h
    have hu := TreeR.le_trans (TreeR.le_trans (upperEnergy_bounds a (s (s k))).1 h)
        (TreeR.add_le_add_right _ (upperEnergy_bounds (P.squareCut c a n) (s k)).2)
    rw [add_assoc,twice] at hu
    exact hu

end Recovers
end Realization
end CNNA.WordPolar.Shift
