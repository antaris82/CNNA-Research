import PolarWaves
import PolarOrder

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

open SComplex ListOps

def indices : TreeN → List TreeN
    | [] => []
    | _::n => n :: indices n

theorem range_term (N i : TreeN) (hi : InL i (indices N)) : TreeN.PathLT i N := by
    induction N with
    | nil => exact False.elim hi
    | cons c n ih =>
        cases c
        rcases hi with h | h
        · rw [h]
          exact TreeN.lt_succ_self _
        · exact TreeN.lt_trans (ih h) (TreeN.lt_succ_self _)

theorem as_list (f : TreeN → R) (N : TreeN) : sumBelow f N = sumRL (indices N) f := by
    induction N with
    | nil => rfl
    | cons c n ih => rw [indices,sumRL,sumBelow,ih,add_comm]

def coeff (m n : TreeN) : R := ofQ (energyEntry m n)

theorem Row (i N : TreeN) : sumRL (indices N) (coeff i) = ofQ (rowSum i N) := by
    induction N with
    | nil => exact TreeR.ofQ_zero.symm
    | cons c n ih => rw [indices,sumRL,ih,rowSum,TreeR.ofQ_add,add_comm]; rfl

theorem row_pos (N i : TreeN) (hi : InL i (indices N)) : 𝟘 ≤ sumRL (indices N) (coeff i) := by
    rw [Row,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (row_nonneg _ _ (range_term N i hi))

theorem double_nonneg {z : R} (h : 𝟘 ≤ z+z) : 𝟘 ≤ z := by
    apply TreeR.le_of_not_lt
    intro ht
    have hh := TreeR.add_lt_add_right z ht
    rw [zero_add] at hh
    exact TreeR.not_lt_of_le h (TreeR.lt_trans hh ht)

theorem add_nn {x y : R} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
    have h := TreeR.add_le_add hx hy
    rw [zero_add] at h
    exact h

theorem mul_nn {x y : R} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
    have h := TreeR.mul_le_mul_of_nonneg_left hx hy
    rw [mul_zero] at h
    exact h

theorem compare_terms (f : TreeN → H p) (i j : TreeN) :
        coeff i j * B p (f i) (f i) + coeff i j * B p (f j) (f j) ≤
        coeff i j * B p (f i) (f j) + coeff i j * B p (f j) (f i) := by
    by_cases h : i = j
    · rw [h]
      exact TreeR.le_refl _
    have hd := omegaHaarCompletion_pair_nonneg p (sub (f i) (f j))
    have hc : coeff i j ≤ 𝟘 := by
        rw [coeff,← TreeR.ofQ_zero]
        exact TreeR.ofQ_le_ofQ (off_diagonal _ _ h)
    have ht := TreeR.mul_le_mul_of_nonneg_left hd hc
    rw [mul_zero,mul_comm,energy_gap,left_distrib,left_distrib,left_distrib,
        mul_neg,mul_neg,add_add_add_comm,← neg_add] at ht
    have hl := le_gap ht
    rw [add_zero] at hl
    exact hl

theorem finite_positive (f : TreeN → H p) (N : TreeN) :
        𝟘 ≤ sumRL (indices N) (fun i => sumRL (indices N) (fun j =>
            coeff i j * B p (f i) (f j))) := by
    let l := indices N
    have ha : 𝟘 ≤ sumRL l (fun i => sumRL l (fun j => coeff i j * B p (f i) (f i))) := by
        apply sumRL_nonneg
        intro i hi
        have h := mul_nn (omegaHaarCompletion_pair_nonneg p (f i)) (row_pos N i hi)
        rw [← sumRL_mul_left] at h
        simp only [mul_comm (B p (f i) (f i))] at h
        exact h
    have hb : 𝟘 ≤ sumRL l (fun i => sumRL l (fun j => coeff i j * B p (f j) (f j))) := by
        rw [sumRL_swap]
        have he : (fun i => fun j => coeff j i * B p (f i) (f i)) =
                (fun i => fun j => coeff i j * B p (f i) (f i)) := by
            funext i j
            rw [coeff,coeff,energy_symmetric]
        exact Eq.mp (congrArg (fun z => 𝟘 ≤ sumRL l (fun i => sumRL l (z i))) he.symm) ha
    have hh := add_nn ha hb
    rw [← sumRL_add] at hh
    apply double_nonneg
    rw [← sumRL_add]
    refine TreeR.le_trans hh (sumRL_le l ?_)
    intro i _
    rw [← sumRL_add,← sumRL_add]
    apply sumRL_le
    intro j _
    have h := compare_terms f i j
    rw [omegaHaarCompletion_pair_comm p (f j) (f i)] at h
    exact h

end CNNA.WordPolar.Shift
