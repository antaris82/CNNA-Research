import CutReal

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

abbrev Coeff (d : TreeN) := List (Child (succ d)) → RealVec d

def applyBlocks (A : RealBlocks b) (x : Coeff b) : Coeff b := fun p => A p (x p)

def energy : TreeN → Coeff b → Mask b → TreeR QStar
    | [], _, _ => 𝟘
    | _::n, x, s =>
        sumReal b (fun i => if s [] i then x [] i * x [] i else 𝟘) +
        sumReal (succ b) (fun c => energy n (fun p => x (c::p)) (fun p => s (c::p)))

def SquareSummable (x : Coeff b) : Prop :=
    ∀ k, ∃ N : TreeN, ∀ (n : TreeN) (s : Mask b),
        (∀ p i, TreeN.PathLT (Word.depth p) N → s p i = false) →
        energy n x s ≤ TreeR.ofQ (eps k)

theorem sum_mono (d : TreeN) {x y : RealVec d} (h : ∀ i, x i ≤ y i) :
    sumReal d x ≤ sumReal d y := by
    induction d with
    | nil => exact TreeR.le_refl _
    | cons a d ih =>
        rw [sumReal, sumReal]
        exact TreeR.add_le_add (ih (fun i => h (Child.incl a i))) (h _)

theorem energy_mono (n : TreeN) (s : Mask b) {x y : Coeff b}
    (h : ∀ p i, x p i * x p i ≤ y p i * y p i) :
    energy n x s ≤ energy n y s := by
    induction n generalizing x y s with
    | nil => exact TreeR.le_refl _
    | cons a n ih =>
        rw [energy, energy]
        apply TreeR.add_le_add
        · apply sum_mono
          intro i
          split
          · exact h [] i
          · exact TreeR.le_refl _
        · exact sum_mono _ (fun c => ih _ (fun p i => h (c::p) i))

theorem dominated {x y : Coeff b} (hy : SquareSummable y)
    (h : ∀ p i, x p i * x p i ≤ y p i * y p i) : SquareSummable x := by
    intro k
    obtain ⟨N,hN⟩ := hy k
    exact ⟨N,fun n s hS => TreeR.le_trans (energy_mono n s h) (hN n s hS)⟩

theorem inverse_le_one (hb : TreeN.PathLT TreeN.zero b) (n : TreeN) :
    inv (R (succ b) n) ≤ 𝟙 := by
    have hp : (𝟘 : QStar) < C b := natCast_pos hb
    have he : (𝟙 : QStar) ≤ C b := by
        rw [← natCast_one (K := QStar)]
        exact natCast_le (TreeN.succ_le_of_lt hb)
    have h₁ := inv_le_inv zero_lt_one he
    rw [inv_one] at h₁
    have h₂ := TOField.le_trans (weight_eps hb n) (eps_le_one n)
    have hl := TOField.mul_le_mul (le_of_lt (inv_pos hp)) h₁
        (omegaSectorCylinderWeight_nonneg _ (natCast_pos (TreeN.zero_lt_succ b)) n) h₂
    rw [one_mul] at hl
    unfold omegaHaarEnergyRate
    rw [r181Arity_difference, inv_mul_distrib (ne_zero_of_pos hp)
        (ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ b))))]
    exact hl

theorem green_contracts (hb : TreeN.PathLT TreeN.zero b)
    (u : Word (Child (succ b))) (p : List (Child (succ b))) (x : RealVec b) (i : Child b) :
    realGreen u p x i * realGreen u p x i ≤ x i * x i := by
    let n := Word.depth (coordinate u p)
    have hr := le_of_lt (inv_pos (r181HaarRate_pos b n hb))
    have hu := inverse_le_one hb n
    have hs := TOField.mul_le_mul hr hu hr hu
    rw [one_mul] at hs
    have he := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (x i))
        (TreeR.ofQ_le_ofQ hs)
    rw [TreeR.ofQ_mul, TreeR.ofQ_one, mul_one, mul_comm (x i * x i)] at he
    unfold realGreen
    rw [mul_mul_mul_comm]
    exact he

theorem preserves (hb : TreeN.PathLT TreeN.zero b)
    (t : OmegaCylinderDatum (succ b) w) (x : Coeff b) (hx : SquareSummable x) :
    SquareSummable (applyBlocks (realGreen w) x) ∧
    SquareSummable (applyBlocks (realProjection t) x) ∧
    SquareSummable (applyBlocks (realResidual t) x) := by
    refine ⟨dominated hx (fun p i => green_contracts hb w p (x p) i), ?_, ?_⟩
    · apply dominated hx
      intro p i
      unfold applyBlocks
      rcases projection_cases t p with e | e
      · rw [e, zero_mul]
        exact omegaReal_square_nonneg _
      · rw [e]
        exact TreeR.le_refl _
    · apply dominated hx
      intro p i
      unfold applyBlocks realResidual
      rcases projection_cases t p with e | e
      · have hz : realGreen w p (realProjection t p (x p)) i = 𝟘 := by
            unfold realGreen
            rw [e, mul_zero]
        rw [hz, neg_zero, add_zero]
        exact green_contracts hb w p (x p) i
      · have he : realProjection t p (x p) = x p := funext (e (x p))
        rw [he, add_neg_cancel, zero_mul]
        exact omegaReal_square_nonneg _

end LocalStar.Rootless.AdaptiveHS
