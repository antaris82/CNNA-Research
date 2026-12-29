import CutBalance
import Rootless_Global.G494RealSectorGlobalDirichlet

open CSR CRing TField TOField LocalStar ListOps FinSum

namespace LocalStar.Rootless.AdaptiveHS

open TreeN (succ)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true

variable {b : TreeN} {w : Word (Child (succ b))}

theorem weight_eps (hb : TreeN.PathLT TreeN.zero b) (n : TreeN) :
    W (succ b) n ≤ eps n := by
    rw [omegaSectorCylinderWeight_decay]
    cases b with
    | nil => exact False.elim (TreeN.not_lt_zero _ hb)
    | cons a d =>
        cases a
        exact omegaNoteBranching_decay_le_eps d n

theorem error_bounds (hb : TreeN.PathLT TreeN.zero b)
    (t : OmegaCylinderDatum (succ b) w) (n : TreeN) :
    sectionSum n (residual t) ≤ factor b * p3crAdaptiveCollision t ∧
    factor b * p3crAdaptiveCollision t ≤
        sectionSum n (residual t) + (factor b * p3crCellSquare w) * eps n := by
    rw [← balance hb n t]
    have h := frontier_bounds n t
    refine ⟨le_add_of_nonneg_right (mul_nonneg (factor_nonneg b) h.1), ?_⟩
    apply add_le_add_left
    rw [mul_assoc, mul_comm (p3crCellSquare w)]
    apply mul_le_mul_of_nonneg_left (factor_nonneg b)
    exact TOField.le_trans h.2 (mul_le_mul_of_nonneg_right
        (LocalStar.mul_self_nonneg _) (weight_eps hb n))

theorem scaled_eps {z : QStar} (hz : 𝟘 ≤ z) (k n : TreeN)
    (hn : TreeN.PathLE (k + archBound z) n) :
    z * eps n ≤ eps k := by
    have hu : z ≤ C (twoPow (archBound z)) :=
        TOField.le_trans (le_archBound z) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))
    have he := TOField.mul_le_mul hz hu (eps_nonneg n) (eps_le_eps hn)
    rw [natCast_twoPow_mul_eps_add] at he
    exact he

theorem error_converges (hb : TreeN.PathLT TreeN.zero b)
    (t : OmegaCylinderDatum (succ b) w) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (sectionSum n (residual t)))
        (TreeR.ofQ (factor b * p3crAdaptiveCollision t)) := by
    intro k
    let z := factor b * p3crCellSquare w
    have hz : 𝟘 ≤ z := mul_nonneg (factor_nonneg b) (LocalStar.mul_self_nonneg _)
    refine ⟨k + archBound z, ?_⟩
    intro n hn
    have h := error_bounds hb t n
    constructor
    · rw [← TreeR.ofQ_add]
      exact TreeR.ofQ_le_ofQ (TOField.le_trans h.1 (le_add_of_nonneg_right (eps_nonneg k)))
    · rw [← TreeR.ofQ_add]
      exact TreeR.ofQ_le_ofQ (TOField.le_trans h.2
        (add_le_add_left _ (scaled_eps hz k n hn)))

abbrev Mask (d : TreeN) := List (Child (succ d)) → Child d → Bool

def chosen (A : Vec b → Vec b) (s : Child b → Bool) : QStar :=
    sumC b (fun j => if s j then
        sumC b (fun i => A (delta j 𝟙) i * A (delta j 𝟙) i) else 𝟘)

def subSum : TreeN → Blocks b → Mask b → QStar
    | [], _, _ => 𝟘
    | _::n, A, s => chosen (A []) (s []) + sumC (succ b) (fun c =>
        subSum n (fun p => A (c::p)) (fun p => s (c::p)))

theorem chosen_le (A : Vec b → Vec b) (s : Child b → Bool) :
    chosen A s ≤ columnSum A := by
    unfold chosen columnSum
    apply LocalStar.sumC_le
    intro j
    split
    · exact TOField.le_refl _
    · exact LocalStar.sumC_nonneg _ _ (fun _ => LocalStar.mul_self_nonneg _)

theorem subSum_le (n : TreeN) (A : Blocks b) (s : Mask b) :
    subSum n A s ≤ sectionSum n A := by
    induction n generalizing A s with
    | nil => exact TOField.le_refl _
    | cons a n ih =>
        rw [subSum, sectionSum]
        exact add_le_add (chosen_le _ _) (LocalStar.sumC_le _ (fun _ => ih _ _))

theorem all_columns (n : TreeN) (A : Blocks b) :
    subSum n A (fun _ _ => true) = sectionSum n A := by
    induction n generalizing A with
    | nil => rfl
    | cons a n ih =>
        rw [subSum, sectionSum, sumC_congr (fun c => ih (fun p => A (c::p)))]
        rfl

def finiteSums (A : Blocks b) (x : TreeR QStar) : Prop :=
    ∃ (n : TreeN) (s : Mask b), x = TreeR.ofQ (subSum n A s)

def HasHSSquare (A : Blocks b) (x : TreeR QStar) : Prop :=
    TreeR.IsLUB (finiteSums A) x

theorem hs_identity (hb : TreeN.PathLT TreeN.zero b) (t : OmegaCylinderDatum (succ b) w) :
    HasHSSquare (residual t) (TreeR.ofQ (factor b * p3crAdaptiveCollision t)) := by
    constructor
    · intro x hx
      obtain ⟨n,s,rfl⟩ := hx
      exact TreeR.ofQ_le_ofQ (TOField.le_trans (subSum_le n _ s) (error_bounds hb t n).1)
    · intro y hy
      apply omegaConverges_le_of_eventual_bound _ _ y (error_converges hb t) TreeN.zero
      intro n _
      apply hy
      exact ⟨n,fun _ _ => true, (congrArg TreeR.ofQ (all_columns n (residual t))).symm⟩

theorem hs_iff (hb : TreeN.PathLT TreeN.zero b) (t : OmegaCylinderDatum (succ b) w)
    (y : TreeR QStar) :
    HasHSSquare (residual t) y ↔
        y = TreeR.ofQ ((inv (C b) * inv (C b) * C (succ b)) * p3crAdaptiveCollision t) := by
    constructor
    · intro h
      exact TreeR.lub_unique h (hs_identity hb t)
    · intro h
      rw [h]
      exact hs_identity hb t

end LocalStar.Rootless.AdaptiveHS
