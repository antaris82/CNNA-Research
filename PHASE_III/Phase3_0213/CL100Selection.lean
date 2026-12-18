import Phase3_0213.CL100Powers
import Phase3_0203.FoilSiblingChartEnergy
-- CL-100 (claim bd0a529ccd3a4c3f9dbb5148a46e0129): accepted candidate file candidates/CL-100/bd0a529ccd3a4c3f9dbb5148a46e0129/CL100Selection.lean, body verbatim; integrated as native module Phase3_0213.CL100Selection; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "C" => ffMCSiblingChart

theorem c100_no_fixed_selector {α : Type} (swap : α → α) (select : α → Bool)
    (x : α) (hfix : swap x = x) (h : select (swap x) = Bool.not (select x)) : False := by
    rw [hfix] at h
    cases hs : select x <;> rw [hs] at h <;> exact Bool.noConfusion h

private theorem c100_nonzero_label {ι : Type} (L : List ι) (u : ι → QStar)
    (h : sumL L u ≠ 𝟘) : ∃ i, InL i L ∧ u i ≠ 𝟘 := by
    induction L with
    | nil => exact (h rfl).elim
    | cons i L ih =>
        letI : Decidable (u i = 𝟘) := decEqK _ _
        by_cases hi : u i = 𝟘
        · have hn : sumL L u ≠ 𝟘 := by
              intro hz
              apply h
              rw [sumL_cons, hi, hz, zero_add]
          obtain ⟨j,hj,hj'⟩ := ih hn
          exact ⟨j,Or.inr hj,hj'⟩
        · exact ⟨i,Or.inl rfl,hi⟩

theorem c100_unique_rational_label {ι : Type} (L : List ι) (u : ι → QStar)
    (hs : sumL L u = 𝟙)
    (hid : ∀ i, InL i L → u i*u i = u i)
    (ho : ∀ i j, InL i L → InL j L → i ≠ j → u i*u j = 𝟘)
    :
    ∃ i, InL i L ∧ u i = 𝟙 ∧ ∀ j, InL j L → j ≠ i → u j = 𝟘 := by
    obtain ⟨i,hi,hu⟩ := c100_nonzero_label L u (by rw [hs]; exact LocalStar.one_ne_zero')
    have h1 : u i = 𝟙 := by
        have hprod : u i*(u i + -𝟙) = 𝟘 := by
            rw [left_distrib, hid i hi, mul_neg, mul_one, add_neg_cancel]
        exact eq_of_add_neg_eq_zero (eq_zero_of_mul_eq_zero_left hu hprod)
    exact ⟨i,hi,h1,fun j hj hji => eq_zero_of_mul_eq_zero_left hu (ho i j hi hj (Ne.symm hji))⟩

theorem c100_gap_positive (k : TreeN) (L : List (Child (r248Arity k)))
    (h : TreeN.PathLT (Word.depth L) (r248Arity k)) :
    𝟘 < 𝟙 + -(inv (r249P k)*c99Count L) := by
    have hp : 𝟘 < r249P k := omegaNoteArity_positive (TreeN.succ k)
    have hlt : c99Count L < r249P k := natCast_lt h
    have hs := TOField.add_lt_add_right (-c99Count L) hlt
    rw [add_neg_cancel] at hs
    have hh := TOField.mul_pos (TOField.inv_pos hp) hs
    rw [left_distrib, mul_neg, mul_comm (inv (r249P k)) (r249P k),
        LocalStar.mul_inv_self (Ne.symm (TOField.ne_of_lt hp))] at hh
    exact hh

theorem c100_positive_powers (t : QStar) (ht : 𝟘 < t) (n : TreeN) :
    𝟘 < c100Pow t n := by
    induction n with
    | nil => exact TOField.zero_lt_one
    | cons u n ih =>
        cases u
        change 𝟘 < c100Pow t (TreeN.succ n)
        rw [c100_pow_succ]
        exact TOField.mul_pos ht ih

theorem c100_chart_energy_sum_squares (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) :
    omegaHaarCompletion_energy o (C o k L f) =
        ofQ (inv (r249M k) * (r249P k * sumL L (fun j => f j*f j) +
            -(sumL L f*sumL L f))) := by
    rw [ff_mc_sibling_chart_energy o k L hL f]
    apply congrArg ofQ
    rw [← sumL_mul_left L (r249P k), ← sumL_mul_left L (sumL L f) f,
        ← sumL_neg L (fun x => sumL L f*f x), ← sumL_add, ← sumL_mul_left L (inv (r249M k))]
    apply sumL_congr
    intro j _
    rw [← mul_assoc, mul_comm (f j) (inv (r249M k)), mul_assoc, left_distrib (f j),
        ← mul_assoc (f j), mul_comm (f j) (r249P k), mul_assoc, mul_neg, mul_comm (f j) (sumL L f)]

def c100Contrast (u : QStar × QStar) : QStar × QStar :=
    let x := inv (𝟙+𝟙) * (u.1 + -u.2)
    (x, -x)

def c100Left (u : QStar × QStar) : QStar × QStar := (u.1, 𝟘)

local instance : DecidableEq QStar := decEqK

theorem c100_rank_one_counterexample :
    c100Contrast (𝟙, -𝟙) = (𝟙, -𝟙) ∧
        c100Contrast (c100Left (𝟙, -𝟙)) ≠ c100Left (c100Contrast (𝟙, -𝟙)) := by
    decide +kernel

theorem c100_symmetric_input (d t : QStar) (n : TreeN) :
    ∀ j : Bool, UnaryPath.iterate (c100Step [false,true] d) n (fun _ => t) j =
        c100Pow (𝟙 + -(d*(𝟙+𝟙))) n * t := by
    have hs : sumL [false,true] (fun _ => t) = c99Count [false,true]*t := c99_sum_const _ _
    rw [c100_iterate [false,true] d t _ hs n]
    intro j
    unfold c100Mode
    change t + (c100Pow (𝟙 + -(d*(𝟙+𝟙))) n + -𝟙)*t = _
    rw [right_distrib, neg_mul, one_mul, add_comm _ (-t), ← add_assoc, add_neg_cancel, zero_add]

theorem c100_persistent_actual_contrast (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (hp : TreeN.PathLT (Word.depth L) (r248Arity k))
    {i j : Child (r248Arity k)} (hi : InL i L) (hj : InL j L) (hne : i ≠ j) :
    ∃ f : Child (r248Arity k) → QStar, sumL L f = 𝟘 ∧
        C o k L f ≠ omegaHaarCompletion_zero o ∧
        ∀ n : TreeN, UnaryPath.iterate (c100ActualStep o k L) n (C o k L f) = C o k L f := by
    obtain ⟨f,hs,hz⟩ := c99_proper_contrast_witness o k L hL hp hi hj hne
    refine ⟨f,hs,hz,?_⟩
    intro n
    rw [c100_actual_iterate o k L hL, c100_contrast_fixed L _ f hs]

end LocalStar.Rootless
