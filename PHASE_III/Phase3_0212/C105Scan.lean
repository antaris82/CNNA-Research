import Foundation.RealListSums
import TreeAnalysis.ApartnessStrength
-- CL-105 (claim e857e0ff1e844777a4b49880232c1709): accepted candidate file candidates/CL-105/e857e0ff1e844777a4b49880232c1709/C105Scan.lean, body verbatim; integrated as native module Phase3_0212.C105Scan.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex

local notation "F" => TreeR QStar

theorem ff_ew_positive_list_sum_has_positive {ι : Type} (L : List ι) (f : ι → F)
    (h : 𝟘 < sumRL L f) : ∃ j, InL j L ∧ 𝟘 < f j := by
    induction L with
    | nil =>
        rw [sumRL_nil] at h
        exact False.elim (TreeR.lt_irrefl _ h)
    | cons i L ih =>
        rw [sumRL_cons] at h
        cases TreeR.lt_cotrans (f i) h with
        | inl hp => exact ⟨i,Or.inl rfl,hp⟩
        | inr ht =>
            have hs := TreeR.add_lt_add_right (-f i) ht
            rw [add_neg_cancel,add_comm (f i) (sumRL L f),add_assoc,add_neg_cancel,add_zero] at hs
            obtain ⟨j,hj,hp⟩ := ih hs
            exact ⟨j,Or.inr hj,hp⟩

theorem ff_ew_positive_budget_unique_support {ι : Type} [DecidableEq ι]
    (L : List ι) (hL : NodupL L) (f : ι → F)
    (h : 𝟘 < sumRL L f)
    (hp : ∀ i j, InL i L → InL j L → i ≠ j → f i*f j = 𝟘) :
    ∃ j, InL j L ∧ 𝟘 < f j ∧ f j = sumRL L f ∧
        ∀ i, InL i L → i ≠ j → f i = 𝟘 := by
    obtain ⟨j,hj,hpos⟩ := ff_ew_positive_list_sum_has_positive L f h
    have hz (i : ι) (hi : InL i L) (hne : i ≠ j) : f i = 𝟘 :=
        TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hpos) (hp j i hj hi (Ne.symm hne))
    have hsingle : NodupL [j] := ⟨fun h => h.elim,True.intro⟩
    have hsub : ∀ i, InL i [j] → InL i L := by
        intro i hi
        change i = j ∨ False at hi
        cases hi with
        | inl he => rw [he]; exact hj
        | inr hf => exact hf.elim
    have he := sumRL_sub_carrier (f := f) hsingle hL hsub
        (fun i hi hn => hz i hi (fun e => hn (Or.inl e)))
    rw [sumRL_single] at he
    exact ⟨j,hj,hpos,he,hz⟩

def ffEWFirstAbove {ι : Type} (q : ι → QStar) (t : QStar) : List ι → Option ι
    | [] => none
    | i :: L => if t < q i then some i else ffEWFirstAbove q t L

theorem ff_ew_first_above_some {ι : Type} (q : ι → QStar) (t : QStar)
    (L : List ι) (j : ι) (h : ffEWFirstAbove q t L = some j) :
    InL j L ∧ t < q j := by
    induction L with
    | nil => change none = some j at h; contradiction
    | cons i L ih =>
        by_cases ht : t < q i
        · rw [ffEWFirstAbove,ite_eq_left ht] at h
          have he := Option.some.inj h
          subst j
          exact ⟨Or.inl rfl,ht⟩
        · rw [ffEWFirstAbove,ite_eq_right ht] at h
          obtain ⟨hj,hp⟩ := ih h
          exact ⟨Or.inr hj,hp⟩

theorem ff_ew_first_above_none {ι : Type} (q : ι → QStar) (t : QStar)
    (L : List ι) (h : ffEWFirstAbove q t L = none) :
    ∀ j, InL j L → ¬ t < q j := by
    induction L with
    | nil => intro j hj; exact hj.elim
    | cons i L ih =>
        by_cases ht : t < q i
        · rw [ffEWFirstAbove,ite_eq_left ht] at h
          contradiction
        · rw [ffEWFirstAbove,ite_eq_right ht] at h
          intro j hj
          change j = i ∨ InL j L at hj
          cases hj with
          | inl he => rw [he]; exact ht
          | inr hj => exact ih h j hj


theorem ff_ew_first_above_none_of_forall {ι : Type} (q : ι → QStar) (t : QStar)
    (L : List ι) (h : ∀ i, InL i L → ¬ t < q i) : ffEWFirstAbove q t L = none := by
    induction L with
    | nil => rfl
    | cons i L ih =>
        rw [ffEWFirstAbove,ite_eq_right (h i (Or.inl rfl))]
        exact ih (fun j hj => h j (Or.inr hj))

end LocalStar.Rootless
