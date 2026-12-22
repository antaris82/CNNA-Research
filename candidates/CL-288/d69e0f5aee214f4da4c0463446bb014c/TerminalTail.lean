import TreeAnalysis.RealOrderApartness
import TreeAnalysis.RationalOrder

open CSR CRing TField TOField
namespace CNNA.TerminalTail
local notation "F" => TreeR QStar

def Locked (l r s : F) : Prop := r+s < l ∨ l+s < r

theorem locked_iff_all_completions (l r s : F) (hs : 𝟘 ≤ s) :
        Locked l r s ↔
        (∀ i j : F, 𝟘 ≤ i → 𝟘 ≤ j → i+j=s → r+j < l+i) ∨
        (∀ i j : F, 𝟘 ≤ i → 𝟘 ≤ j → i+j=s → l+i < r+j) := by
    constructor
    · intro h
      rcases h with hl | hr
      · left
        intro i j hi hj he
        have hj' := TreeR.add_le_add_right j hi
        rw [zero_add,he] at hj'
        have hi' := TreeR.add_le_add_left l hi
        rw [add_zero] at hi'
        exact TreeR.lt_of_lt_of_le
            (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left r hj') hl) hi'
      · right
        intro i j hi hj he
        have hi' := TreeR.add_le_add_left i hj
        rw [add_zero,he] at hi'
        have hj' := TreeR.add_le_add_left r hj
        rw [add_zero] at hj'
        exact TreeR.lt_of_lt_of_le
            (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left l hi') hr) hj'
    · intro h
      rcases h with hl | hr
      · left
        have hh := hl 𝟘 s (TreeR.le_refl _) hs (zero_add _)
        rwa [add_zero] at hh
      · right
        have hh := hr s 𝟘 hs (TreeR.le_refl _) (add_zero _)
        rwa [add_zero] at hh

theorem margin_survives (d s g : F) (h : s < d) (hg : d+ -s ≤ g) :
        𝟘 < g := by
    have hh := TreeR.add_lt_add_right (-s) h
    rw [add_neg_cancel] at hh
    exact TreeR.lt_of_lt_of_le hh hg

theorem decide_from_gap (d s g δ : F) (hg : δ ≤ g) (ht : g ≤ d+s)
        (hs : s+s < δ) : s < d := by
    have hh := TreeR.lt_of_lt_of_le hs (TreeR.le_trans hg ht)
    have hh' := TreeR.add_lt_add_right (-s) hh
    rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh'

theorem stable_under_refinement (d s g δ ε : F) (hg : δ ≤ g)
        (ht : g ≤ d+s+ε) (hs : s+s+ε < δ) : s < d := by
    have hh := TreeR.add_lt_add_right (-ε) (TreeR.lt_of_lt_of_le hs (TreeR.le_trans hg ht))
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact decide_from_gap d s (d+s) (d+s) (TreeR.le_refl _) (TreeR.le_refl _) hh

theorem swap_fixed_no_lock (l r s : F) (he : l = r) (hs : 𝟘 ≤ s) :
        ¬ Locked l r s := by
    subst r
    have hh := TreeR.add_le_add_left l hs
    rw [add_zero] at hh
    intro h
    exact h.elim (TreeR.not_lt_of_le hh) (TreeR.not_lt_of_le hh)

def orbit {S : Type} (step : S → S) (x : S) : TreeN → S
    | [] => x
    | _::n => step (orbit step x n)

theorem swap_fixed_orbit {S : Type} (step swap : S → S) (x : S)
        (he : swap x = x) (hc : ∀ y, swap (step y) = step (swap y)) (n : TreeN) :
        swap (orbit step x n) = orbit step x n := by
    induction n with
    | nil => exact he
    | cons a n ih =>
      change swap (step (orbit step x n)) = step (orbit step x n)
      rw [hc,ih]

theorem symmetric_orbit_no_lock {S : Type} (step swap : S → S) (x : S)
        (he : swap x = x) (hc : ∀ y, swap (step y) = step (swap y))
        (left right reserve : S → F) (hr : ∀ y, left (swap y) = right y)
        (hs : ∀ y, 𝟘 ≤ reserve y) (n : TreeN) :
        ¬ Locked (left (orbit step x n)) (right (orbit step x n)) (reserve (orbit step x n)) := by
    have hh := hr (orbit step x n)
    rw [swap_fixed_orbit step swap x he hc n] at hh
    exact swap_fixed_no_lock _ _ _ hh (hs _)

end CNNA.TerminalTail
