import Phase3_0212.C68GreedyGeometry
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68Drain.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps
open TreeN (PathLE PathLT)

namespace LocalStar.SComplex
open FTree Ground Energy
variable {b : TreeN}
local notation "W" => Word (Child b)
local notation "ℓ" => LocalStar.countL

def c68Load (L : List (C68Mass b)) (g : W → QStar) : QStar :=
  sumL L (fun x => x.mass * g x.vertex)

def c68Remainder (x : C68Mass b) (w : QStar) : List (C68Mass b) :=
  if h : w < x.mass then
    [⟨x.vertex,x.mass + -w,by
      have hh := add_lt_add_right (-w) h
      rw [add_neg_cancel] at hh
      exact hh⟩]
  else []

theorem c68_remainder_load (x : C68Mass b) (w : QStar) (hw : w ≤ x.mass) (g : W → QStar) :
    c68Load (c68Remainder x w) g = (x.mass + -w) * g x.vertex := by
  unfold c68Remainder
  by_cases h : w < x.mass
  · rw [dite_eq_left h]
    change (x.mass + -w) * g x.vertex + 𝟘 = _
    rw [add_zero]
  · rw [dite_eq_right h,le_antisymm hw (le_of_not_lt h),add_neg_cancel,zero_mul]
    rfl

theorem c68_remainder_vertex (x t : C68Mass b) (w : QStar) (h : InL t (c68Remainder x w)) :
    t.vertex = x.vertex := by
  unfold c68Remainder at h
  split at h
  · rcases h with rfl | h
    · rfl
    · exact h.elim
  · exact h.elim

theorem c68_remainder_count (x : C68Mass b) (w : QStar) :
    PathLE (ℓ (c68Remainder x w)) TreeN.one := by
  unfold c68Remainder
  split
  · exact TreeN.le_refl _
  · exact TreeN.zero_le _

def c68Drain (a : List (C68Mass b)) (x : C68Mass b) (z : List (C68Mass b)) (w : QStar) :
    List (C68Mass b) := appL a (appL (c68Remainder x w) z)

theorem c68_drain_load (a : List (C68Mass b)) (x : C68Mass b) (z : List (C68Mass b))
    (w : QStar) (hw : w ≤ x.mass) (g : W → QStar) :
    w*g x.vertex + c68Load (c68Drain a x z w) g = c68Load (appL a (x::z)) g := by
  unfold c68Drain c68Load
  rw [sumL_appL,sumL_appL,sumL_appL]
  change w * g x.vertex + (c68Load a g + (c68Load (c68Remainder x w) g + c68Load z g)) =
    c68Load a g + (x.mass * g x.vertex + c68Load z g)
  have ha : w + (x.mass + -w) = x.mass := by rw [add_left_comm,add_neg_cancel,add_zero]
  rw [c68_remainder_load x w hw g,add_left_comm (w * g x.vertex) (c68Load a g),
    ← add_assoc (w * g x.vertex),← right_distrib,ha]

theorem c68_drain_count (a : List (C68Mass b)) (x : C68Mass b) (z : List (C68Mass b)) (w : QStar) :
    PathLE (ℓ (c68Drain a x z w)) (ℓ (appL a (x::z))) := by
  unfold c68Drain
  rw [LocalStar.countL_appL,LocalStar.countL_appL,LocalStar.countL_appL]
  exact TreeN.add_le_add_left _ (TreeN.add_le_add_right _ (c68_remainder_count x w))

theorem c68_drain_strict_count (a : List (C68Mass b)) (x : C68Mass b) (z : List (C68Mass b)) :
    PathLT (ℓ (c68Drain a x z x.mass)) (ℓ (appL a (x::z))) := by
  unfold c68Drain c68Remainder
  rw [dite_eq_right (TOField.lt_irrefl _),LocalStar.countL_appL,LocalStar.countL_appL]
  change PathLT (ℓ a + ℓ z) (ℓ (appL a (x::z)))
  rw [LocalStar.countL_appL]
  exact TreeN.add_lt_add_left _ (TreeN.lt_succ_self _)

theorem c68_drain_old_vertex (a : List (C68Mass b)) (x : C68Mass b) (z : List (C68Mass b))
    (w : QStar) (t : C68Mass b) (h : InL t (c68Drain a x z w)) :
    ∃ u, InL u (appL a (x::z)) ∧ u.vertex = t.vertex := by
  rcases inL_appL_cases a _ h with h | h
  · exact ⟨t,inL_appL_left _ h,rfl⟩
  · rcases inL_appL_cases (c68Remainder x w) z h with h | h
    · exact ⟨x,inL_appL_right _ (Or.inl rfl),(c68_remainder_vertex x t w h).symm⟩
    · exact ⟨t,inL_appL_right _ (Or.inr h),rfl⟩

def c68Minimum (x y : QStar) : QStar := if x ≤ y then x else y

theorem c68_minimum_spec (x y : QStar) (hx : 𝟘 < x) (hy : 𝟘 < y) :
    𝟘 < c68Minimum x y ∧ c68Minimum x y ≤ x ∧ c68Minimum x y ≤ y ∧
      (c68Minimum x y = x ∨ c68Minimum x y = y) := by
  unfold c68Minimum
  by_cases h : x ≤ y
  · rw [ite_eq_left h]
    exact ⟨hx,TOField.le_refl _,h,Or.inl rfl⟩
  · rw [ite_eq_right h]
    exact ⟨hy,le_of_lt h,TOField.le_refl _,Or.inr rfl⟩

theorem c68_load_total_pos (L : List (C68Mass b)) (h : L ≠ []) :
    𝟘 < c68Load L (fun _ => 𝟙) := by
  cases L with
  | nil => exact (h rfl).elim
  | cons x L =>
    unfold c68Load
    rw [sumL_congr (g := fun t => t.mass) (fun t _ => mul_one t.mass)]
    exact sumL_pos (fun t _ => le_of_lt t.pos) (Or.inl rfl) (Ne.symm (ne_of_lt x.pos))

end LocalStar.SComplex

