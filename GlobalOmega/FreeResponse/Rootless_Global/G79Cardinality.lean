import Rootless_Global.G15FiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaListCount_appL {α : Type} (L R : List α) :
    countL (appL L R) = countL L + countL R := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change TreeN.succ (countL (appL xs R)) =
        TreeN.succ (countL xs + countL R)
      rw [ih]

theorem omegaListCount_nonempty {α : Type} (L : List α)
    (hne : ∃ x, InL x L) : TreeN.PathLT TreeN.zero (countL L) := by
  cases L with
  | nil =>
      obtain ⟨x, hx⟩ := hne
      exact hx.elim
  | cons x xs =>
      exact TreeN.zero_lt_succ (countL xs)

theorem omegaListCount_eq_of_same_members {α : Type} [DecidableEq α]
    (L R : List α) (hL : NodupL L) (hR : NodupL R)
    (hsame : ∀ x, InL x L ↔ InL x R) :
    countL L = countL R := by
  apply TOField.natCast_injective (K := QStar)
  calc
    natCast (K := QStar) (countL L) = sumL L (fun _ => (𝟙 : QStar)) :=
      (omegaFiniteSumOnes L).symm
    _ = sumL R (fun _ => (𝟙 : QStar)) :=
      sumL_perm hL hR hsame (fun _ => (𝟙 : QStar))
    _ = natCast (K := QStar) (countL R) := omegaFiniteSumOnes R

theorem omegaListCount_strict_of_disjoint_union {α : Type} [DecidableEq α]
    (L R H : List α)
    (hL : NodupL L) (hR : NodupL R) (hH : NodupL H)
    (hdisjoint : ∀ x, InL x L → InL x R → False)
    (hRne : ∃ x, InL x R)
    (hsame : ∀ x, InL x H ↔ InL x (appL L R)) :
    TreeN.PathLT (countL L) (countL H) := by
  have hLR : NodupL (appL L R) := nodup_appL_of_disj L R hL hR hdisjoint
  have hcount : countL H = countL (appL L R) :=
    omegaListCount_eq_of_same_members H (appL L R) hH hLR hsame
  rw [hcount, omegaListCount_appL]
  exact TreeN.lt_add_of_pos (omegaListCount_nonempty R hRne)

end Rootless
end LocalStar
