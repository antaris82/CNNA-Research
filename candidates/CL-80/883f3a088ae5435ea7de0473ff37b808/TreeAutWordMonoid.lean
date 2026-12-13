import TreeFoundation.AutomorphismCounterexample
import Foundation.WordAlgebra

open ListOps Word LocalStar.WordAlg

namespace RayAutomorphism.TreeAut

variable {α : Type}

def firstLetter (T : TreeAut α) (a : α) : α :=
  match T.toFun [a] with
  | [] => a
  | b :: _ => b

def firstLetterInv (T : TreeAut α) (a : α) : α :=
  match T.invFun [a] with
  | [] => a
  | b :: _ => b

theorem toFun_singleton (T : TreeAut α) (a : α) : T.toFun [a] = [T.firstLetter a] := by
  have hp := T.map_parent root [a] ⟨a, rfl⟩
  rw [T.map_root] at hp
  obtain ⟨b, hb⟩ := hp
  unfold firstLetter
  rw [show T.toFun [a] = [b] from hb]

theorem invFun_singleton (T : TreeAut α) (a : α) : T.invFun [a] = [T.firstLetterInv a] := by
  have hp : IsParent (T.toFun root) (T.toFun (T.invFun [a])) := by
    rw [T.map_root, T.right_inv]
    exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := T.reflect_parent root (T.invFun [a]) hp
  unfold firstLetterInv
  rw [show T.invFun [a] = [b] from hb]

theorem firstLetterInv_firstLetter (T : TreeAut α) (a : α) :
    T.firstLetterInv (T.firstLetter a) = a := by
  have h := T.left_inv [a]
  rw [T.toFun_singleton, T.invFun_singleton] at h
  exact List.head_eq_of_cons_eq h

theorem firstLetter_firstLetterInv (T : TreeAut α) (a : α) :
    T.firstLetter (T.firstLetterInv a) = a := by
  have h := T.right_inv [a]
  rw [T.invFun_singleton, T.toFun_singleton] at h
  exact List.head_eq_of_cons_eq h

theorem isHom_iff_mapL_firstLetter (T : TreeAut α) :
    IsHom (wordMonoid α) (wordMonoid α) T.toFun ↔
      ∀ w, T.toFun w = mapL T.firstLetter w := by
  constructor
  · intro h w
    rw [mapL_eq_lift]
    exact lift_unique (wordMonoid α) (fun a => [T.firstLetter a]) T.toFun h T.toFun_singleton w
  · intro h
    refine ⟨T.map_root, fun u v => ?_⟩
    change T.toFun (appL u v) = appL (T.toFun u) (T.toFun v)
    rw [h (appL u v), h u, h v, mapL_appL]

theorem isHom_iff_alphabet_permutation (T : TreeAut α) :
    IsHom (wordMonoid α) (wordMonoid α) T.toFun ↔
      ∃ (σ τ : α → α), (∀ a, τ (σ a) = a) ∧ (∀ a, σ (τ a) = a) ∧
        ∀ w, T.toFun w = mapL σ w := by
  constructor
  · intro h
    exact ⟨T.firstLetter, T.firstLetterInv, T.firstLetterInv_firstLetter,
      T.firstLetter_firstLetterInv, T.isHom_iff_mapL_firstLetter.mp h⟩
  · intro h
    obtain ⟨σ, _, _, _, hσ⟩ := h
    refine ⟨T.map_root, fun u v => ?_⟩
    change T.toFun (appL u v) = appL (T.toFun u) (T.toFun v)
    rw [hσ (appL u v), hσ u, hσ v, mapL_appL]

theorem alphabet_permutation_realizes_wordHom (σ τ : α → α)
    (hτσ : ∀ a, τ (σ a) = a) (hστ : ∀ a, σ (τ a) = a) :
    ∃ T : TreeAut α, IsHom (wordMonoid α) (wordMonoid α) T.toFun ∧
      ∀ w, T.toFun w = mapL σ w := by
  let P : LevelPerm α := ⟨fun _ => σ, fun _ => τ, fun _ => hτσ, fun _ => hστ⟩
  let T := treeAut P
  have hw (w : Word α) : T.toFun w = mapL σ w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change σ a :: T.toFun w = σ a :: mapL σ w
      exact congrArg (List.cons (σ a)) ih
  exact ⟨T, T.isHom_iff_alphabet_permutation.mpr ⟨σ, τ, hτσ, hστ, hw⟩, hw⟩

theorem alphabet_permutation_unique (T : TreeAut α) (σ : α → α)
    (h : ∀ w, T.toFun w = mapL σ w) (a : α) : σ a = T.firstLetter a := by
  have h₁ : T.toFun [a] = [σ a] := h [a]
  rw [T.toFun_singleton] at h₁
  exact (List.head_eq_of_cons_eq h₁).symm

theorem subtreeSwapAut_not_wordHom [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ¬ IsHom (wordMonoid α) (wordMonoid α) (subtreeSwapAut a b).toFun := by
  intro h
  have hh := h.2 [a] [a]
  change subtreeSwap a b [a, a] = [a, a] at hh
  rw [subtreeSwap_aa] at hh
  exact hab (List.head_eq_of_cons_eq hh).symm

end RayAutomorphism.TreeAut
