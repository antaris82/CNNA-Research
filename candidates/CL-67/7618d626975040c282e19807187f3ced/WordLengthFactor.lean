import LocalStar.UnaryUniversalProperty
import LocalStar.WordPrerequisites

open TreeN ListOps Word

namespace LocalStar.UnaryUniversal

open WordAlg

private theorem constantLift_eq_pathSum {α M : Type} (N : MonoidData M) (m : M)
    (w : Word α) : lift N (fun _ => m) w = treeNLift N m (pathSum w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Word.pathSum_cons]
    change N.op m (lift N (fun _ => m) w) = N.op m (treeNLift N m (pathSum w))
    rw [ih]

theorem wordEval_eq_treeNLift_pathSum {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (hf : IsHom (wordMonoid α) N f)
    (ha : ∀ a, f [a] = f [a₀]) (w : Word α) :
    f w = treeNLift N (f [a₀]) (pathSum w) :=
  (lift_unique N (fun _ => f [a₀]) f hf ha w).trans (constantLift_eq_pathSum N _ w)

theorem wordEval_factors_pathSum_iff {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (hf : IsHom (wordMonoid α) N f) :
    Info.Factors pathSum f ↔ ∀ a, f [a] = f [a₀] := by
  constructor
  · intro h a
    exact h [a] [a₀] rfl
  · intro ha u v huv
    rw [wordEval_eq_treeNLift_pathSum N a₀ f hf ha u,
        wordEval_eq_treeNLift_pathSum N a₀ f hf ha v, huv]

theorem wordEval_pathSum_factor_unique {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (g : TreeN → M)
    (hg : IsHom WordPre.treeNMonoid N g)
    (h : ∀ w, f w = g (pathSum w)) (n : TreeN) :
    g n = treeNLift N (f [a₀]) n :=
  treeNLift_unique N _ g hg.1 hg.2 (h [a₀]).symm n

end LocalStar.UnaryUniversal
