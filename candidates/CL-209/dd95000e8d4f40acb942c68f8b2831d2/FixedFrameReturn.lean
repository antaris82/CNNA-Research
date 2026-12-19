import Phase3_0116.PrimitiveWordGroup
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.FixedFrameReturn
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "D" => r86C_haarDist
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair

def evalWord (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) : H p :=
  r181ResponseEval p (p3dkPrimitiveWordExpr w) x

def returnedWord (w v : List OmegaHaarAnchorIndex) : List OmegaHaarAnchorIndex :=
  appL (p3dnReverseWord w) (appL v w)

theorem returned_eval (p : N) (w v : List OmegaHaarAnchorIndex) (x : H p) :
    evalWord p (returnedWord w v) x =
      evalWord p (p3dnReverseWord w) (evalWord p v (evalWord p w x)) := by
  unfold returnedWord evalWord
  rw [p3dn_word_append,p3dn_word_append]

theorem eval_undo (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) :
    evalWord p w (evalWord p (p3dnReverseWord w) x) = x :=
  p3dn_reverse_right_inverse p w x

theorem word_distance (p : N) (w : List OmegaHaarAnchorIndex) (x y : H p) :
    D p (evalWord p w x) (evalWord p w y) = D p x y := by
  have he (u v : H p) : E p (omegaHaarCompletion_difference p u v) =
      (B p u u + -B p u v) + -(B p v u + -B p v v) := by
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right]
  unfold r86C_haarDist r85D_energyNorm
  rw [he,he]
  simp only [evalWord,p3dk_primitive_word_pair]

theorem return_error (p : N) (w v : List OmegaHaarAnchorIndex)
    (S G : H p → H p) (x y : H p) (a b c : F)
    (hy : S y = G (S x))
    (hstart : D p (evalWord p w x) (S x) ≤ a)
    (hmid : D p (evalWord p v (S x)) (G (S x)) ≤ b)
    (hend : D p (S y) (evalWord p w y) ≤ c) :
    D p (evalWord p (returnedWord w v) x) y ≤ (a+b)+c := by
  have hfirst : D p (evalWord p v (evalWord p w x)) (evalWord p v (S x)) ≤ a := by
    rw [word_distance]
    exact hstart
  have h₀ := TreeR.le_trans
    (r87C_haarDist_triangle p (evalWord p v (evalWord p w x)) (evalWord p v (S x)) (G (S x)))
    (TreeR.add_le_add hfirst hmid)
  have hlast : D p (G (S x)) (evalWord p w y) ≤ c := by rw [← hy]; exact hend
  have h := TreeR.le_trans
    (r87C_haarDist_triangle p (evalWord p v (evalWord p w x)) (G (S x)) (evalWord p w y))
    (TreeR.add_le_add h₀ hlast)
  rw [← word_distance p w (evalWord p (returnedWord w v) x) y, returned_eval, eval_undo]
  exact h

theorem return_uniform_unit (p : N) (w v : List OmegaHaarAnchorIndex)
    (S G : H p → H p) (x y : H p) (η ε : F)
    (hS : ∀ z, E p (S z) = E p z) (hG : ∀ z, E p (G z) = E p z)
    (hy : S y = G (S x)) (hx : E p x ≤ 𝟙)
    (htrans : ∀ z, E p z ≤ 𝟙 → D p (evalWord p w z) (S z) ≤ η)
    (hmid : D p (evalWord p v (S x)) (G (S x)) ≤ ε) :
    D p (evalWord p (returnedWord w v) x) y ≤ (η+ε)+η := by
  have he : E p y = E p x := by rw [← hS y,hy,hG,hS]
  have hr := htrans y (he ▸ hx)
  rw [r87C_haarDist_comm] at hr
  exact return_error p w v S G x y η ε η hy (htrans x hx) hmid hr

theorem return_exact_middle (p : N) (w v : List OmegaHaarAnchorIndex)
    (S : H p → H p) (x y : H p) (η : F)
    (hS : ∀ z, E p (S z) = E p z)
    (hy : S y = evalWord p v (S x)) (hx : E p x ≤ 𝟙)
    (htrans : ∀ z, E p z ≤ 𝟙 → D p (evalWord p w z) (S z) ≤ η) :
    D p (evalWord p (returnedWord w v) x) y ≤ η+η := by
  have hV (z : H p) : E p (evalWord p v z) = E p z := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact p3dk_primitive_word_pair p v z z
  have hmid : D p (evalWord p v (S x)) (evalWord p v (S x)) ≤ 𝟘 := by
    rw [(r86C_haarDist_zero_iff p _ _).2 rfl]
    exact TreeR.le_refl _
  have h := return_uniform_unit p w v S (evalWord p v) x y η 𝟘 hS hV hy hx htrans hmid
  rwa [add_zero] at h

private theorem cut_count_append (w v : List OmegaHaarAnchorIndex) :
    LocalStar.countL (appL w v) = LocalStar.countL w + LocalStar.countL v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change TreeN.succ (LocalStar.countL (appL w v)) =
        TreeN.succ (LocalStar.countL w + LocalStar.countL v)
      rw [ih]

theorem reverse_cost (w : List OmegaHaarAnchorIndex) :
    LocalStar.countL (p3dnReverseWord w) = LocalStar.countL w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [p3dnReverseWord, cut_count_append, ih]
      change LocalStar.countL w + TreeN.one = TreeN.one + LocalStar.countL w
      exact TreeN.add_comm _ _

theorem return_cost (w v : List OmegaHaarAnchorIndex) :
    LocalStar.countL (returnedWord w v) =
      (LocalStar.countL w + LocalStar.countL w) + LocalStar.countL v := by
  rw [returnedWord, cut_count_append, cut_count_append, reverse_cost,
    TreeN.add_comm (LocalStar.countL v), ← TreeN.add_assoc]
end LocalStar.Rootless.FixedFrameReturn
#print axioms LocalStar.Rootless.FixedFrameReturn.returned_eval
#print axioms LocalStar.Rootless.FixedFrameReturn.eval_undo
#print axioms LocalStar.Rootless.FixedFrameReturn.word_distance
#print axioms LocalStar.Rootless.FixedFrameReturn.return_error
#print axioms LocalStar.Rootless.FixedFrameReturn.return_uniform_unit
#print axioms LocalStar.Rootless.FixedFrameReturn.return_exact_middle
#print axioms LocalStar.Rootless.FixedFrameReturn.reverse_cost
#print axioms LocalStar.Rootless.FixedFrameReturn.return_cost
