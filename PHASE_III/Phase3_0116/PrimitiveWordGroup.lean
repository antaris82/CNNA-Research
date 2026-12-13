import Phase3_0113.FixedArityWords
import Phase3_0115.FutureObservation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3dnReverseWord : List OmegaHaarAnchorIndex → List OmegaHaarAnchorIndex
  | [] => []
  | a :: w => appL (p3dnReverseWord w) [a]

def p3dnRestrictedFutureEqual (R L : R185Region)
    (F G : R181ResponseExpr → TreeR QStar) : Prop :=
  ∀ w X, (∀ a, InL a w → L a) → r185RegionExpr R X →
    F (p3dmPullWord w X) = G (p3dmPullWord w X)

theorem p3dn_restricted_future_step (R L : R185Region)
    (F G : R181ResponseExpr → TreeR QStar) (h : p3dnRestrictedFutureEqual R L F G)
    (a : OmegaHaarAnchorIndex) (ha : L a) :
    p3dnRestrictedFutureEqual R L (fun X => F (cnnaPrimitivePullback a X))
      (fun X => G (cnnaPrimitivePullback a X)) := by
  intro w X hw hX
  apply h (a :: w) X _ hX
  intro b hb
  cases hb with
  | inl he => exact he.symm ▸ ha
  | inr ht => exact hw b ht

theorem p3dn_restricted_future_mono (R L M : R185Region)
    (F G : R181ResponseExpr → TreeR QStar) (h : p3dnRestrictedFutureEqual R M F G)
    (hLM : ∀ a, L a → M a) : p3dnRestrictedFutureEqual R L F G := by
  intro w X hw hX
  exact h w X (fun a ha => hLM a (hw a ha)) hX

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "ev" => r181ResponseEval g
local notation "W" => p3dkPrimitiveWordExpr

theorem p3dn_word_append (w v : List OmegaHaarAnchorIndex) (x : H) :
    ev (W (appL w v)) x = ev (W w) (ev (W v) x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ev (r186ReflectionExpr a) (ev (W (appL w v)) x) =
      ev (r186ReflectionExpr a) (ev (W w) (ev (W v) x))
    rw [ih]

theorem p3dn_reverse_left_inverse (w : List OmegaHaarAnchorIndex) (x : H) :
    ev (W (p3dnReverseWord w)) (ev (W w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change ev (W (appL (p3dnReverseWord w) [a]))
      (ev (r186ReflectionExpr a) (ev (W w) x)) = x
    rw [p3dn_word_append]
    change ev (W (p3dnReverseWord w))
      (ev (r186ReflectionExpr a) (ev (r186ReflectionExpr a) (ev (W w) x))) = x
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,omegaHaarCompletion_reflection_involution]
    exact ih x

theorem p3dn_reverse_right_inverse (w : List OmegaHaarAnchorIndex) (x : H) :
    ev (W w) (ev (W (p3dnReverseWord w)) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change ev (r186ReflectionExpr a)
      (ev (W w) (ev (W (appL (p3dnReverseWord w) [a])) x)) = x
    rw [p3dn_word_append,ih]
    change ev (r186ReflectionExpr a) (ev (r186ReflectionExpr a) x) = x
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,omegaHaarCompletion_reflection_involution]

theorem p3dn_word_pair_inverse (w : List OmegaHaarAnchorIndex) (x y : H) :
    B (ev (W w) x) y = B x (ev (W (p3dnReverseWord w)) y) := by
  calc
    _ = B (ev (W w) x) (ev (W w) (ev (W (p3dnReverseWord w)) y)) := by
      rw [p3dn_reverse_right_inverse]
    _ = _ := p3dk_primitive_word_pair g w x _

theorem p3dn_pullword_eval (w : List OmegaHaarAnchorIndex) (X : R181ResponseExpr) (x : H) :
    ev (p3dmPullWord w X) x =
      ev (W w) (ev X (ev (W (p3dnReverseWord w)) x)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change ev (r186ReflectionExpr a) (ev (p3dmPullWord w X) (ev (r186ReflectionExpr a) x)) =
      ev (r186ReflectionExpr a) (ev (W w) (ev X (ev (W (appL (p3dnReverseWord w) [a])) x)))
    rw [ih,p3dn_word_append] <;> rfl

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dnReverseWord
#print axioms LocalStar.Rootless.p3dnRestrictedFutureEqual
#print axioms LocalStar.Rootless.p3dn_restricted_future_step
#print axioms LocalStar.Rootless.p3dn_restricted_future_mono
#print axioms LocalStar.Rootless.p3dn_word_append
#print axioms LocalStar.Rootless.p3dn_reverse_left_inverse
#print axioms LocalStar.Rootless.p3dn_reverse_right_inverse
#print axioms LocalStar.Rootless.p3dn_word_pair_inverse
#print axioms LocalStar.Rootless.p3dn_pullword_eval
