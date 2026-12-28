import Phase3_0116.PrimitiveWordGroup
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless.PrimitiveConjugateMark

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Cut" => OmegaHaarAnchorIndex
local notation "dist" => r86C_haarDist
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "W" => p3dkPrimitiveWordExpr
local notation "rev" => p3dnReverseWord

def run (p : N) (w : List Cut) (x : H p) : H p :=
    r181ResponseEval p (W w) x

theorem run_append (p : N) (w v : List Cut) (x : H p) :
    run p (appL w v) x = run p w (run p v x) :=
    p3dn_word_append p w v x

theorem run_reverse_left (p : N) (w : List Cut) (x : H p) :
    run p (rev w) (run p w x) = x :=
    p3dn_reverse_left_inverse p w x

theorem run_reverse_right (p : N) (w : List Cut) (x : H p) :
    run p w (run p (rev w) x) = x :=
    p3dn_reverse_right_inverse p w x

theorem run_dist (p : N) (w : List Cut) (x y : H p) :
    dist p (run p w x) (run p w y) = dist p x y := by
    unfold r86C_haarDist r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,run,p3dk_primitive_word_pair]

def mark (w c : List Cut) : List Cut :=
    appL (rev c) (appL (rev w) (appL c w))

theorem mark_cancel (p : N) (w c : List Cut) (x : H p) :
    run p w (run p c (run p (mark w c) x)) = run p c (run p w x) := by
    unfold mark
    rw [run_append,run_reverse_right,run_append,run_append,run_reverse_right]

theorem mark_dist (p : N) (w c : List Cut) (x z : H p) :
    dist p (run p (mark w c) x) z =
      dist p (run p c (run p w x)) (run p w (run p c z)) := by
    rw [← run_dist p c,← run_dist p w,mark_cancel]

theorem mark_error (p : N) (w c : List Cut) (x y z u v : H p)
    (a b d e : F) (ha : dist p (run p w x) y ≤ a)
    (hb : dist p (run p c y) u ≤ b)
    (hd : dist p (run p w v) u ≤ d)
    (he : dist p (run p c z) v ≤ e) :
    dist p (run p (mark w c) x) z ≤ a + (b + (d + e)) := by
    rw [mark_dist]
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (run p c y) _)
    apply TreeR.add_le_add
    · rw [run_dist]
      exact ha
    · apply TreeR.le_trans (r87C_haarDist_triangle p _ u _)
      apply TreeR.add_le_add hb
      apply TreeR.le_trans (r87C_haarDist_triangle p _ (run p w v) _)
      apply TreeR.add_le_add
      · rw [r87C_haarDist_comm]
        exact hd
      · rw [run_dist,r87C_haarDist_comm]
        exact he


def signed (p : N) (b : Bool) (x : H p) : H p := if b then G p x else x

theorem scale_neg (p : N) (x : H p) : omegaHaarCompletion_scale p (-𝟙 : F) x = G p x := by
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]

theorem neg_twice (p : N) (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem run_signed (p : N) (w : List Cut) (b : Bool) (x : H p) :
    run p w (signed p b x) = signed p b (run p w x) := by
    cases b with
    | false => rfl
    | true =>
      change run p w (G p x) = G p (run p w x)
      rw [← scale_neg p x,← scale_neg p (run p w x)]
      exact r181ResponseEval_scale p (W w) (-𝟙 : F) x

theorem signed_dist (p : N) (b : Bool) (x y : H p) :
    dist p (signed p b x) (signed p b y) = dist p x y := by
    cases b with
    | false => rfl
    | true =>
      change dist p (G p x) (G p y) = dist p x y
      unfold r86C_haarDist r85D_energyNorm
      rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
      simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_add,neg_neg]

theorem signed_comp (p : N) (s t : Bool) (x : H p) :
    signed p s (signed p t x) = signed p (xor s t) x := by
    cases s <;> cases t
    · rfl
    · rfl
    · rfl
    · exact neg_twice p x

theorem mark_sign_error (p : N) (w c : List Cut) (x y : H p)
    (s t : Bool) (a b e : F) (ha : dist p (run p w x) y ≤ a)
    (hb : dist p (run p c y) (signed p t y) ≤ b)
    (he : dist p (run p c x) (signed p s x) ≤ e) :
    dist p (run p (mark w c) x) (signed p (xor s t) x) ≤ a + (b + (a + e)) := by
    apply mark_error p w c x y (signed p (xor s t) x) (signed p t y) (signed p t x) a b a e ha hb
    · rw [run_signed,signed_dist]
      exact ha
    · rw [run_signed]
      have hc : signed p (xor s t) (signed p s x) = signed p t x := by
        rw [signed_comp]
        cases s <;> cases t <;> rfl
      rw [← hc,signed_dist]
      exact he

end LocalStar.Rootless.PrimitiveConjugateMark
