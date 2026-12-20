import Phase3_0230.CL228ContrastMemory
import Phase3_0236.CL234Switch
import Phase3_0236.CL234DoubleDark

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Alternate
open StarCompression StarResonance Interleave MeanResponse JoinedMean SharedTicks JoinedStar

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "W" => W0 p
local notation "V" => W1 p i

theorem upper_neg (x : H) (h : M x = Z) : T x = G (S x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← (ContrastMemory.outputs p i x).1,← (ContrastMemory.outputs p i x).2,h,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    zero_add,zero_add,neg_neg]

theorem lower_neg (x : H) (h : M x = Z) : S x = G (T x) := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [upper_neg p i x h,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_neg_right,neg_neg]

theorem neg_zero : G Z = Z := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,CRing.neg_zero]

theorem v_neg (x : H) : V (G x) = G (V x) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]

theorem vs (x : H) : V (S x) = S (V x) := rfl
theorem wt (x : H) : W (T x) = T (W x) := rfl

def Dark (x : H) := M x = Z ∧ M (W x) = Z ∧ M (V x) = Z

theorem first_two (x : H) (h : M x = Z) (g : M (W x) = Z) : M (W (W x)) = Z := by
  rw [DoubleDark.upper p i x h g,wt,RetainedClock.first_read,g]

theorem second_two (x : H) (h : M x = Z) (g : M (V x) = Z) : M (V (V x)) = Z := by
  rw [DoubleDark.lower p i x h g,vs,RetainedClock.second_read,g]

theorem upper (x : H) (h : Dark p i x) : Dark p i (W x) := by
  refine ⟨h.2.1,first_two p i x h.1 h.2.1,?_⟩
  rw [DoubleDark.upper p i x h.1 h.2.1,upper_neg p i x h.1,v_neg,vs,
    keep_neg,RetainedClock.second_read,h.2.2,neg_zero]

theorem lower (x : H) (h : Dark p i x) : Dark p i (V x) := by
  refine ⟨h.2.2,?_,second_two p i x h.1 h.2.2⟩
  rw [DoubleDark.lower p i x h.1 h.2.2,lower_neg p i x h.1,turn_neg0,wt,
    keep_neg,RetainedClock.first_read,h.2.1,neg_zero]

def execute (x : H) : List Bool → H
  | [] => x
  | false::w => W (execute x w)
  | true::w => V (execute x w)

theorem hidden (x : H) (h : Dark p i x) (w : List Bool) : Dark p i (execute p i x w) := by
  induction w with
  | nil => exact h
  | cons b l ih =>
    cases b
    · exact upper p i _ ih
    · exact lower p i _ ih

theorem w_diff (x y : H) : W (D x y) = D (W x) (W y) := by
  change W (A x (G y)) = A _ (G _)
  have he : W (A x (G y)) = A (W x) (W (G y)) := turn_add p o TreeN.one x _
  rw [he,turn_neg0]

theorem v_diff (x y : H) : V (D x y) = D (V x) (V y) := by
  change V (A x (G y)) = A _ (G _)
  have he : V (A x (G y)) = A (V x) (V (G y)) := by
    unfold W1
    rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]
  rw [he,v_neg]

theorem run_diff (x y : H) (w : List Bool) :
    execute p i (D x y) w = D (execute p i x w) (execute p i y w) := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [execute,ih,w_diff]; rfl
    · rw [execute,ih,v_diff]; rfl

theorem dark_iff (x y : H) : M (D x y) = Z ↔ M x = M y := by
  change M (A x (G y)) = Z ↔ _
  rw [keep_add,keep_neg]
  exact omegaHaarCompletion_difference_zero_iff p _ _

theorem future (x y : H) (h : Dark p i (D x y)) (w : List Bool) :
    M (execute p i x w) = M (execute p i y w) := by
  rw [← dark_iff,← run_diff]
  exact (hidden p i _ h w).1

theorem parent_child (x y : H) (h : M x = M y) (g : M (W x) = M (W y))
    (l : M (V (W x)) = M (V (W y))) (w : List Bool) :
    M (execute p i (V (W x)) w) = M (execute p i (V (W y)) w) := by
  apply future
  rw [← v_diff,← w_diff]
  apply lower
  have hh := (dark_iff p i _ _).mpr h
  have hg : M (W (D x y)) = Z := by rw [w_diff,dark_iff,g]
  exact ⟨hg,first_two p i _ hh hg,by rw [w_diff,v_diff,dark_iff,l]⟩

theorem child_parent (x y : H) (h : M x = M y) (g : M (V x) = M (V y))
    (l : M (W (V x)) = M (W (V y))) (w : List Bool) :
    M (execute p i (W (V x)) w) = M (execute p i (W (V y)) w) := by
  apply future
  rw [← w_diff,← v_diff]
  apply upper
  have hh := (dark_iff p i _ _).mpr h
  have hg : M (V (D x y)) = Z := by rw [v_diff,dark_iff,g]
  exact ⟨hg,by rw [v_diff,w_diff,dark_iff,l],second_two p i _ hh hg⟩

end LocalStar.Rootless.Alternate
