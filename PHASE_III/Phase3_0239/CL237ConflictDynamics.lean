import Phase3_0239.CL237StrictChoice
import Phase3_0236.CL234Alternate

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ConflictDynamics
open JoinedStar JoinedMean SharedTicks StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "I" => Child (r248Arity o)
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "C" => ContrastMemory.C p i

def cost (x : H) := E (C x)

theorem maximal (x : H) : cost p i x = E x ↔ M x = Z := by
  have he := ContrastMemory.split_energy p i x
  constructor
  · intro hm
    unfold cost at hm
    rw [hm] at he
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_self]
    exact CRing.add_right_cancel (he.trans (zero_add _).symm)
  · intro hm
    rw [hm,← omegaHaarCompletion_pair_self p (Z),omegaHaarCompletion_pair_zero_right,zero_add] at he
    exact he

theorem no_release (x : H) (h : M x = Z) :
    (cost p i (U x) = E x ∧ cost p i (V x) = E x) ↔
    ∀ w, cost p i (Alternate.execute p i x w) = E x := by
  have hu (z : H) : E (U z) = E z := by
    rw [← omegaHaarCompletion_pair_self,StrictChoice.upper_pair,omegaHaarCompletion_pair_self]
  have hv (z : H) : E (V z) = E z := by
    rw [← omegaHaarCompletion_pair_self,StrictChoice.lower_pair,omegaHaarCompletion_pair_self]
  constructor
  · rintro ⟨ha,hb⟩ w
    have d : Alternate.Dark p i x :=
      ⟨h,(maximal p i _).mp (ha.trans (hu x).symm),(maximal p i _).mp (hb.trans (hv x).symm)⟩
    refine ((maximal p i _).mpr (Alternate.hidden p i x d w).1).trans ?_
    induction w with
    | nil => rfl
    | cons j w ih =>
      cases j
      · exact (hu _).trans ih
      · exact (hv _).trans ih
  · exact fun g => ⟨g [false],g [true]⟩

theorem blocked (w : List Bool) :
    cost p i (Alternate.execute p i (y p i) w) = 𝟙 := by
  have ey : E (y p i) = 𝟙 := by rw [← omegaHaarCompletion_pair_self,y_unit]
  have hh := StrictChoice.tie p i
  apply Eq.trans _ ey
  apply (no_release p i (y p i) (JoinedMean.erased p i)).mp _ w
  rw [ey]
  exact ⟨hh.2.1,hh.2.2⟩

theorem constant_on_six (f : H → H) (g : H → F)
    (period : ∀ x, f (f (f (f (f (f x))))) = x)
    (decrease : ∀ x, g (f x) ≤ g x) (x : H) : g (f x) = g x := by
  apply TreeR.le_antisymm (decrease x)
  have he := TreeR.le_trans (decrease (f (f (f (f (f x))))))
    (TreeR.le_trans (decrease (f (f (f (f x)))))
    (TreeR.le_trans (decrease (f (f (f x))))
    (TreeR.le_trans (decrease (f (f x))) (decrease (f x)))))
  rw [period] at he
  exact he

theorem no_common_descent (g : H → F)
    (hu : ∀ x, g (U x) ≤ g x) (hv : ∀ x, g (V x) ≤ g x)
    (x : H) (w : List Bool) : g (Alternate.execute p i x w) = g x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    cases j
    · exact (constant_on_six p U g (first_square p) hu _).trans ih
    · exact (constant_on_six p V g (second_square p i) hv _).trans ih

end LocalStar.Rootless.ConflictDynamics
