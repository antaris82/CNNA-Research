import Phase3_0224.CL222SharedTicks
import Phase3_0225.CL223MeanProjection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.JoinedMean
open MeanProjection MeanResponse JoinedStar SharedTicks

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

variable (p : N) (i : I)

theorem actual : Projects p (first p) (second p i) :=
  projection p _ _ (first_square p) (second_square p i) (first_self p) (second_self p i)
    (residual_fixed p i)

def keep := M p (first p) (second p i)

theorem erased : keep p i (y p i) = Z p := by
  unfold keep M first second
  rw [y_first,y_second]
  unfold mean weighted
  rw [omegaHaarCompletion_add_comm]
  exact (opposite p (y p i)).1

theorem retained : keep p i (z p i) = z p i :=
  ((actual p i).fixed _).mpr ⟨z_first p i,z_second p i⟩

theorem selected : keep p i (probe p i) = z p i := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  unfold keep probe
  rw [(actual p i).self,omegaHaarCompletion_pair_add_right,
    ← (actual p i).self,← (actual p i).self]
  change B p u (keep p i (y p i)) + B p u (keep p i (z p i)) = _
  rw [erased,retained,omegaHaarCompletion_pair_zero_right,zero_add]

theorem energies :
    E p (probe p i) = 𝟙 + 𝟙 ∧ E p (keep p i (probe p i)) = 𝟙 := by
  rw [selected,← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    probe,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,y_unit,z_unit,omegaHaarCompletion_pair_comm p (z p i) (y p i),
    y_z_orthogonal,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

theorem stops (x : H p) : keep p i (keep p i x) = keep p i x :=
  (actual p i).idem x

def Stable (x : H p) : Prop := first p x = x ∧ second p i x = x

theorem agrees (x : H p) : first p x = second p i x ↔ Stable p i x := by
  constructor
  · intro h
    apply (product_fixed p _ _ (actual p i) x).mp
    rw [← h,first_square]
  · intro h
    exact h.1.trans h.2.symm

theorem conserved_read (u : H p) :
    (∀ x, B p u (first p (second p i x)) = B p u x) ↔ Stable p i u := by
  constructor
  · intro h
    apply (product_fixed p _ _ (actual p i) u).mp
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [first_self,second_self,← (competition p i w).1,
      omegaHaarCompletion_pair_comm,h,omegaHaarCompletion_pair_comm]
  · intro h x
    rw [first_self,h.1,second_self,h.2]

theorem output_stable (x : H p) : Stable p i (keep p i x) :=
  ((actual p i).fixed _).mp (stops p i x)

theorem read (x u : H p) (h : Stable p i u) : B p u (keep p i x) = B p u x := by
  unfold keep
  rw [(actual p i).self,((actual p i).fixed u).mpr h]

theorem unique (x w : H p) :
    w = keep p i x ↔ Stable p i w ∧ ∀ u, Stable p i u → B p u w = B p u x := by
  constructor
  · rintro rfl
    exact ⟨output_stable p i x,read p i x⟩
  · rintro ⟨hw,hh⟩
    apply omegaHaarCompletion_pair_ext p
    intro u
    unfold keep
    rw [(actual p i).self]
    change _ = B p (keep p i u) x
    rw [← hh _ (output_stable p i u)]
    exact (congrArg (B p u) (((actual p i).fixed w).mpr hw).symm).trans
      ((actual p i).self u w)

end LocalStar.Rootless.JoinedMean
