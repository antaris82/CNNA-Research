import Phase3_0231.CL229OtherPower

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.RowSignGap

open StarCompression StarStride OtherRoot OtherPower

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "D" => r73HaarSqDist
local notation "t" => omegaRealTwo

def four : F := t+t

def witness (p u : N) (n : TreeN) : H p := U p (u,r248Arity n)

theorem power_pair (p u : N) (n m r : TreeN) (x y : H p) :
    B p (power p u n m r x) (power p u n m r y) = B p x y := by
  unfold power
  rw [r73_haarPair_rebase,StarTail.orbit_pair,r73_haarPair_rebase]

theorem omitted_power (p u : N) (n m r : TreeN) :
    power p u n m r (witness p u n) = witness p u n := by
  unfold power witness
  rw [RootLayer.rebase_unit,orbit_fixed u n m r _ (RootLayer.omitted_fixed u n m _ (TreeN.lt_irrefl _)),
    RootLayer.rebase_unit]

theorem witness_exact (p u : N) (n m r : TreeN) :
    E p (witness p u n) = 𝟙 ∧
      D p (power p u n m r (witness p u n)) (SignMask.flip p (SignMask.row u) (witness p u n)) = four := by
  constructor
  · rw [← omegaHaarCompletion_pair_self,witness,r163EdgeUnit_pair_self]
  · rw [omitted_power,witness,SignMask.edge,
      ite_eq_left (show SignMask.row u (u,r248Arity n).fst = true from decide_eq_true rfl)]
    exact SignMask.unit_gap p _

private theorem to_zero (p : N) (x : H p) : D p x (Z p) = E p x := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

theorem global_upper (p u : N) (n m r : TreeN) (x : H p) :
    D p (power p u n m r x) (SignMask.flip p (SignMask.row u) x) ≤ t*E p x + t*E p x := by
  have h := p3j_sqdist_triangle_bound p (power p u n m r x) (Z p) (SignMask.flip p (SignMask.row u) x)
  rw [SignMask.sq_symm p (Z p),to_zero,to_zero,← omegaHaarCompletion_pair_self,
    ← omegaHaarCompletion_pair_self,power_pair,SignMask.pair,omegaHaarCompletion_pair_self] at h
  exact h

theorem optimal_uniform_iff (p u : N) (n m r : TreeN) (b : F) :
    (∀ x, E p x ≤ 𝟙 →
      D p (power p u n m r x) (SignMask.flip p (SignMask.row u) x) ≤ b) ↔ four ≤ b := by
  constructor
  · intro h
    obtain ⟨he,hd⟩ := witness_exact p u n m r
    have hu := h (witness p u n) (by rw [he]; exact TreeR.le_refl _)
    rwa [hd] at hu
  · intro hb x hx
    apply TreeR.le_trans (global_upper p u n m r x)
    have hh := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hx
    rw [mul_one] at hh
    exact TreeR.le_trans (TreeR.add_le_add hh hh) hb

end LocalStar.Rootless.RowSignGap
