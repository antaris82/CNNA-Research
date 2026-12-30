import Phase3_0163.ComplementInteraction
import Rootless_Global.G603MarkedShellSpinAction

/-! The complement network fixes the sign of every operator on its energy space. -/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale

/-- A real-linear map which commutes with every parent--child complement. -/
structure ResponseSymmetry (p : N) where
  T : H p → H p
  add : ∀ x y, T (A p x y) = A p (T x) (T y)
  scale : ∀ r x, T (S p r x) = S p r (T x)
  response : ∀ (u : N) (b c : TreeN), TreeN.PathLT c (r248Arity b) →
    ∀ x, T (p3gpEdge p u b c x) = p3gpEdge p u b c (T x)

/-- Such a map commutes with every real-homogeneous operator. -/
theorem response_symmetry_fixes (p : N) (V : ResponseSymmetry p) (J : H p → H p)
    (hJ : ∀ r x, J (S p r x) = S p r (J x)) (x : H p) : V.T (J x) = J (V.T x) := by
  obtain ⟨r,hr⟩ := p3og_edge_commutant_scalar p V.T V.add V.scale V.response
  rw [hr,hr,hJ]

/-- A pairing-preserving one can turn `J` into `-J` only when `J` vanishes. -/
theorem response_symmetry_no_flip (p : N) (V : ResponseSymmetry p)
    (iso : ∀ x y, B p (V.T x) (V.T y) = B p x y) (J : H p → H p)
    (hJ : ∀ r x, J (S p r x) = S p r (J x))
    (flip : ∀ x, V.T (J x) = omegaHaarCompletion_neg p (J (V.T x))) (x : H p) : J x = Z p := by
  have h : V.T (J x) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_zero_right]
    apply r166Real_eq_neg_zero
    have h := congrArg (B p y) (flip x)
    rw [omegaHaarCompletion_pair_neg_right,← response_symmetry_fixes p V J hJ x] at h
    exact h
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_zero_right,← iso,h,omegaHaarCompletion_pair_zero_right]

end LocalStar.Rootless
