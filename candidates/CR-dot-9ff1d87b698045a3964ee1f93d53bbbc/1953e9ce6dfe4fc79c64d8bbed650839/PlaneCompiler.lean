import ConjugateCompiler

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.PlaneCompiler
open ConjugateCompiler SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Cut" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "rev" => p3dnReverseWord
local notation "s" => TreeN.succ

theorem ideal_pair (p : N) (g : Mark) (x y : H p) :
    B p (ideal p g x) (ideal p g y) = B p x y := by
    unfold ideal PrimitiveConjugateMark.run
    rw [p3dk_primitive_word_pair,StrongMarker.flip_pair,p3dk_primitive_word_pair]

theorem program_pair (p : N) (G : List Mark) (x y : H p) :
    B p (program p G x) (program p G y) = B p x y := by
    induction G with
    | nil => rfl
    | cons g gs ih =>
      change B p (ideal p g (program p gs x)) (ideal p g (program p gs y)) = _
      rw [ideal_pair,ih]

theorem linear_budget (p : N) (G : List Mark) (w : List Cut) (x y : H p) (a b : F) (k : TreeN)
    (hx : d p (run p w x) (program p G x) ≤ cap k)
    (hy : d p (run p w y) (program p G y) ≤ cap k) :
    d p (run p w (A p (S p a x) (S p b y)))
      (program p G (A p (S p a x) (S p b y))) ≤ absR a*cap k + absR b*cap k := by
    rw [EdgeLift.maps_add p _ (program_pair p G),
      EdgeLift.maps_scale p _ (program_pair p G),
      EdgeLift.maps_scale p _ (program_pair p G)]
    unfold PrimitiveConjugateMark.run
    rw [r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale]
    apply TreeR.le_trans (FiniteMarkerPackets.sum_dist p _ _ _ _)
    rw [FiniteMarkerPackets.scale_dist,FiniteMarkerPackets.scale_dist]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left (absR_nonneg _) hx)
      (TreeR.mul_le_mul_of_nonneg_left (absR_nonneg _) hy)

theorem compile_plane (p : N) (G : List Mark) (x y : H p) (k : TreeN) :
    ∃ w : List Cut, ∀ a b : F, absR a ≤ 𝟙 → absR b ≤ 𝟙 →
      d p (run p w (A p (S p a x) (S p b y)))
        (program p G (A p (S p a x) (S p b y))) ≤ cap k := by
    obtain ⟨w,hw⟩ := compile_program p G [x,y] (s k)
    have hx := hw x (Or.inl rfl)
    have hy := hw y (Or.inr (Or.inl rfl))
    refine ⟨w,fun a b ha hb => ?_⟩
    apply TreeR.le_trans (linear_budget p G w x y a b (s k) hx hy)
    have hp : (𝟘 : F) ≤ cap (s k) := TreeR.ofQ_le_ofQ (eps_nonneg _)
    have h1 := TreeR.mul_le_mul_of_nonneg_left hp ha
    have h2 := TreeR.mul_le_mul_of_nonneg_left hp hb
    rw [mul_comm (cap (s k)) (absR a),mul_one] at h1
    rw [mul_comm (cap (s k)) (absR b),mul_one] at h2
    rw [← FiniteMarker.cap_double k]
    exact TreeR.add_le_add h1 h2

end LocalStar.Rootless.PlaneCompiler
