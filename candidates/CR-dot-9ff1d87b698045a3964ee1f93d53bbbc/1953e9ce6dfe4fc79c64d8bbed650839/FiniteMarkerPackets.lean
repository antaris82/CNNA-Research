import FiniteMarker

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless.FiniteMarkerPackets
open SComplex PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "d" => r86C_haarDist
local notation "run" => PrimitiveConjugateMark.run
local notation "signed" => PrimitiveConjugateMark.signed
local notation "cap" => MarkerModulus.precision

def edgeFlip (p : N) (e : Edge) (x : H p) : H p := D p x (S p (omegaRealTwo*B p x (U p e)) (U p e))

theorem edgeFlip_unit (p : N) (e g : Edge) : edgeFlip p e (U p g) = signed p (decide (g=e)) (U p g) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold edgeFlip PrimitiveConjugateMark.signed
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    by_cases h : g=e
    · subst g
      rw [decide_eq_true rfl,ite_eq_left rfl,r163EdgeUnit_pair_self,mul_one,omegaRealTwo_mul_eq_add,
        neg_add,← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_neg_right]
    · rw [decide_eq_false h,ite_eq_right (by decide),r163EdgeUnit_pair_distinct p _ _ (fun hh => h hh.symm),
        mul_zero,zero_mul,neg_zero,add_zero]

theorem edgeFlip_zero (p : N) (e : Edge) : edgeFlip p e (Z p) = Z p := by
    unfold edgeFlip
    rw [omegaHaarCompletion_pair_zero_left,mul_zero,omegaHaarCompletion_scale_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem edgeFlip_add (p : N) (e : Edge) (x y : H p) : edgeFlip p e (A p x y) = A p (edgeFlip p e x) (edgeFlip p e y) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold edgeFlip
    repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_add_right] |
      rw [omegaHaarCompletion_pair_scale_right] | rw [omegaHaarCompletion_pair_add_left]
    rw [left_distrib,right_distrib,neg_add,add_add_add_comm]

theorem edgeFlip_scale (p : N) (e : Edge) (a : F) (x : H p) : edgeFlip p e (S p a x) = S p a (edgeFlip p e x) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold edgeFlip
    repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_scale_right] |
      rw [omegaHaarCompletion_pair_scale_left]
    rw [left_distrib,mul_neg,mul_left_comm omegaRealTwo a,mul_assoc]

theorem sum_dist (p : N) (x y x' y' : H p) :
    d p (A p x y) (A p x' y') ≤ d p x x' + d p y y' := by
    have he : D p (A p x y) (A p x' y') = A p (D p x x') (D p y y') := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_add_right]
      rw [neg_add,add_add_add_comm]
    unfold r86C_haarDist
    rw [he]
    exact r85D_energyNorm_triangle p _ _

theorem scale_dist (p : N) (x y : H p) (a : F) : d p (S p a x) (S p a y) = absR a*d p x y := by
    unfold r86C_haarDist
    rw [PrimitiveStarParity.scale_difference,r85D_energyNorm_scale]

def budget (f : Edge → F) (m : TreeN) : List Edge → F
    | [] => 𝟘
    | x::L => absR (f x)*cap m+budget f m L

theorem packet_bound (p : N) (e : Edge) (w : List Cut) (f : Edge → F) (m : TreeN) (L : List Edge)
    (h : ∀ g, InL g L → d p (run p w (U p g)) (edgeFlip p e (U p g)) ≤ cap m) :
    d p (run p w (p3bFiniteLinearSum p L (U p) f)) (edgeFlip p e (p3bFiniteLinearSum p L (U p) f)) ≤ budget f m L := by
    induction L with
    | nil =>
      change d p (run p w (Z p)) (edgeFlip p e (Z p)) ≤ 𝟘
      rw [edgeFlip_zero]
      have hz : run p w (Z p) = Z p := by
        have hs := r181ResponseEval_scale p (p3dkPrimitiveWordExpr w) (𝟘 : F) (Z p)
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at hs
        exact hs
      rw [hz,(r86C_haarDist_zero_iff _ _ _).mpr rfl]
      exact TreeR.le_refl _
    | cons g L ih =>
      change d p (run p w (A p (S p (f g) (U p g)) (p3bFiniteLinearSum p L (U p) f)))
        (edgeFlip p e (A p (S p (f g) (U p g)) (p3bFiniteLinearSum p L (U p) f))) ≤ _
      unfold PrimitiveConjugateMark.run
      rw [r181ResponseEval_add,r181ResponseEval_scale,edgeFlip_add,edgeFlip_scale]
      apply TreeR.le_trans (sum_dist p _ _ _ _)
      apply TreeR.add_le_add
      · rw [scale_dist]
        exact TreeR.mul_le_mul_of_nonneg_left (absR_nonneg _) (h g (Or.inl rfl))
      · exact ih (fun x hx => h x (Or.inr hx))

theorem finite_packet (p : N) (c m : TreeN) (L : List Edge) (f : Edge → F) :
    d p (run p (FiniteMarker.finiteWord p c m L) (p3bFiniteLinearSum p L (U p) f))
      (edgeFlip p (p,c) (p3bFiniteLinearSum p L (U p) f)) ≤ budget f m L := by
    apply packet_bound
    intro g hg
    rw [edgeFlip_unit]
    exact FiniteMarker.finite_marker p c m L g hg

end LocalStar.Rootless.FiniteMarkerPackets
