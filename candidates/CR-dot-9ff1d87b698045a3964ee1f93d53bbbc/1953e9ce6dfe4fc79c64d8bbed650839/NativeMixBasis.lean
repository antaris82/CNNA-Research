import NativeMixAngleBudget

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixBasis
open NativeMixEntry NativeMixTurn PolyId SComplex
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => r249Base
local notation "E" => omegaHaarCompletion_energy
local notation "J" b => Child (r248Arity b)
local notation "run" => PrimitiveConjugateMark.run
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero

theorem reflection_difference (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    D p (R p a x) x = S p (-t) (D p x (P p a x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
    let X := PE.var o
    let Y := PE.var TreeN.one
    have ht : (t : F) = 𝟙+𝟙 := rfl
    rw [ht]
    have hc : polyCheck ((PE.one+PE.one)*Y + -X + -X) ((-(PE.one+PE.one))*(X + -Y)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p w x,B p w (P p a x)]) hc

theorem basis_closeness (p v : N) (b : TreeN) (j : J b) :
    r73HaarSqDist p (run p [Q v b] (U p (v,j.idx))) (U p (v,j.idx)) =
      ofQ (AdjacentEvenQuarter.eight (invWidth b) +
        -(AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (invWidth b*invWidth b)))) := by
    rw [single_run,r73HaarSqDist,reflection_difference,omegaHaarCompletion_energy_scale,
      RootLayer.root_residual]
    unfold NativeMixEntry.invWidth
    have ht : (t : F) = 𝟙+𝟙 := rfl
    rw [ht,← ofQ_neg,← ofQ_one,← ofQ_add]
    change (-((𝟙 : F)+𝟙))*(-(𝟙+𝟙))*ofQ (𝟙 + -((𝟙 + -inv (r249P b))*(𝟙 + -inv (r249P b)))) = _
    rw [← ofQ_one,← ofQ_add,← ofQ_neg,← ofQ_mul,← ofQ_mul]
    apply congrArg ofQ
    unfold AdjacentEvenQuarter.eight AdjacentEvenQuarter.twice
    let X := PE.var o
    let T := PE.one+PE.one
    have hc : polyCheck (((-T)*(-T))*(PE.one + -((PE.one + -X)*(PE.one + -X))))
      (((X+X)+(X+X))+((X+X)+(X+X)) + -(((X*X)+(X*X))+((X*X)+(X*X)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [inv (r249P b)]) hc

theorem basis_sq_bound (p v : N) (b : TreeN) (j : J b) :
    r73HaarSqDist p (run p [Q v b] (U p (v,j.idx))) (U p (v,j.idx)) ≤
      ofQ (AdjacentEvenQuarter.eight (invWidth b)) := by
    rw [basis_closeness]
    have h : (𝟘 : QStar) ≤ invWidth b*invWidth b := LocalStar.mul_self_nonneg _
    have h1 := TOField.add_le_add h h
    rw [zero_add] at h1
    have h2 := TOField.add_le_add h1 h1
    rw [zero_add] at h2
    have h3 := TOField.add_le_add_left (AdjacentEvenQuarter.eight (invWidth b)) (TOField.neg_le_neg h2)
    rw [neg_zero,add_zero] at h3
    exact ofQ_le_ofQ h3

theorem z_energy (p : N) (b f : H p) (beta : F)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta) :
    E p (z p b f beta) = mass beta := by
    rw [← omegaHaarCompletion_pair_self]
    change B p (D p b (S p beta f)) (z p b f beta) = mass beta
    rw [omegaHaarCompletion_pair_difference_left,z_pair_b p b f beta hb hbf,omegaHaarCompletion_pair_scale_left,z_pair_f p b f beta hf hbf,
      mul_zero,neg_zero,add_zero]

theorem sine_square (beta : QStar) (r : F) (hr : r*r = mass (ofQ beta)) :
    (r*kk (ofQ beta))*(r*kk (ofQ beta)) =
      ofQ (RationalQuarterCrossing.defect (NativeMixOrbit.cosine beta)) := by
    rw [mul_assoc, mul_left_comm (kk (ofQ beta)),← mul_assoc,hr,← double_defect,NativeMixOrbit.cosine_lift]
    unfold RationalQuarterCrossing.defect
    rw [ofQ_add,ofQ_neg,ofQ_mul,ofQ_one]

theorem embed_scaled (p : N) (b f : H p) (beta : QStar) (r : F)
    (hr : r*r = mass (ofQ beta)) (u : QStar × QStar) :
    NativeMixOrbit.embed p b f beta u =
      omegaHaarCompletion_add p (S p (ofQ u.1) (z p b f (ofQ beta)))
        (S p ((r*kk (ofQ beta))*ofQ u.2) (S p r f)) := by
    unfold NativeMixOrbit.embed NativeMixTurn.plane
    rw [omegaHaarCompletion_scale_mul]
    have he : (r*kk (ofQ beta)*ofQ u.2)*r = mass (ofQ beta)*kk (ofQ beta)*ofQ u.2 := by
      rw [mul_comm _ r,← mul_assoc,← mul_assoc,hr]
    rw [he]

theorem equal_columns (p : N) (b f : H p) (beta r : F)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta)
    (hr : r*r = mass beta) :
    B p (z p b f beta) (z p b f beta) = mass beta ∧
    B p (S p r f) (S p r f) = mass beta ∧
    B p (z p b f beta) (S p r f) = 𝟘 := by
    refine ⟨?_,?_,?_⟩
    · rw [omegaHaarCompletion_pair_self,z_energy p b f beta hb hf hbf]
    · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hf,mul_one,hr]
    · rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (z p b f beta) f,
        z_pair_f p b f beta hf hbf,mul_zero]

end LocalStar.Rootless.NativeMixBasis
