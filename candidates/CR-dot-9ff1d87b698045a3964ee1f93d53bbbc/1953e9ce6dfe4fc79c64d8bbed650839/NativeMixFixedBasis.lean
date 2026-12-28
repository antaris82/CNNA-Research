import NativeMixChord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixFixedBasis
open NativeMixEntry NativeMixTurn NativeMixBasis
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "U" => r163EdgeUnit
local notation "run" => PrimitiveConjugateMark.run
local notation "cap" => MarkerModulus.precision
local notation "s" => TreeN.succ
local notation "epsQ" => eps (K := QStar)

theorem z_diff (p : N) (b f : H p) (beta : F) :
    D p (z p b f beta) b = S p (-beta) f := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]
    rw [add_comm (B p w b),add_assoc,add_neg_cancel,add_zero]

theorem scale_diff (p : N) (x : H p) (a b : F) :
    D p (S p a x) (S p b x) = S p (a + -b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem z_sqdist (p : N) (b f : H p) (beta : F) (hf : B p f f = 𝟙) :
    Q p (z p b f beta) b = beta*beta := by
    unfold r73HaarSqDist
    rw [z_diff,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,hf,mul_one,neg_mul,mul_neg,neg_neg]

theorem scale_sqdist_unit (p : N) (f : H p) (r : F) (hf : B p f f = 𝟙) :
    Q p (S p r f) f = (r + -𝟙)*(r + -𝟙) := by
    have hh : Q p (S p r f) f = Q p (S p r f) (S p 𝟙 f) := by
      rw [omegaHaarCompletion_scale_one]
    rw [hh]
    unfold r73HaarSqDist
    rw [scale_diff,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,hf,mul_one]

theorem mass_nonneg (beta : F) (hb : beta*beta ≤ 𝟙) : 𝟘 ≤ mass beta := by
    have h := TreeR.add_le_add_right (-(beta*beta)) hb
    rw [add_neg_cancel] at h
    exact h

theorem mass_le_one (beta : F) : mass beta ≤ 𝟙 := by
    have h := TreeR.add_le_add_left (𝟙 : F) (TreeR.neg_le_neg (omegaReal_square_nonneg beta))
    rw [neg_zero,add_zero] at h
    exact h

theorem root_width_distance (p v : N) (b : TreeN) (j : Child (r248Arity b)) (m : TreeN)
    (hb : TreeN.PathLE (MarkerModulus.threshold m) b) :
    d p (run p [r249Base v b] (U p (v,j.idx))) (U p (v,j.idx)) ≤ cap m := by
    have h := MarkerModulus.inverse_small b m hb
    have h1 := MarkerModulus.twice_small (invWidth b) (s (s (s (s (m+m))))) h
    have h2 := MarkerModulus.twice_small (AdjacentEvenQuarter.twice (invWidth b)) (s (s (s (m+m)))) h1
    have h3 := MarkerModulus.twice_small (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (invWidth b))) (s (s (m+m))) h2
    have hh := TOField.le_trans h3 (eps_le_eps (TreeN.le_trans (TreeN.le_succ (m+m)) (TreeN.le_succ _)))
    apply StrongMarker.norm_of_sq
    exact TreeR.le_trans (basis_sq_bound p v b j) (ofQ_le_ofQ hh)

theorem beta_square_width (b m : TreeN) (hb : TreeN.PathLE (MarkerModulus.threshold m) b) :
    ofQ (siblingBeta b)*ofQ (siblingBeta b) ≤ cap (m+m) ∧
    ofQ (childBeta b)*ofQ (childBeta b) ≤ cap (m+m) := by
    obtain ⟨h1,h2,h3,h4⟩ := NativeMixScalar.square_bounds b
    have h := MarkerModulus.inverse_small b m hb
    have hh := MarkerModulus.twice_small (invWidth b) (s (s (s (s (m+m))))) h
    have hle : AdjacentEvenQuarter.twice (invWidth b) ≤ epsQ (m+m) :=
      TOField.le_trans hh (eps_le_eps (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _)
        (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))))
    have hp := TOField.le_trans (TOField.le_of_lt (NativeMixScalar.signed_magnitudes b).1) (NativeMixScalar.signed_magnitudes b).2.1
    have hsq := TOField.mul_le_mul hp hle hp hle
    have hsq' := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) (m+m)) (eps_le_one (K := QStar) (m+m))
    rw [mul_one] at hsq'
    have hi := TOField.le_trans hsq hsq'
    rw [← ofQ_mul,← ofQ_mul]
    exact ⟨ofQ_le_ofQ (TOField.le_trans h2 hi),ofQ_le_ofQ (TOField.le_trans h4 hi)⟩

theorem scaled_second_close (p : N) (f : H p) (beta r : F) (k : TreeN)
    (hf : B p f f = 𝟙) (hr : r*r = mass beta) (hr0 : 𝟘 ≤ r)
    (hbeta : beta*beta ≤ cap k) :
    d p (S p r f) f ≤ cap k := by
    have hr1 : r ≤ 𝟙 := by
      apply RationalTargetLift.square_order _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [hr,mul_one]
      exact mass_le_one beta
    have ht := TreeR.mul_le_mul_of_nonneg_left hr0 hr1
    rw [hr,mul_one] at ht
    have h1 := TreeR.add_le_add_right (beta*beta) ht
    unfold mass at h1
    rw [add_assoc,neg_add_cancel,add_zero] at h1
    have h2 := TreeR.add_le_add_left (-r) h1
    rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-r)] at h2
    have h3 := TreeR.le_trans h2 hbeta
    have h4 := TreeR.add_le_add_right (-r) hr1
    rw [add_neg_cancel] at h4
    have h5 := TreeR.mul_le_mul_of_nonneg_left h4 h3
    rw [mul_comm (𝟙 + -r) (cap k)] at h5
    have h6 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans h4 h3) h3
    have hsq := TreeR.le_trans h5 h6
    have he : (r + -𝟙)*(r + -𝟙) = (𝟙 + -r)*(𝟙 + -r) := by
      open PolyId in
      let X := PE.var TreeN.zero
      have hh : polyCheck ((X + -PE.one)*(X + -PE.one)) ((PE.one + -X)*(PE.one + -X)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [r]) hh
    apply StrongMarker.norm_of_sq
    rw [scale_sqdist_unit p f r hf,he]
    unfold MarkerModulus.precision at hsq ⊢
    rw [← ofQ_mul,← eps_add] at hsq
    exact hsq

end LocalStar.Rootless.NativeMixFixedBasis
