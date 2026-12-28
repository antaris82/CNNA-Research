import NativeMixScalar

open CSR CRing TField TOField
namespace LocalStar.Rootless.NativeMixModulus
open NativeMixEntry NativeMixScalar AdjacentEvenQuarter
local notation "Q" => QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "epsQ" => eps (K := QStar)
local notation "c" => NativeMixOrbit.cosine
local notation "R" => RationalQuarterCrossing.gap
local notation "third" => MarkerModulus.third

def threshold (m : TreeN) := archBound (inv (epsQ (s (third m))))

theorem eps_strict (n : TreeN) : epsQ (s n) < epsQ n := by
    have h := TOField.add_lt_add_left (epsQ (s n)) (eps_pos (K := Q) (s n))
    rw [add_zero,eps_succ_add] at h
    exact h

theorem magnitude_small (b m : TreeN) (hb : TreeN.PathLE (threshold m) b) :
    twice (invWidth b) ≤ epsQ (third m) := by
    have h := p3f_arity_inverse_small TreeN.one (s (third m)) b hb
    rw [TreeN.one_add] at h
    exact MarkerModulus.twice_small (invWidth b) (third m) h

theorem bound_of_square (beta : Q) (m : TreeN)
    (hp : 𝟘 < beta*beta) (h : beta*beta ≤ epsQ (third m)) :
    𝟘 ≤ c beta ∧ c beta < 𝟙 ∧ R (c beta) ≤ epsQ m := by
    have he := TOField.lt_of_lt_of_le (eps_strict (s (s m))) (eps_le_one (K := Q) (s (s m)))
    have h1 := TOField.lt_of_le_of_lt h he
    have h2 := MarkerModulus.twice_small (beta*beta) (s (s m)) h
    have h3 := MarkerModulus.twice_small (twice (beta*beta)) (s m) h2
    have h4 := MarkerModulus.twice_small (twice (twice (beta*beta))) m h3
    have h5 := NativeMixScalar.cosine_bounds beta hp h1 (TOField.le_trans h4 (eps_le_one m))
    exact ⟨h5.1,h5.2.1,TOField.le_trans h5.2.2 h4⟩

theorem native_bounds (b m : TreeN) (hb : TreeN.PathLE (threshold m) b) :
    (𝟘 ≤ c (siblingBeta b) ∧ c (siblingBeta b) < 𝟙 ∧ R (c (siblingBeta b)) ≤ epsQ m) ∧
    (𝟘 ≤ c (childBeta b) ∧ c (childBeta b) < 𝟙 ∧ R (c (childBeta b)) ≤ epsQ m) := by
    obtain ⟨h1,h2,h3,h4⟩ := square_bounds b
    have h := magnitude_small b m hb
    have hp := TOField.le_trans (TOField.le_of_lt (signed_magnitudes b).1) (signed_magnitudes b).2.1
    have h5 := TOField.mul_le_mul hp h hp h
    have h6 := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := Q) (third m)) (eps_le_one (K := Q) (third m))
    rw [mul_one] at h6
    have h7 := TOField.le_trans h5 h6
    exact ⟨bound_of_square _ m h1 (TOField.le_trans h2 h7),
      bound_of_square _ m h3 (TOField.le_trans h4 h7)⟩

end LocalStar.Rootless.NativeMixModulus
