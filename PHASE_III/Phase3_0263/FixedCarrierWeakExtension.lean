import Phase3_0263.FixedEdgePhaseLimit
import Phase3_0001.CompletionContracts

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.FixedCarrierWeakExtension
open FixedEdgeEntryLimit

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "U" => r163EdgeUnit

private theorem scalar_le (x b : F) (hb : 𝟘 < b) (h : x*x ≤ b*b) : x ≤ b := by
  apply TreeR.le_of_not_lt
  intro hx
  have hh := TreeR.mul_lt_mul_of_pos_left hb hx
  have ht := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans hb hx) hx
  rw [mul_comm x b] at ht
  exact TreeR.not_lt_of_le h (TreeR.lt_trans hh ht)

theorem tail (p : N) (z x y : H p) (k m : TreeN)
    (hz : E p z ≤ ofQ (natCast (K := QStar) (twoPow m)))
    (hxy : D p x y ≤ ofQ (eps (K := QStar) ((k+k)+m))) :
    TreeR.RClose (B p z x) (B p z y) (eps k) := by
  let a := B p z x + -B p z y
  have h := r61C_haarPair_cauchySchwarz p z (omegaHaarCompletion_difference p x y)
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_self] at h
  have hp := TreeR.mul_le_mul_of_nonneg_left (r73_sqDist_nonneg p x y) hz
  rw [mul_comm (D p x y),mul_comm (D p x y)] at hp
  have he := TreeR.mul_le_mul_of_nonneg_left
    (ofQ_le_ofQ (TOField.natCast_nonneg (K := QStar) (twoPow m))) hxy
  have hs : a*a ≤ ofQ (eps (K := QStar) k)*ofQ (eps (K := QStar) k) := by
    have hh := TreeR.le_trans h (TreeR.le_trans hp he)
    rw [← ofQ_mul,eps_add (k+k) m,mul_left_comm,natCast_twoPow_mul_eps,mul_one,
      eps_add k k,ofQ_mul] at hh
    exact hh
  have hε := TreeR.zero_lt_ofQ_eps (K := QStar) k
  have h₁ := scalar_le a _ hε hs
  have h₂ := scalar_le (-a) _ hε (by rw [neg_mul,mul_neg,neg_neg]; exact hs)
  have h₃ := TreeR.add_le_add_right a h₂
  rw [neg_add_cancel,add_comm] at h₃
  apply (TreeR.rclose_sub_iff _ _ _).2
  exact (TreeR.rclose_zero_iff _ _).2 ⟨h₁,(TreeR.nonneg_iff _).1 h₃⟩

theorem finite_test (p : N) (X : TreeN → H p) (x : H p)
    (h : ∀ e : J, TreeR.ConvergesTo (fun n => B p (X n) (U p e)) (B p x (U p e)))
    (G : List J) (a : J → F) :
    TreeR.ConvergesTo (fun n => B p (X n) (r164EdgeSum p G a)) (B p x (r164EdgeSum p G a)) := by
  induction G with
  | nil =>
    have he : (fun n => B p (X n) (r164EdgeSum p [] a)) = (fun _ => (𝟘 : F)) := by
      funext n
      exact omegaHaarCompletion_pair_zero_right p _
    rw [he,show B p x (r164EdgeSum p [] a) = 𝟘 from omegaHaarCompletion_pair_zero_right p x]
    exact const 𝟘
  | cons g G ih =>
    have hh := TreeR.converges_add (TreeR.converges_mul (const (a g)) (h g)) ih
    have he (z : H p) : B p z (r164EdgeSum p (g::G) a) =
        a g * B p z (U p g) + B p z (r164EdgeSum p G a) := by
      change B p z (omegaHaarCompletion_add p (omegaHaarCompletion_scale p (a g) (U p g))
          (r164EdgeSum p G a)) = _
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    rw [show (fun n => B p (X n) (r164EdgeSum p (g::G) a)) =
        (fun n => a g * B p (X n) (U p g) + B p (X n) (r164EdgeSum p G a))
      from funext (fun n => he (X n)),he x]
    exact hh

theorem all_tests (p : N) (X : TreeN → H p) (x : H p) (m : TreeN)
    (hX : ∀ n, E p (X n) ≤ ofQ (natCast (K := QStar) (twoPow m)))
    (hx : E p x ≤ ofQ (natCast (K := QStar) (twoPow m)))
    (h : ∀ e : J, TreeR.ConvergesTo (fun n => B p (X n) (U p e)) (B p x (U p e)))
    (y : H p) : TreeR.ConvergesTo (fun n => B p (X n) y) (B p x y) := by
  intro k
  let l := s (s k)
  obtain ⟨M,hM⟩ := p3_exhaustion_residual_small p y ((l+l)+m)
  let G := omegaEdgeExhaustion M
  let z := r164EdgeProjection p G y
  have hy : D p y z ≤ ofQ (eps (K := QStar) ((l+l)+m)) :=
    hM M (TreeN.le_refl M)
  obtain ⟨j,hj⟩ := finite_test p X x h G (r164EdgeCoord p y) (s k)
  refine ⟨j,fun n hn => ?_⟩
  have ht := tail p (X n) y z l m (hX n) hy
  have hb := tail p x y z l m hx hy
  have hu : TreeR.RClose (B p x z) (B p x y) (eps l) := ⟨hb.2,hb.1⟩
  have hc : TreeR.RClose (B p (X n) z) (B p x z) (eps (s k)) := hj n hn
  have hf := TreeR.rclose_trans ht (TreeR.rclose_trans hc hu)
  change TreeR.RClose _ _ (eps l + (eps (s k) + eps l)) at hf
  unfold l at hf
  rw [add_left_comm (eps (K := QStar) (s (s k))),← add_assoc (eps (K := QStar) (s k)),
    add_assoc (eps (K := QStar) (s k)),eps_succ_add,eps_succ_add] at hf
  exact hf

end LocalStar.Rootless.FixedCarrierWeakExtension
