import Phase3_0214.CL111Pulled
import Phase3_0267.HiddenFeed

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless CNNA.PaperEHidden

namespace CNNA.FixedExterior

variable (p : OmegaNode TreeN.zero) (g : FFLateralSite) (u n : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "W" => ffDRPProtectedRounds p g u
local notation "F" => TreeN.succ (TreeN.succ TreeN.two)

def probe (x : H) :=
    D (ffDRPPulledRecord p g u n false x) (ffDRPPulledRecord p g u n true x)

theorem pull (x y : H) :
    B (probe p g u n x) y = B (signed p g u x (F+n)) (W y (F+n)) := by
    have e (b : Bool) : B (ffDRPPulledRecord p g u n b x) y =
        B (lane p g u x (F+n) b) (W y (F+n)) := by
        rw [omegaHaarCompletion_pair_comm,ff_drp_pulled_record_pair,
            omegaHaarCompletion_pair_comm]
        unfold lane
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,← omegaHaarCompletion_reminimize_selfAdjoint]
    rw [probe,omegaHaarCompletion_pair_difference_left,e,e,signed,
        omegaHaarCompletion_pair_difference_left]

theorem outside (a : OmegaHaarAnchorIndex) (x y : H) :
    B (Q a x) (Q a y) = B x (Q a y) := by
    have h := omegaHaarCompletion_pair_add_left p (P a x) (Q a x) (Q a y)
    rw [omegaHaarCompletion_residual_decompose,omegaHaarCompletion_reminimize_residual_pair_zero,
        zero_add] at h
    exact h.symm

def response (a : OmegaHaarAnchorIndex) (x : H) :=
    Q a (probe p g u n (P a x))

theorem fixed_pair (a : OmegaHaarAnchorIndex) (x y : H) :
    B (response p g u n a x) (Q a y) =
        B (signed p g u (P a x) (F+n)) (W (Q a y) (F+n)) := by
    rw [response,outside,pull]

theorem full_balance (a : OmegaHaarAnchorIndex) (x : H) :
    let t := B (response p g u n a x) (Q a x)
    balance p g u x (F+n) =
        balance p g u (P a x) (F+n) + balance p g u (Q a x) (F+n) + (t+t) := by
    dsimp only
    have h := cross_formula p g u (P a x) (Q a x) (F+n)
    unfold mixed at h
    rw [omegaHaarCompletion_residual_decompose,← fixed_pair] at h
    have alg (u v : TreeR QStar) : u = v + (u + -v) := by
        rw [add_left_comm,add_neg_cancel,add_zero]
    rw [← h]
    exact alg _ _

theorem sensitivity (a : OmegaHaarAnchorIndex) (x : H) :
    let s := response p g u n a x
    let m := mixed p g u (P a x) (Q a x) (F+n)
    m*m ≤ quadruple (E s * E (Q a x)) := by
    dsimp only
    have h := gram_bound p (response p g u n a x) (Q a x)
    rw [cross_formula,← fixed_pair,right_distrib,left_distrib]
    exact TreeR.add_le_add (TreeR.add_le_add h h) (TreeR.add_le_add h h)

theorem blind_iff (a : OmegaHaarAnchorIndex) (x : H) :
    (∀ y : H, B (signed p g u (P a x) (F+n)) (W (Q a y) (F+n)) = 𝟘) ↔
        response p g u n a x = Z := by
    constructor
    · intro h
      have hh := h (probe p g u n (P a x))
      rw [← fixed_pair] at hh
      change B (response p g u n a x) (response p g u n a x) = 𝟘 at hh
      rw [omegaHaarCompletion_pair_self] at hh
      apply omegaHaarNamedEnergyCompletion_pinned_injective p
      rw [omegaHaarCompletion_zero_pinned]
      exact (omegaHaarCompletion_energy_zero_iff p _).mp hh
    · intro h y
      rw [← fixed_pair,h,omegaHaarCompletion_pair_zero_left]

local notation "A" => omegaHaarCompletion_add p
local notation "N" => omegaHaarCompletion_neg p
local notation "L" => balance p g u

theorem read_even (x : H) (b : Bool) :
    read p g u (N x) (F+n) b = read p g u x (F+n) b := by
    unfold CNNA.PaperEHidden.read lane
    rw [← ff_drp_pulled_record_observed_energy,← ff_drp_pulled_record_observed_energy]
    rw [omegaHaarCompletion_pair_neg_left,ff_drp_pulled_record_pair,
        omegaHaarCompletion_pair_comm,← ff_drp_pulled_record_pair,omegaHaarCompletion_pair_neg_left,
        neg_neg]

theorem split_read (x y : H) :
    let t := B (probe p g u n x) y
    L (A x y) (F+n) = L x (F+n) + L y (F+n) + (t+t) := by
    dsimp only
    have h := cross_formula p g u x y (F+n)
    unfold mixed at h
    rw [← pull] at h
    have alg (u v : TreeR QStar) : u = v + (u + -v) := by
        rw [add_left_comm,add_neg_cancel,add_zero]
    rw [← h]
    exact alg _ _

theorem residual_dark (a : OmegaHaarAnchorIndex) (x : H) : P a (Q a x) = Z := by
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_neg,
        omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_add_neg_cancel]

theorem sign_gap (a : OmegaHaarAnchorIndex) (x y : H) :
    let v := P a x
    let w := Q a y
    L (A v w) (F+n) + -L (A v (N w)) (F+n) =
        quadruple (B (response p g u n a x) w) := by
    dsimp only
    have he : L (N (Q a y)) (F+n) = L (Q a y) (F+n) := by
        rw [balance,balance,read_even,read_even]
    rw [split_read,split_read,omegaHaarCompletion_pair_neg_right,he,response,outside]
    have alg (c e : TreeR QStar) : c+(e+e) + -(c+(-e+ -e)) = quadruple e := by
        rw [neg_add,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
        rfl
    exact alg _ _

theorem mirror_control (a : OmegaHaarAnchorIndex) (x : H) :
    let s := response p g u n a x
    let y := A (P a x) s
    let z := A (P a x) (N s)
    P a y = P a x ∧ P a z = P a x ∧ E y = E z ∧
        L y (F+n) + -L z (F+n) = quadruple (E s) := by
    let r := probe p g u n (P a x)
    change P a (A (P a x) (Q a r)) = P a x ∧ P a (A (P a x) (N (Q a r))) = P a x ∧
        E (A (P a x) (Q a r)) = E (A (P a x) (N (Q a r))) ∧
        L (A (P a x) (Q a r)) (F+n) + -L (A (P a x) (N (Q a r))) (F+n) =
            quadruple (E (Q a r))
    have hz : P a (Q a r) = Z := residual_dark p a r
    have ho : B (P a x) (Q a r) = 𝟘 :=
        omegaHaarCompletion_reminimize_residual_pair_zero p a r x
    refine ⟨?_,?_,?_,?_⟩
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,hz,
          omegaHaarCompletion_add_zero]
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
          omegaHaarCompletion_reminimize_neg,hz]
      apply omegaHaarCompletion_pair_ext p
      intro v
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    · simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_left,
          omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_comm p (Q a r) (P a x),
          ho,neg_zero,zero_add,neg_neg]
    · have h := sign_gap p g u n a x r
      change L (A (P a x) (Q a r)) (F+n) + -L (A (P a x) (N (Q a r))) (F+n) =
          quadruple (B (Q a r) (Q a r)) at h
      rw [omegaHaarCompletion_pair_self] at h
      exact h

theorem sign_invariant_iff (a : OmegaHaarAnchorIndex) (x : H) :
    (∀ y : H, L (A (P a x) (Q a y)) (F+n) = L (A (P a x) (N (Q a y))) (F+n)) ↔
        response p g u n a x = Z := by
    constructor
    · intro h
      have hh := (mirror_control p g u n a x).2.2.2
      unfold response at hh
      rw [h,add_neg_cancel] at hh
      change 𝟘 = quadruple (E (response p g u n a x)) at hh
      have dbl (t : TreeR QStar) (ht : 𝟘 = t+t) : t = 𝟘 := by
          have hp : (𝟘 : TreeR QStar) < 𝟙+𝟙 := by
              have hu := TreeR.add_lt_add_right (𝟙 : TreeR QStar) TreeR.zero_lt_one
              rw [zero_add] at hu
              exact TreeR.lt_trans TreeR.zero_lt_one hu
          have hn : (𝟙 : TreeR QStar)+𝟙 ≠ 𝟘 := by
              intro e
              rw [e] at hp
              exact TreeR.lt_irrefl _ hp
          apply TreeR.mul_left_cancel_of_ne hn
          rw [right_distrib,one_mul,mul_zero,← ht]
      have hzero := dbl _ (dbl _ hh).symm
      apply omegaHaarNamedEnergyCompletion_pinned_injective p
      rw [omegaHaarCompletion_zero_pinned]
      exact (omegaHaarCompletion_energy_zero_iff p _).mp hzero
    · intro h y
      have hh := sign_gap p g u n a x y
      dsimp only at hh
      rw [h,omegaHaarCompletion_pair_zero_left,quadruple,zero_add,zero_add] at hh
      have he := congrArg (fun z => z + L (A (P a x) (N (Q a y))) (F+n)) hh
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
      exact he

end CNNA.FixedExterior
