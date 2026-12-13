import Phase3_0067.GreenPinDual
import Phase3_0066.RelativeMoments

open CSR CRing TField TOField ListOps FinSum LocalStar.FullLie
namespace LocalStar.Rootless

variable {b : TreeN}
variable (a r : OmegaNode TreeN.zero) (xs : Child b → OmegaNode TreeN.zero)

def p3brGreenMatrix : COp b := fun i j => omegaGreenUnitColumn a (xs i) (xs j)

def p3brPinnedGreenMatrix : COp b := fun i j => p3bqGreenPinnedColumn a r (xs i) (xs j)

theorem p3br_green_rank_one :
    p3brGreenMatrix a xs = addC (p3brPinnedGreenMatrix a r xs)
      (fun i j => inv (omegaGreenUnitColumn a r r) * (omegaGreenUnitColumn a (xs i) r * omegaGreenUnitColumn a (xs j) r)) := by
  funext i j
  unfold p3brGreenMatrix p3brPinnedGreenMatrix addC p3bqGreenPinnedColumn; dsimp only
  rw [omegaGreenUnitColumn_symmetric_unconditional a r (xs j),neg_mul,
    mul_comm (omegaGreenUnitColumn a (xs i) r),mul_assoc,add_assoc,neg_add_cancel,add_zero]

theorem p3br_green_relative_moments (k : TreeN) :
    sumC b (fun i => p3bpPower (p3brGreenMatrix a xs) k i i) =
      sumC b (fun i => p3bpPower (p3brPinnedGreenMatrix a r xs) k i i) +
      p3bpRankOneMoment (p3brGreenMatrix a xs) (p3brPinnedGreenMatrix a r xs)
        (fun i => omegaGreenUnitColumn a (xs i) r) (inv (omegaGreenUnitColumn a r r)) idC k :=
  p3bp_rank_one_relative_moments _ _ _ _ (p3br_green_rank_one a r xs) k

theorem p3br_green_pin_unique_trace (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (t : OmegaNode TreeN.zero) (har : a ≠ r) (hat : a ≠ t)
    (hr : ∀ x, InL x [a,r] → InL x B) (ht : ∀ x, InL x [a,t] → InL x B)
    (f : OmegaNode TreeN.zero → QStar) (fa : f a = 𝟘) (fr : f r = 𝟘)
    (hf : ∀ g : OmegaNode TreeN.zero → QStar, g a = 𝟘 → g r = 𝟘 →
      omegaIndependentBoundaryCurrentValue a B ha f g = g t) :
    ∀ x, InL x B → f x = p3bqGreenPinnedColumn a r t x := by
  apply omegaCurrentValue_nonanchor_equal_anchored a B ha hn f (p3bqGreenPinnedColumn a r t) fa (p3bq_green_pin_anchor a r t)
  intro w _ hwa
  by_cases hwr : w = r
  · subst w
    let G := omegaGreenUnitColumn a r
    let d := -(inv (G r))
    let g := fun x => omegaTerminalImpulse r x + d * G x
    have ga : g a = 𝟘 := by
      change omegaTerminalImpulse r a + d * G a = 𝟘
      rw [omegaTerminalImpulse_other r a har,show G a = 𝟘 from r190Green_anchor_zero a r,mul_zero,add_zero]
    have hne : G r ≠ 𝟘 := by
      change omegaGreenUnitColumn a r r ≠ 𝟘
      rw [omegaGreen_diagonal_unconditional]
      exact LocalStar.ne_zero_of_pos (omegaComputedDistance_cast_positive a r har)
    have gr : g r = 𝟘 := by
      change omegaTerminalImpulse r r + (-(inv (G r))) * G r = 𝟘
      rw [omegaTerminalImpulse_self,neg_mul,inv_mul_cancel' hne,add_neg_cancel]
    have he := (hf g ga gr).trans (p3bq_green_pin_reproduces a r t har hat B hr ht g ga gr).symm
    change omegaIndependentBoundaryCurrentValue a B ha f (fun x => omegaTerminalImpulse r x + d * G x) =
      omegaIndependentBoundaryCurrentValue a B ha (p3bqGreenPinnedColumn a r t) (fun x => omegaTerminalImpulse r x + d * G x) at he
    rw [omegaCurrentValue_linear_test,omegaCurrentValue_linear_test] at he
    have hzero (u : OmegaNode TreeN.zero → QStar) (ua : u a = 𝟘) (ur : u r = 𝟘) :
        omegaIndependentBoundaryCurrentValue a B ha u G = 𝟘 := by
      rw [omegaCurrentValue_symmetric a B ha u G]
      change omegaIndependentBoundaryCurrentValue a B ha (omegaGreenUnitColumn a r) u = 𝟘
      rw [omegaGreenUnitColumn_current_test a r har B hr,ur,ua,neg_zero,add_zero]
    rw [hzero f fa fr,hzero _ (p3bq_green_pin_anchor a r t) (p3bq_green_pin_zero a r t har),mul_zero,add_zero,add_zero] at he
    exact he
  · have ga : omegaTerminalImpulse w a = 𝟘 := omegaTerminalImpulse_other w a (Ne.symm hwa)
    have gr : omegaTerminalImpulse w r = 𝟘 := omegaTerminalImpulse_other w r (Ne.symm hwr)
    rw [hf _ ga gr,p3bq_green_pin_reproduces a r t har hat B hr ht _ ga gr]

theorem p3br_pinned_green_column_action (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (t w : OmegaNode TreeN.zero) (har : a ≠ r) (hat : a ≠ t) (hwa : w ≠ a) (hwr : w ≠ r)
    (hr : ∀ x, InL x [a,r] → InL x B) (ht : ∀ x, InL x [a,t] → InL x B) :
    sumL B (fun v => p3bqGreenPinnedColumn a r t v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse w t := by
  rw [← r190DtN_matrix_action a B ha hn (p3bqGreenPinnedColumn a r t) w]
  exact p3bq_green_pin_reproduces a r t har hat B hr ht _
    (omegaTerminalImpulse_other w a (Ne.symm hwa)) (omegaTerminalImpulse_other w r (Ne.symm hwr))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3brGreenMatrix
#print axioms LocalStar.Rootless.p3brPinnedGreenMatrix
#print axioms LocalStar.Rootless.p3br_green_rank_one
#print axioms LocalStar.Rootless.p3br_green_relative_moments
#print axioms LocalStar.Rootless.p3br_green_pin_unique_trace

#print axioms LocalStar.Rootless.p3br_pinned_green_column_action
