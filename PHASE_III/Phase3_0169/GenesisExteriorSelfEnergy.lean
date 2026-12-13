import Phase3_0167.GenesisRegionalFeedback
import Phase3_0166.GenesisSpectralReadout

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

def ffSelfOutside (o : N) (p : OmegaHaarAnchorIndex) (x : H o) : H o := D o x (P o p x)

theorem ff_self_outside_dark (o : N) (p : OmegaHaarAnchorIndex) (x : H o) :
    P o p (ffSelfOutside o p x) = Z o := by
  unfold ffSelfOutside
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem ff_self_outside_selfAdjoint (o : N) (p : OmegaHaarAnchorIndex) (x y : H o) :
    B o (ffSelfOutside o p x) y = B o x (ffSelfOutside o p y) := by
  unfold ffSelfOutside
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint]

def ffSelfExterior (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (x : H o) : H o :=
  ffSelfOutside o p (K (ffSelfOutside o p x))

def ffSelfEnter (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (x : H o) : H o :=
  ffSelfOutside o p (K (P o p x))

def ffSelfReturn (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (x : H o) : H o :=
  P o p (K (ffSelfOutside o p x))

theorem ff_self_exterior_selfAdjoint (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y)) (x y : H o) :
    B o (ffSelfExterior o p K x) y = B o x (ffSelfExterior o p K y) := by
  unfold ffSelfExterior
  rw [ff_self_outside_selfAdjoint o p (K (ffSelfOutside o p x)),hK,
    ff_self_outside_selfAdjoint]

theorem ff_self_exterior_nonneg (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x, 𝟘 ≤ B o x (K x)) (x : H o) :
    𝟘 ≤ B o x (ffSelfExterior o p K x) := by
  unfold ffSelfExterior
  rw [← ff_self_outside_selfAdjoint]
  exact hK _

theorem ff_self_ingress_egress_adjoint (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y)) (x y : H o) :
    B o (ffSelfEnter o p K x) y = B o x (ffSelfReturn o p K y) := by
  unfold ffSelfEnter ffSelfReturn
  rw [ff_self_outside_selfAdjoint,hK,omegaHaarCompletion_reminimize_selfAdjoint]

private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))
private def v3 : PE := PE.var (s (s (s z)))

private theorem ffSelfSlopeCert : polyCheck
    ((v0+v2*v3) + -(v0+v1*v3)) ((v2 + -v1)*v3) = true := by decide +kernel

theorem ff_self_two_shift_pair (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y))
    (r t : R) (u v f g : H o)
    (hu : ffShiftedResponse o (ffSelfExterior o p K) r u = f)
    (hv : ffShiftedResponse o (ffSelfExterior o p K) t v = g) :
    B o u g + -B o f v = (t + -r)*B o u v := by
  rw [← hu,← hv]
  unfold ffShiftedResponse
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
    ff_self_exterior_selfAdjoint o p K hK u v]
  exact polyCheck_sound (ρ := lookup [B o u (ffSelfExterior o p K v),r,t,B o u v]) ffSelfSlopeCert

theorem ff_self_regional_divided_difference (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y)) (r t : R) (x u v : H o)
    (hu : ffShiftedResponse o (ffSelfExterior o p K) r u = ffSelfEnter o p K x)
    (hv : ffShiftedResponse o (ffSelfExterior o p K) t v = ffSelfEnter o p K x) :
    B o x (ffSelfReturn o p K u) + -B o x (ffSelfReturn o p K v) =
      (t + -r)*B o u v := by
  rw [← ff_self_ingress_egress_adjoint o p K hK x u,
    ← ff_self_ingress_egress_adjoint o p K hK x v,
    omegaHaarCompletion_pair_comm o (ffSelfEnter o p K x) u]
  exact ff_self_two_shift_pair o p K hK r t u v _ _ hu hv

theorem ff_self_shifted_energy_lower (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x, 𝟘 ≤ B o x (K x)) (r : R) (x : H o) :
    r*B o x x ≤ B o x (ffShiftedResponse o (ffSelfExterior o p K) r x) := by
  unfold ffShiftedResponse
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  have h := TreeR.add_le_add_right (r*B o x x) (ff_self_exterior_nonneg o p K hK x)
  rw [zero_add] at h
  exact h

def ffSelfResidual (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (t : R)
    (f v : H o) : H o :=
  D o f (ffShiftedResponse o (ffSelfExterior o p K) t v)

private theorem ffResidualSlopeCert : polyCheck
    (((v0 + -v1) + -((v0 + -v2) + -(v1 + -v3))))
    (v2 + -v3) = true := by decide +kernel

private theorem ffResidualArrange (a b c d : R) :
    (a + -b) + -((a + -c) + -(b + -d)) = c + -d :=
  polyCheck_sound (ρ := lookup [a,b,c,d]) ffResidualSlopeCert

theorem ff_self_divided_difference_residual (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o)
    (hK : ∀ x y, B o (K x) y = B o x (K y))
    (r t : R) (u v f : H o) :
    B o u f + -B o f v = (t + -r)*B o u v +
      (B o u (ffSelfResidual o p K t f v) + -B o (ffSelfResidual o p K r f u) v) := by
  let a := B o u f
  let b := B o f v
  let c := B o u (ffShiftedResponse o (ffSelfExterior o p K) t v)
  let d := B o (ffShiftedResponse o (ffSelfExterior o p K) r u) v
  have he : c + -d = (t + -r)*B o u v :=
    ff_self_two_shift_pair o p K hK r t u v _ _ rfl rfl
  unfold ffSelfResidual
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,← he]
  change a + -b = (c + -d) + ((a + -c) + -(b + -d))
  rw [← ffResidualArrange a b c d,add_assoc,neg_add_cancel,add_zero]

def ffSelfResidualStep (o : N) (K : H o → H o) (f : H o) : TreeN → H o × H o
  | [] => (Z o,f)
  | _::n =>
    let q := ffSelfResidualStep o K f n
    (A o q.1 q.2,D o q.2 (K q.2))

private theorem ffStepCert : polyCheck
    ((v0+v1)+(v2 + -v1)) (v0+v2) = true := by decide +kernel

theorem ff_self_residual_iteration_exact (o : N) (K : H o → H o)
    (ha : ∀ u v, K (A o u v) = A o (K u) (K v))
    (h0 : K (Z o) = Z o) (f : H o) (n : TreeN) :
    let q := ffSelfResidualStep o K f n
    A o (K q.1) q.2 = f := by
  induction n with
  | nil =>
    change A o (K (Z o)) f = f
    rw [h0,omegaHaarCompletion_zero_add]
  | cons h n ih =>
    cases h
    let v := ffSelfResidualStep o K f n
    change A o (K (A o v.1 v.2)) (D o v.2 (K v.2)) = f
    rw [ha]
    have he : A o (A o (K v.1) (K v.2)) (D o v.2 (K v.2)) = A o (K v.1) v.2 := by
      apply omegaHaarCompletion_pair_ext o
      intro w
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
      exact polyCheck_sound (ρ := lookup [B o w (K v.1),B o w (K v.2),B o w v.2]) ffStepCert
    exact he.trans ih

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_self_outside_dark
#print axioms LocalStar.Rootless.ff_self_outside_selfAdjoint
#print axioms LocalStar.Rootless.ff_self_exterior_selfAdjoint
#print axioms LocalStar.Rootless.ff_self_exterior_nonneg
#print axioms LocalStar.Rootless.ff_self_ingress_egress_adjoint
#print axioms LocalStar.Rootless.ff_self_two_shift_pair
#print axioms LocalStar.Rootless.ff_self_regional_divided_difference
#print axioms LocalStar.Rootless.ff_self_shifted_energy_lower

#print axioms LocalStar.Rootless.ff_self_divided_difference_residual
#print axioms LocalStar.Rootless.ff_self_residual_iteration_exact
