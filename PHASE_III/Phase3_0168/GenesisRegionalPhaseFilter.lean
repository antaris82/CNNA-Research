import Phase3_0167.GenesisRegionalFeedback

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

def ffPhaseOutside (o : N) (p : OmegaHaarAnchorIndex) (x : H o) : H o := D o x (P o p x)

theorem ff_phase_outside_dark (o : N) (p : OmegaHaarAnchorIndex) (x : H o) :
    P o p (ffPhaseOutside o p x) = Z o := by
  unfold ffPhaseOutside
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem ff_phase_same_initial_region (o : N) (p : OmegaHaarAnchorIndex) (u v : H o)
    (hu : P o p u = u) (hv : P o p v = Z o) :
    P o p (A o u v) = u ∧ P o p (D o u v) = u := by
  constructor
  · rw [omegaHaarCompletion_reminimize_add,hu,hv,omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_reminimize_difference,hu,hv,p3gp_difference_zero_right]

theorem ff_phase_binary_same_initial_region (o : N) (c : Child (r248Arity z))
    (t : R) (y : H o) :
    let p := r249Base o z
    let u := S o t (r249Eta o z [c])
    let v := ffPhaseOutside o p y
    P o p (A o u v) = u ∧ P o p (D o u v) = u := by
  dsimp only
  apply ff_phase_same_initial_region
  · rw [omegaHaarCompletion_reminimize_scale,r249_eta_fixed]
  · exact ff_phase_outside_dark o _ y

private def v0 : PE := PE.var z
private def v1 : PE := PE.var (s z)
private def v2 : PE := PE.var (s (s z))

private theorem ffPhaseCert : polyCheck
    (((v0+v1)+(v1+v2)) + -((v0 + -v1) + -(v1 + -v2)))
    ((PE.one+PE.one)*(PE.one+PE.one)*v1) = true := by decide +kernel

theorem ff_phase_exact_energy_contrast (o : N) (x y : H o) :
    B o (A o x y) (A o x y) + -B o (D o x y) (D o x y) =
      ((𝟙+𝟙)*(𝟙+𝟙))*B o x y := by
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_comm o y x]
  exact polyCheck_sound (ρ := lookup [B o x x,B o x y,B o y y]) ffPhaseCert

def ffPhaseRead (o : N) (p : OmegaHaarAnchorIndex) (T : H o → H o) (v : H o) : R :=
  B o (P o p (T v)) (P o p (T v))

theorem ff_phase_filter_contrast (o : N) (p : OmegaHaarAnchorIndex) (T : H o → H o)
    (ha : ∀ u v, T (A o u v) = A o (T u) (T v))
    (hd : ∀ u v, T (D o u v) = D o (T u) (T v))
    (u v : H o) :
    ffPhaseRead o p T (A o u v) + -ffPhaseRead o p T (D o u v) =
      ((𝟙+𝟙)*(𝟙+𝟙))*B o (P o p (T u)) (P o p (T v)) := by
  simp only [ffPhaseRead,ha,hd,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_difference]
  exact ff_phase_exact_energy_contrast o _ _

theorem ff_phase_filter_dark_if_reducing (o : N) (p : OmegaHaarAnchorIndex) (T : H o → H o)
    (ha : ∀ u v, T (A o u v) = A o (T u) (T v))
    (hd : ∀ u v, T (D o u v) = D o (T u) (T v))
    (hc : ∀ u, P o p (T u) = T (P o p u))
    (h0 : T (Z o) = Z o) (u v : H o) (hv : P o p v = Z o) :
    ffPhaseRead o p T (A o u v) + -ffPhaseRead o p T (D o u v) = 𝟘 := by
  rw [ff_phase_filter_contrast o p T ha hd,hc v,hv,h0,omegaHaarCompletion_pair_zero_right,mul_zero]

def ffPhaseLinearFilter (o : N) (K : H o → H o) (t : R) (u : H o) : H o :=
  D o u (S o t (K u))

private theorem ffPhaseFilterAddCert : polyCheck
    ((v0+v1) + -(PE.var (s (s z))+PE.var (s (s (s z)))))
    ((v0 + -PE.var (s (s z))) + (v1 + -PE.var (s (s (s z))))) = true := by decide +kernel

private theorem ffPhaseFilterDiffCert : polyCheck
    ((v0 + -v1) + -(PE.var (s (s z)) + -PE.var (s (s (s z)))))
    ((v0 + -PE.var (s (s z))) + -(v1 + -PE.var (s (s (s z))))) = true := by decide +kernel

theorem ff_phase_linear_filter_add (o : N) (K : H o → H o) (t : R)
    (ha : ∀ u v, K (A o u v) = A o (K u) (K v)) (u v : H o) :
    ffPhaseLinearFilter o K t (A o u v) = A o (ffPhaseLinearFilter o K t u) (ffPhaseLinearFilter o K t v) := by
  apply omegaHaarCompletion_pair_ext o
  intro w
  unfold ffPhaseLinearFilter
  rw [ha,omegaHaarCompletion_scale_add]
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (ρ := lookup [B o w u,B o w v,B o w (S o t (K u)),B o w (S o t (K v))]) ffPhaseFilterAddCert

theorem ff_phase_linear_filter_diff (o : N) (K : H o → H o) (t : R)
    (hd : ∀ u v, K (D o u v) = D o (K u) (K v)) (u v : H o) :
    ffPhaseLinearFilter o K t (D o u v) = D o (ffPhaseLinearFilter o K t u) (ffPhaseLinearFilter o K t v) := by
  apply omegaHaarCompletion_pair_ext o
  intro w
  unfold ffPhaseLinearFilter
  rw [hd]
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  rw [left_distrib,mul_neg]
  exact polyCheck_sound (ρ := lookup [B o w u,B o w v,t*B o w (K u),t*B o w (K v)]) ffPhaseFilterDiffCert

def ffPhaseLinearContrast (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (t : R) (u v : H o) : R :=
  ffPhaseRead o p (ffPhaseLinearFilter o K t) (A o u v) +
    -ffPhaseRead o p (ffPhaseLinearFilter o K t) (D o u v)

private def fourPE : PE := (PE.one+PE.one)*(PE.one+PE.one)

private theorem ffPhaseCrossCert : polyCheck
    (fourPE * -(v0 * (v1 + -(v0*v2))))
    (fourPE*(-(v0*v1)+v0*(v0*v2))) = true := by decide +kernel

theorem ff_phase_linear_coefficients (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (t : R)
    (ha : ∀ u v, K (A o u v) = A o (K u) (K v))
    (hd : ∀ u v, K (D o u v) = D o (K u) (K v))
    (u v : H o) (hu : P o p u = u) (hv : P o p v = Z o) :
    ffPhaseLinearContrast o p K t u v =
      ((𝟙+𝟙)*(𝟙+𝟙)) * (-(t * B o u (P o p (K v))) +
        t*(t*B o (P o p (K u)) (P o p (K v)))) := by
  unfold ffPhaseLinearContrast
  rw [ff_phase_filter_contrast o p _ (ff_phase_linear_filter_add o K t ha) (ff_phase_linear_filter_diff o K t hd)]
  unfold ffPhaseLinearFilter
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hu,hv,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
  rw [zero_add]
  exact polyCheck_sound (ρ := lookup [t,B o u (P o p (K v)),B o (P o p (K u)) (P o p (K v))]) ffPhaseCrossCert

private theorem ffPhaseCancelCert : polyCheck
    (fourPE*(fourPE*(-(v0*v1)+v0*(v0*v2))) +
     -(fourPE*(-((v0+v0)*v1)+(v0+v0)*((v0+v0)*v2))))
    (-(fourPE*((v0+v0)*v1))) = true := by decide +kernel

theorem ff_phase_cancel_quadratic (o : N) (p : OmegaHaarAnchorIndex) (K : H o → H o) (t : R)
    (ha : ∀ u v, K (A o u v) = A o (K u) (K v))
    (hd : ∀ u v, K (D o u v) = D o (K u) (K v))
    (u v : H o) (hu : P o p u = u) (hv : P o p v = Z o) :
    ((𝟙+𝟙)*(𝟙+𝟙))*ffPhaseLinearContrast o p K t u v +
      -ffPhaseLinearContrast o p K (t+t) u v =
      -(((𝟙+𝟙)*(𝟙+𝟙))*((t+t)*B o u (P o p (K v)))) := by
  rw [ff_phase_linear_coefficients o p K t ha hd u v hu hv,
    ff_phase_linear_coefficients o p K (t+t) ha hd u v hu hv]
  exact polyCheck_sound (ρ := lookup [t,B o u (P o p (K v)),B o (P o p (K u)) (P o p (K v))]) ffPhaseCancelCert

theorem ff_phase_read_bounds (o : N) (p : OmegaHaarAnchorIndex) (T : H o → H o)
    (hT : ∀ u, B o (T u) (T u) ≤ B o u u) (u : H o) :
    𝟘 ≤ ffPhaseRead o p T u ∧ ffPhaseRead o p T u ≤ B o u u := by
  unfold ffPhaseRead
  refine ⟨omegaHaarCompletion_pair_nonneg o _,TreeR.le_trans ?_ (hT u)⟩
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_reminimize_energy_le o p _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_phase_outside_dark
#print axioms LocalStar.Rootless.ff_phase_same_initial_region
#print axioms LocalStar.Rootless.ff_phase_binary_same_initial_region
#print axioms LocalStar.Rootless.ff_phase_exact_energy_contrast
#print axioms LocalStar.Rootless.ff_phase_filter_contrast
#print axioms LocalStar.Rootless.ff_phase_filter_dark_if_reducing

#print axioms LocalStar.Rootless.ff_phase_linear_filter_add
#print axioms LocalStar.Rootless.ff_phase_linear_filter_diff
#print axioms LocalStar.Rootless.ff_phase_linear_coefficients
#print axioms LocalStar.Rootless.ff_phase_cancel_quadratic

#print axioms LocalStar.Rootless.ff_phase_read_bounds
