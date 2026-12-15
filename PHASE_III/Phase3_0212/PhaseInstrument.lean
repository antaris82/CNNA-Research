import Phase3_0185.GenesisDRPDelayDilation
import Phase3_0105.Memory
-- CL-51 (claim fd964c16419e4d93997dc6f9b1df2ba2): accepted candidate PhaseInstrument.lean, body verbatim; integrated as native module Phase3_0212.PhaseInstrument.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "Delay" => ffDRPDelayDilation
local notation "half" => TreeR.ofQ omegaHalfQ

private theorem p_residual (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    P p a (Q p a x) = Z p := by
  change P p a (D p x (P p a x)) = Z p
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

private theorem residual_p (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    Q p a (P p a x) = Z p := by
  change D p (P p a x) (P p a (P p a x)) = Z p
  rw [omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

private theorem residual_residual (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    Q p a (Q p a x) = Q p a x := by
  change D p (Q p a x) (P p a (Q p a x)) = Q p a x
  rw [p_residual,p3gp_difference_zero_right]

private theorem residual_zero (p : N) (a : OmegaHaarAnchorIndex) :
    Q p a (Z p) = Z p := by
  change D p (Z p) (P p a (Z p)) = Z p
  rw [omegaHaarCompletion_reminimize_zero,p3gp_difference_zero_right]

def p59Route (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) : H p × H p :=
  (A p (Q p a x) (P p a y), A p (P p a x) (Q p a y))

private theorem mix_p (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    P p a (A p (Q p a x) (P p a y)) = P p a y := by
  rw [omegaHaarCompletion_reminimize_add,p_residual,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_zero_add]

private theorem mix_q (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    Q p a (A p (Q p a x) (P p a y)) = Q p a x := by
  rw [cnnaMemory_residual_add,residual_residual,residual_p,omegaHaarCompletion_add_zero]

theorem p59_route_involution (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    p59Route p a (p59Route p a x y).1 (p59Route p a x y).2 = (x,y) := by
  unfold p59Route
  dsimp only
  rw [omegaHaarCompletion_add_comm p (P p a x) (Q p a y),
    mix_q,mix_p,mix_p,mix_q,omegaHaarCompletion_add_comm p (Q p a x) (P p a x),
    omegaHaarCompletion_residual_decompose,omegaHaarCompletion_residual_decompose]

private theorem pair_q_p (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    B p (Q p a x) (P p a y) = 𝟘 :=
  (omegaHaarCompletion_pair_comm _ _ _).trans (omegaHaarCompletion_reminimize_residual_pair_zero _ _ _ _)

private theorem pair_mix (p : N) (a : OmegaHaarAnchorIndex) (x y u v : H p) :
    B p (A p (Q p a x) (P p a y)) (A p (Q p a u) (P p a v)) =
      B p (Q p a x) (Q p a u) + B p (P p a y) (P p a v) := by
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,pair_q_p,omegaHaarCompletion_reminimize_residual_pair_zero,
    add_zero,zero_add]

private theorem pair_split (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    B p (Q p a x) (Q p a y) + B p (P p a x) (P p a y) = B p x y := by
  rw [← pair_mix,pair_decomp p a x,pair_decomp p a y]
where
  pair_decomp (p : N) (a : OmegaHaarAnchorIndex) (z : H p) :
      A p (Q p a z) (P p a z) = z :=
    (omegaHaarCompletion_add_comm _ _ _).trans (omegaHaarCompletion_residual_decompose _ _ _)

theorem p59_route_pair (p : N) (a : OmegaHaarAnchorIndex) (x y u v : H p) :
    B p (p59Route p a x y).1 (p59Route p a u v).1 +
      B p (p59Route p a x y).2 (p59Route p a u v).2 = B p x u + B p y v := by
  unfold p59Route
  dsimp only
  rw [omegaHaarCompletion_add_comm p (P p a x) (Q p a y),
    omegaHaarCompletion_add_comm p (P p a u) (Q p a v),pair_mix,pair_mix,
    add_add_add_comm,add_comm (B p (P p a y) (P p a v)) (B p (P p a x) (P p a u)),
    add_add_add_comm,pair_split,pair_split]

private theorem difference_add (p : N) (x y u v : H p) :
    D p (A p x u) (A p y v) = A p (D p x y) (D p u v) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    neg_add,add_add_add_comm]

private theorem sum_add (p : N) (x y u v : H p) :
    A p (A p x u) (A p y v) = A p (A p x y) (A p u v) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,add_add_add_comm]

private theorem delay_add (p : N) (g : FFLateralSite) (r : Bool) (x y u v : H p) :
    Delay p g r (A p x u) (A p y v) =
      (A p (Delay p g r x y).1 (Delay p g r u v).1, A p (Delay p g r x y).2 (Delay p g r u v).2) := by
  unfold ffDRPDelayDilation ffDRPDelayHalfPair
  dsimp only
  apply Prod.ext
  · dsimp only
    rw [sum_add p x y u v,difference_add p x y u v,ff_lateral_limit_add,
      sum_add,omegaHaarCompletion_scale_add]
  · dsimp only
    rw [sum_add p x y u v,difference_add p x y u v,ff_lateral_limit_add,
      difference_add,omegaHaarCompletion_scale_add]

private theorem delay_total (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    E p (Delay p g r x y).1 + E p (Delay p g r x y).2 = E p x + E p y :=
  (add_comm _ _).trans (ff_drp_delay_dilation_energy p g r x y)

theorem p59_delay_pair (p : N) (g : FFLateralSite) (r : Bool) (x y u v : H p) :
    B p (Delay p g r x y).1 (Delay p g r u v).1 +
      B p (Delay p g r x y).2 (Delay p g r u v).2 = B p x u + B p y v := by
  have hh := delay_total p g r (A p x u) (A p y v)
  rw [delay_add] at hh
  dsimp only at hh
  unfold omegaHaarCompletion_pair
  rw [← left_distrib,← left_distrib,add_add_add_comm,add_add_add_comm _ (-E p _) _ (-E p _),
    ← neg_add,← neg_add,delay_total,delay_total,hh,neg_add,neg_add,add_add_add_comm,add_add_add_comm,
    add_assoc (E p (A p x u) + E p (A p y v)) (-E p x + -E p y) (-E p u + -E p v),
    add_add_add_comm (-E p x) (-E p y) (-E p u) (-E p v),
    add_add_add_comm (E p (A p x u)) (E p (A p y v)) (-E p x + -E p u) (-E p y + -E p v),
    ← add_assoc (E p (A p x u)) (-E p x) (-E p u),
    ← add_assoc (E p (A p y v)) (-E p y) (-E p v)]

def p59Dilation (p : N) (g : FFLateralSite) (r : Bool) (x y z : H p) : H p × (H p × H p) :=
  let v := p59Route p (ffPhaseOutput g) x y
  (v.1, Delay p g r v.2 z)

def p59Inverse (p : N) (g : FFLateralSite) (r : Bool) (v : H p × (H p × H p)) :
    H p × (H p × H p) :=
  let w := Delay p g (!r) v.2.1 v.2.2
  let u := p59Route p (ffPhaseOutput g) v.1 w.1
  (u.1,u.2,w.2)

theorem p59_inverse_forward (p : N) (g : FFLateralSite) (r : Bool) (x y z : H p) :
    p59Inverse p g r (p59Dilation p g r x y z) = (x,y,z) := by
  unfold p59Inverse p59Dilation
  dsimp only
  rw [ff_drp_delay_dilation_inverse]
  dsimp only
  rw [p59_route_involution]

theorem p59_forward_inverse (p : N) (g : FFLateralSite) (r : Bool) (v : H p × (H p × H p)) :
    let w := p59Inverse p g r v
    p59Dilation p g r w.1 w.2.1 w.2.2 = v := by
  obtain ⟨x,y,z⟩ := v
  unfold p59Inverse p59Dilation
  dsimp only
  rw [p59_route_involution]
  dsimp only
  have h := ff_drp_delay_dilation_inverse p g (!r) y z
  cases r
  · exact congrArg (fun t => (x,t)) h
  · exact congrArg (fun t => (x,t)) h

theorem p59_dilation_pair (p : N) (g : FFLateralSite) (r : Bool) (x y z u v w : H p) :
    let l := p59Dilation p g r x y z
    let k := p59Dilation p g r u v w
    B p l.1 k.1 + (B p l.2.1 k.2.1 + B p l.2.2 k.2.2) = B p x u + (B p y v + B p z w) := by
  unfold p59Dilation
  dsimp only
  rw [p59_delay_pair,← add_assoc,p59_route_pair,add_assoc]

def p59Branches (p : N) (g : FFLateralSite) (x : H p) : H p × (H p × H p) :=
  p59Dilation p g false x (Z p) (Z p)

theorem p59_branches_exact (p : N) (g : FFLateralSite) (x : H p) :
    let a := ffPhaseOutput g
    let y := P p a x
    let u := ffLateralLimit p g false y
    p59Branches p g x = (Q p a x, S p half (A p y u), S p half (D p y u)) := by
  unfold p59Branches p59Dilation p59Route ffDRPDelayDilation ffDRPDelayHalfPair
  dsimp only
  rw [omegaHaarCompletion_reminimize_zero,residual_zero,omegaHaarCompletion_add_zero,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero,p3gp_difference_zero_right]

theorem p59_branches_effects (p : N) (g : FFLateralSite) (x : H p) :
    let a := ffPhaseOutput g
    let v := p59Branches p g x
    E p v.1 = E p (Q p a x) ∧ E p v.2.1 = ffPersistentPhaseEffect p g false x ∧
      E p v.2.2 = ffPersistentPhaseEffect p g true x := by
  unfold p59Branches p59Dilation p59Route
  dsimp only
  rw [omegaHaarCompletion_reminimize_zero,residual_zero,omegaHaarCompletion_add_zero,
    omegaHaarCompletion_add_zero]
  exact ⟨rfl,ff_drp_delay_dilation_vacuum p g x⟩

theorem p59_branches_pair_complete (p : N) (g : FFLateralSite) (x y : H p) :
    let v := p59Branches p g x
    let w := p59Branches p g y
    B p v.1 w.1 + (B p v.2.1 w.2.1 + B p v.2.2 w.2.2) = B p x y := by
  unfold p59Branches
  dsimp only
  rw [p59_dilation_pair,omegaHaarCompletion_pair_zero_right,add_zero,add_zero]

theorem p59_branches_energy_complete (p : N) (g : FFLateralSite) (x : H p) :
    let v := p59Branches p g x
    E p v.1 + (E p v.2.1 + E p v.2.2) = E p x := by
  have h := p59_branches_pair_complete p g x x
  dsimp only at h
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at h
  exact h

theorem p59_branches_nonneg (p : N) (g : FFLateralSite) (x : H p) :
    let v := p59Branches p g x
    𝟘 ≤ E p v.1 ∧ 𝟘 ≤ E p v.2.1 ∧ 𝟘 ≤ E p v.2.2 :=
  ⟨omegaHaarCompletion_energy_nonneg _ _,omegaHaarCompletion_energy_nonneg _ _,
    omegaHaarCompletion_energy_nonneg _ _⟩

theorem p59_flag_zero_iff_captured (p : N) (g : FFLateralSite) (x : H p) :
    (p59Branches p g x).1 = Z p ↔ P p (ffPhaseOutput g) x = x := by
  rw [p59_branches_exact]
  change D p x (P p (ffPhaseOutput g) x) = Z p ↔ P p (ffPhaseOutput g) x = x
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).trans eq_comm

theorem p59_branches_capture_reconstruct (p : N) (g : FFLateralSite) (x : H p) :
    let v := p59Branches p g x
    let y := P p (ffPhaseOutput g) x
    A p v.2.1 v.2.2 = y ∧ D p v.2.1 v.2.2 = ffLateralLimit p g false y := by
  dsimp only
  rw [p59_branches_exact]
  exact ⟨ff_drp_delay_half_pair_sum _ _ _,ff_drp_delay_half_pair_difference _ _ _⟩

theorem p59_branches_initial_dark (p : N) (g : FFLateralSite) (t : TreeR QStar) :
    let x := ffPersistentPhaseInput p g t
    let v := p59Branches p g x
    E p v.1 = E p x ∧ E p v.2.1 = 𝟘 ∧ E p v.2.2 = 𝟘 := by
  dsimp only
  obtain ⟨h0,hp,hm⟩ := p59_branches_effects p g (ffPersistentPhaseInput p g t)
  rw [ff_phase_effect_initial_dark] at hp hm
  have hh : Q p (ffPhaseOutput g) (ffPersistentPhaseInput p g t) = ffPersistentPhaseInput p g t := by
    change D p (ffPersistentPhaseInput p g t) (P p (ffPhaseOutput g) (ffPersistentPhaseInput p g t)) = _
    rw [ff_phase_input_dark,p3gp_difference_zero_right]
  rw [h0,hh]
  exact ⟨rfl,hp,hm⟩


theorem p59_three_positive_branches_fixture (p : N) (g : FFLateralSite) :
    let x := A p (ffPersistentPhaseInput p g 𝟘) (ffPersistentOutputFlat p g TreeN.one)
    let v := p59Branches p g x
    E p v.1 = 𝟙 ∧ E p v.2.1 = half ∧ E p v.2.2 = half := by
  let u := ffPersistentPhaseInput p g 𝟘
  let y := ffPersistentOutputFlat p g TreeN.one
  let a := ffPhaseOutput g
  have hd : P p a u = Z p := ff_phase_input_dark p g 𝟘
  have hy : P p a y = y := ff_stationarity_flat_fixed p g TreeN.one
  have hx : P p a (A p u y) = P p a y := by
    rw [omegaHaarCompletion_reminimize_add,hd,omegaHaarCompletion_zero_add]
  have hQ : Q p a (A p u y) = u := by
    have hq : Q p a y = Z p := by rw [← hy,residual_p]
    rw [cnnaMemory_residual_add,hq,omegaHaarCompletion_add_zero]
    change D p u (P p a u) = u
    rw [hd,p3gp_difference_zero_right]
  have he : E p u = 𝟙 := by
    dsimp only [u]
    rw [ff_phase_input_energy,zero_mul,add_zero]
  have hsame (r : Bool) : ffPersistentPhaseEffect p g r (A p u y) =
      ffPersistentPhaseEffect p g r y := by
    unfold ffPersistentPhaseEffect
    rw [hx]
  have htwo : half * (𝟙+𝟙) = 𝟙 := by
    rw [← omegaRealTwo_mul_eq_add,omegaRealHalf_two_mul]
  have hm : ffPersistentPhaseEffect p g true y = half := by
    have hh : omegaHalfQ = eps (K := QStar) TreeN.one :=
      of_decide_eq_true (inst := decEqK _ _) rfl
    change ffPersistentPhaseEffect p g true (ffPersistentOutputFlat p g (TreeN.succ TreeN.zero)) = half
    rw [ff_stationarity_flat_defect_effect,← hh,mul_assoc,htwo,mul_one]
  have hb : half + half = 𝟙 := by
    rw [← omegaRealTwo_mul_eq_add,mul_comm]
    rw [← omegaRealTwo_mul_eq_add] at htwo
    exact htwo
  have hp : ffPersistentPhaseEffect p g false y = half := by
    have h := ff_stationarity_flat_effect_balance p g TreeN.one
    change ffPersistentPhaseEffect p g true y + ffPersistentPhaseEffect p g false y = _ at h
    rw [hm,natCast_one,ofQ_one,← hb] at h
    exact CRing.add_left_cancel h
  obtain ⟨hb0,hbp,hbm⟩ := p59_branches_effects p g (A p u y)
  rw [hQ,he] at hb0
  rw [hsame,hp] at hbp
  rw [hsame,hm] at hbm
  exact ⟨hb0,hbp,hbm⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p59Route
#print axioms LocalStar.Rootless.p59_route_involution
#print axioms LocalStar.Rootless.p59_route_pair
#print axioms LocalStar.Rootless.p59_delay_pair
#print axioms LocalStar.Rootless.p59Dilation
#print axioms LocalStar.Rootless.p59Inverse
#print axioms LocalStar.Rootless.p59_inverse_forward
#print axioms LocalStar.Rootless.p59_forward_inverse
#print axioms LocalStar.Rootless.p59_dilation_pair
#print axioms LocalStar.Rootless.p59Branches
#print axioms LocalStar.Rootless.p59_branches_exact
#print axioms LocalStar.Rootless.p59_branches_effects
#print axioms LocalStar.Rootless.p59_branches_pair_complete
#print axioms LocalStar.Rootless.p59_branches_energy_complete
#print axioms LocalStar.Rootless.p59_branches_nonneg
#print axioms LocalStar.Rootless.p59_flag_zero_iff_captured
#print axioms LocalStar.Rootless.p59_branches_capture_reconstruct
#print axioms LocalStar.Rootless.p59_branches_initial_dark
#print axioms LocalStar.Rootless.p59_three_positive_branches_fixture
