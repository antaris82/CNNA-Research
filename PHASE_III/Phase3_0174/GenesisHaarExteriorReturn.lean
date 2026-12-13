import Phase3_0104.MixedWitness
import Phase3_0105.Memory
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "a" => (fun p => r249Base p o)
local notation "d" => (fun p => r249Deep p o (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "c" => p3daBinaryChild
local notation "q" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))

abbrev ffOutsideU (p : N) := omegaHaarCompletion_responseStep p (a p) (d p)
abbrev ffOutsideEta (p : N) := r249Eta p o [c,c]
abbrev ffOutsideHidden (p : N) := omegaHaarAngleTransverse p (d p) r247L4 (ffOutsideEta p)

def ffOutsideDecay : TreeR QStar := -(ofQ (eps (K := QStar) TreeN.one))
def ffOutsideInflux : TreeR QStar := ofQ ((𝟙+𝟙+𝟙 : QStar) * eps (TreeN.succ (TreeN.succ TreeN.one)))
def ffOutsideEcho : TreeR QStar := -(ofQ ((𝟙+𝟙+𝟙 : QStar) * eps (TreeN.succ TreeN.one)))

private theorem angle (p : N) :
    OmegaHaarAngleMode p (a p) (d p) r247L4 (ffOutsideEta p) := by
  refine ⟨r249_eta_fixed p o [c,c], ?_⟩
  have he := r249_eta_eigen p o q (TreeN.zero_le _) [c,c]
  change omegaHaarAngle p (a p) (d p) (ffOutsideEta p) = S p (r249CL o q [c,c]) (ffOutsideEta p) at he
  rw [cnnaMixedBinarySixAngle] at he
  exact he

private theorem kdecay : omegaRealTwo * r247L4 + -𝟙 = ffOutsideDecay := by
  change (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ofQ r240LambdaQ6 + -ofQ (𝟙 : QStar) = _
  unfold ffOutsideDecay
  rw [← ofQ_add, ← ofQ_mul, ← ofQ_neg, ← ofQ_add, ← ofQ_neg]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem kinflux : omegaRealTwo * ((𝟙 + -r247L4)*r247L4) = ffOutsideInflux := by
  change (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ((ofQ (𝟙 : QStar) + -ofQ r240LambdaQ6)*ofQ r240LambdaQ6) = _
  unfold ffOutsideInflux
  rw [← ofQ_add, ← ofQ_neg, ← ofQ_add, ← ofQ_mul, ← ofQ_mul]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem kproduct : ffOutsideInflux * -omegaRealTwo = ffOutsideEcho := by
  unfold ffOutsideInflux ffOutsideEcho
  change ofQ _ * -(ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = _
  rw [← ofQ_add, ← ofQ_neg, ← ofQ_mul, ← ofQ_neg]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem residual_eq (p : N) (x : H p) (t : TreeR QStar) :
    R p (a p) (S p t x) = S p t (R p (a p) x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (omegaHaarCompletion_difference p (S p t x) (P p (a p) (S p t x))) =
    B p z (S p t (omegaHaarCompletion_difference p x (P p (a p) x)))
  rw [omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right, left_distrib, mul_neg]

private theorem residual_fixed (p : N) (x : H p) (hf : P p (a p) x = x) : R p (a p) x = Z p := by
  change omegaHaarCompletion_difference p x (P p (a p) x) = Z p
  rw [hf]
  exact (omegaHaarCompletion_difference_zero_iff p x x).mpr rfl

private theorem residual_dark (p : N) (x : H p) (hf : P p (a p) x = Z p) : R p (a p) x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (omegaHaarCompletion_difference p x (P p (a p) x)) = _
  rw [hf,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_outside_eta_step (p : N) : ffOutsideU p (ffOutsideEta p) =
    A p (S p ffOutsideDecay (ffOutsideEta p)) (S p (-omegaRealTwo) (ffOutsideHidden p)) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [r240_mode_step_U_pair p (a p) (d p) r247L4 _ z (angle p),kdecay,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,neg_mul]

theorem ff_outside_hidden_step (p : N) : ffOutsideU p (ffOutsideHidden p) =
    A p (S p ffOutsideInflux (ffOutsideEta p)) (S p ffOutsideDecay (ffOutsideHidden p)) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [r240_mode_step_Z_pair p (a p) (d p) r247L4 _ z (angle p),kdecay,kinflux,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]

theorem ff_outside_hidden_dark (p : N) : P p (a p) (ffOutsideHidden p) = Z p :=
  omegaHaarAngleTransverse_projector_zero p (a p) (d p) r247L4 _ (angle p)

private theorem u_scale (p : N) (x : H p) (t : TreeR QStar) :
    ffOutsideU p (S p t x) = S p t (ffOutsideU p x) := r247_iter_scale p (a p) (d p) TreeN.one x t

theorem ff_outside_hidden_survival (p : N) (t : TreeR QStar) :
    R p (a p) (ffOutsideU p (S p t (ffOutsideHidden p))) =
      S p (t * ffOutsideDecay) (ffOutsideHidden p) := by
  rw [u_scale,residual_eq,ff_outside_hidden_step,cnnaMemory_residual_add,residual_eq,residual_eq,
    residual_fixed p _ (angle p).1,residual_dark p _ (ff_outside_hidden_dark p)]
  rw [show S p ffOutsideInflux (Z p) = Z p from by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero],
    omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_mul]

theorem ff_outside_hidden_readout (p : N) (t : TreeR QStar) :
    P p (a p) (ffOutsideU p (S p t (ffOutsideHidden p))) =
      S p (t * ffOutsideInflux) (ffOutsideEta p) := by
  rw [u_scale,omegaHaarCompletion_reminimize_scale,ff_outside_hidden_step,
    omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,(angle p).1,ff_outside_hidden_dark]
  have hz : S p ffOutsideDecay (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [hz,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_mul]

def ffOutsideDelay : TreeN → TreeR QStar → TreeR QStar
  | .zero, t => t
  | .succ n, t => ffOutsideDelay n t * ffOutsideDecay

theorem ff_outside_hidden_delay (p : N) (n : TreeN) (t : TreeR QStar) :
    cnnaMemory_iter p (fun x => R p (a p) (ffOutsideU p x)) n (S p t (ffOutsideHidden p)) =
      S p (ffOutsideDelay n t) (ffOutsideHidden p) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change R p (a p) (ffOutsideU p (cnnaMemory_iter p _ n (S p t (ffOutsideHidden p)))) = _
    rw [ih, ff_outside_hidden_survival]
    rfl

abbrev ffOutsideMiddle (p : N) (x : H p) :=
  r247Emid p (a p) (d p) (r249CL o q [c,c]) (r249CN o q [c,c]) x

abbrev ffOutsideInput (p : N) (x : H p) : TreeR QStar :=
  r249CK o [c,c] * B p (P p (a p) x) (ffOutsideEta p)

theorem ff_outside_input_rank_one (p : N) (x : H p) :
    R p (a p) (ffOutsideU p (P p (a p) x)) =
      S p (ffOutsideInput p x * -omegaRealTwo) (ffOutsideHidden p) := by
  let y := P p (a p) x
  let l := r249CL o q [c,c]
  let n := r249CN o q [c,c]
  let v₀ := r247E0 p (a p) (d p) l n y
  let v₁ := r247E1 p (a p) (d p) l n y
  let v := ffOutsideMiddle p y
  obtain ⟨h₀,hv,h₁,hs,_⟩ := r249C_path_decomposition p o q (TreeN.zero_lt_succ _) c [c] y y
  change A p v₀ (A p v v₁) = y at hs
  have hy : P p (a p) y = y := omegaHaarCompletion_reminimize_idem p _ x
  have p₀ : OmegaHaarAngleMode p (a p) (d p) 𝟘 v₀ :=
    ⟨r247_quad_fixed p _ _ _ _ _ y hy,h₀⟩
  have p₁ : OmegaHaarAngleMode p (a p) (d p) 𝟙 v₁ :=
    ⟨r247_quad_fixed p _ _ _ _ _ y hy,h₁⟩
  have hs₀ : R p (a p) (ffOutsideU p v₀) = Z p := by
    rw [show ffOutsideU p v₀ = omegaHaarCompletion_neg p v₀ from r247_step_zero_mode p _ _ _ p₀]
    apply residual_fixed
    rw [omegaHaarCompletion_reminimize_neg,p₀.1]
  have hs₁ : R p (a p) (ffOutsideU p v₁) = Z p := by
    rw [show ffOutsideU p v₁ = v₁ from r247_step_one_mode p _ _ _ p₁]
    exact residual_fixed p _ p₁.1
  have vm : v = S p (ffOutsideInput p x) (ffOutsideEta p) :=
    r249C_path_rank_one p o q (TreeN.zero_lt_succ _) c [c] y
  have hzm : R p (a p) (ffOutsideU p (ffOutsideEta p)) = S p (-omegaRealTwo) (ffOutsideHidden p) := by
    rw [ff_outside_eta_step,cnnaMemory_residual_add,residual_eq,residual_eq,
      residual_fixed p _ (angle p).1,residual_dark p _ (ff_outside_hidden_dark p)]
    have hz : S p ffOutsideDecay (Z p) = Z p := by
      apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
    rw [hz,omegaHaarCompletion_zero_add]
  have hadd (u w : H p) : ffOutsideU p (A p u w) = A p (ffOutsideU p u) (ffOutsideU p w) :=
    r247_iter_add_vec p (a p) (d p) TreeN.one u w
  change R p (a p) (ffOutsideU p y) = _
  rw [← hs,hadd,hadd,cnnaMemory_residual_add,cnnaMemory_residual_add,hs₀,hs₁,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,vm,u_scale,residual_eq,hzm,
    omegaHaarCompletion_scale_mul]

theorem ff_outside_return_kernel (p : N) (n : TreeN) (x : H p) :
    P p (a p) (ffOutsideU p
      (cnnaMemory_iter p (fun y => R p (a p) (ffOutsideU p y)) n
        (R p (a p) (ffOutsideU p (P p (a p) x))))) =
      S p (ffOutsideDelay n (ffOutsideInput p x * -omegaRealTwo) * ffOutsideInflux) (ffOutsideEta p) := by
  rw [ff_outside_input_rank_one,ff_outside_hidden_delay,ff_outside_hidden_readout]

theorem ff_outside_first_return (p : N) (x : H p) :
    P p (a p) (ffOutsideU p (R p (a p) (ffOutsideU p (P p (a p) x)))) =
      S p (ffOutsideInput p x * ffOutsideEcho) (ffOutsideEta p) := by
  have h := ff_outside_return_kernel p o x
  change P p (a p) (ffOutsideU p (R p (a p) (ffOutsideU p (P p (a p) x)))) = S p ((ffOutsideInput p x * -omegaRealTwo) * ffOutsideInflux) (ffOutsideEta p) at h
  rw [h,mul_assoc,mul_comm (-omegaRealTwo) ffOutsideInflux,kproduct]

theorem ff_outside_exact_two_rounds (p : N) (x : H p) :
    P p (a p) (ffOutsideU p (ffOutsideU p (P p (a p) x))) =
      A p (P p (a p) (ffOutsideU p (P p (a p) (ffOutsideU p (P p (a p) x)))))
        (S p (ffOutsideInput p x * ffOutsideEcho) (ffOutsideEta p)) := by
  let y := ffOutsideU p (P p (a p) x)
  change P p (a p) (ffOutsideU p y) = _
  have hadd (u w : H p) : ffOutsideU p (A p u w) = A p (ffOutsideU p u) (ffOutsideU p w) :=
    r247_iter_add_vec p (a p) (d p) TreeN.one u w
  conv => lhs; rw [← omegaHaarCompletion_residual_decompose p (a p) y, hadd, omegaHaarCompletion_reminimize_add]
  rw [show P p (a p) (ffOutsideU p (R p (a p) y)) = _ from ff_outside_first_return p x]

private theorem algebra_two : ffOutsideDecay * ffOutsideDecay + -omegaRealTwo * ffOutsideInflux = ffOutsideDecay ∧
    ffOutsideDecay * -omegaRealTwo + -omegaRealTwo * ffOutsideDecay = omegaRealTwo := by
  constructor
  · change -(ofQ (eps (K := QStar) TreeN.one)) * -(ofQ (eps (K := QStar) TreeN.one)) +
      -(ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * ofQ ((𝟙+𝟙+𝟙 : QStar) * eps (TreeN.succ (TreeN.succ TreeN.one))) =
      -(ofQ (eps (K := QStar) TreeN.one))
    simp only [← ofQ_add, ← ofQ_neg, ← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  · change -(ofQ (eps (K := QStar) TreeN.one)) * -(ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) +
      -(ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) * -(ofQ (eps (K := QStar) TreeN.one)) =
      (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar))
    simp only [← ofQ_add, ← ofQ_neg, ← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

theorem ff_outside_eta_two (p : N) : ffOutsideU p (ffOutsideU p (ffOutsideEta p)) =
    A p (S p ffOutsideDecay (ffOutsideEta p)) (S p omegaRealTwo (ffOutsideHidden p)) := by
  have hadd (u w : H p) : ffOutsideU p (A p u w) = A p (ffOutsideU p u) (ffOutsideU p w) :=
    r247_iter_add_vec p (a p) (d p) TreeN.one u w
  conv => lhs; arg 2; rw [ff_outside_eta_step]
  rw [hadd,u_scale,u_scale,ff_outside_eta_step,ff_outside_hidden_step]
  simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]
  rw [omegaHaarCompletion_add_assoc,← omegaHaarCompletion_add_assoc p
    (S p (ffOutsideDecay * -omegaRealTwo) (ffOutsideHidden p)),omegaHaarCompletion_add_comm p
    (S p (ffOutsideDecay * -omegaRealTwo) (ffOutsideHidden p)) (S p (-omegaRealTwo * ffOutsideInflux) (ffOutsideEta p)),
    omegaHaarCompletion_add_assoc p (S p (-omegaRealTwo * ffOutsideInflux) (ffOutsideEta p)),
    ← omegaHaarCompletion_add_assoc, ← omegaHaarCompletion_scale_add_scalar,
    ← omegaHaarCompletion_scale_add_scalar, algebra_two.1, algebra_two.2]

theorem ff_outside_eta_three (p : N) :
    ffOutsideU p (ffOutsideU p (ffOutsideU p (ffOutsideEta p))) = ffOutsideEta p :=
  r247_three_quarter_mode p _ _ _ (angle p)

theorem ff_outside_indistinguishable_then_readable (p : N) :
    let x := ffOutsideU p (ffOutsideEta p)
    let y := ffOutsideU p x
    P p (a p) x = S p ffOutsideDecay (ffOutsideEta p) ∧
    P p (a p) y = S p ffOutsideDecay (ffOutsideEta p) ∧
    P p (a p) (ffOutsideU p x) = S p ffOutsideDecay (ffOutsideEta p) ∧
    P p (a p) (ffOutsideU p y) = ffOutsideEta p := by
  dsimp only
  have h (t : TreeR QStar) :
      P p (a p) (A p (S p ffOutsideDecay (ffOutsideEta p)) (S p t (ffOutsideHidden p))) =
        S p ffOutsideDecay (ffOutsideEta p) := by
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,(angle p).1,ff_outside_hidden_dark]
    have hz : S p t (Z p) = Z p := by
      apply omegaHaarCompletion_pair_ext p
      intro z
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
    rw [hz,omegaHaarCompletion_add_zero]
  have h₀ : P p (a p) (ffOutsideU p (ffOutsideEta p)) = S p ffOutsideDecay (ffOutsideEta p) := by
    rw [ff_outside_eta_step]
    exact h _
  have h₁ : P p (a p) (ffOutsideU p (ffOutsideU p (ffOutsideEta p))) = S p ffOutsideDecay (ffOutsideEta p) := by
    rw [ff_outside_eta_two]
    exact h _
  exact ⟨h₀,h₁,h₁, congrArg (P p (a p)) (ff_outside_eta_three p) |>.trans (angle p).1⟩

theorem ff_outside_eta_haar (p : N) :
    ffOutsideEta p = A p (S p (ofQ (inv (𝟙+𝟙) : QStar)) (p3daBinaryMode p [])) (p3daBinaryMode p [c]) := by
  unfold ffOutsideEta
  rw [r249_eta_cons,r249_eta_cons]
  change A p (S p (ofQ (inv (𝟙+𝟙) : QStar))
    (A p (S p (ofQ (inv (𝟙+𝟙) : QStar)) (Z p)) (p3daBinaryMode p []))) (p3daBinaryMode p [c]) = _
  have hz : S p (ofQ (inv (𝟙+𝟙) : QStar)) (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  rw [hz,omegaHaarCompletion_zero_add]

theorem ff_outside_same_invariants (p : N) {T : Type} (f : H p → T)
    (hf : ∀ x, f (ffOutsideU p x) = f x) :
    f (ffOutsideU p (ffOutsideEta p)) = f (ffOutsideU p (ffOutsideU p (ffOutsideEta p))) :=
  (hf _).symm

theorem ff_outside_next_readout_energy (p : N) :
    let x := ffOutsideU p (ffOutsideEta p)
    let y := ffOutsideU p x
    E p (P p (a p) (ffOutsideU p x)) = r247L4 * E p (ffOutsideEta p) ∧
    E p (P p (a p) (ffOutsideU p y)) = E p (ffOutsideEta p) := by
  obtain ⟨_,_,hx,hy⟩ := ff_outside_indistinguishable_then_readable p
  dsimp only
  rw [hx,hy,omegaHaarCompletion_energy_scale]
  have hc : ffOutsideDecay * ffOutsideDecay = r247L4 := by
    unfold ffOutsideDecay
    change -(ofQ (eps (K := QStar) TreeN.one)) * -(ofQ (eps (K := QStar) TreeN.one)) = ofQ r240LambdaQ6
    rw [← ofQ_neg,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  exact ⟨by rw [hc],rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outside_eta_step
#print axioms LocalStar.Rootless.ff_outside_hidden_step
#print axioms LocalStar.Rootless.ff_outside_hidden_dark
#print axioms LocalStar.Rootless.ff_outside_hidden_survival
#print axioms LocalStar.Rootless.ff_outside_hidden_readout
#print axioms LocalStar.Rootless.ff_outside_hidden_delay
#print axioms LocalStar.Rootless.ff_outside_input_rank_one
#print axioms LocalStar.Rootless.ff_outside_return_kernel
#print axioms LocalStar.Rootless.ff_outside_first_return
#print axioms LocalStar.Rootless.ff_outside_exact_two_rounds

#print axioms LocalStar.Rootless.ff_outside_eta_two
#print axioms LocalStar.Rootless.ff_outside_eta_three
#print axioms LocalStar.Rootless.ff_outside_indistinguishable_then_readable

#print axioms LocalStar.Rootless.ff_outside_eta_haar
#print axioms LocalStar.Rootless.ff_outside_same_invariants
#print axioms LocalStar.Rootless.ff_outside_next_readout_energy
