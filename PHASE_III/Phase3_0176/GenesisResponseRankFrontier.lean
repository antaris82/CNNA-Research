import Phase3_0174.GenesisHaarExteriorReturn
import Phase3_0152.PrimitiveWordSupport
import Phase3_0148.GenesisEdgePreparation

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => p3selTransport
local notation "L" => (fun t => r237TranslateAnchor (-t))
local notation "U" => omegaHaarCompletion_responseStep
local notation "I" => omegaHaarCompletion_responseIterate
local notation "a₀" => (fun p => r249Base p o)
local notation "q" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))
local notation "c" => p3daBinaryChild
local notation "d₀" => (fun p => r249Deep p o q [c,c])

def ffFrontierK (p : N) (a d : OmegaHaarAnchorIndex) (n : TreeN) (x : H p) : H p :=
  P p a (U p a d (cnnaMemory_iter p (fun y => R p a (U p a d y)) n (R p a (U p a d (P p a x)))))

theorem ff_frontier_period_six (p : N) (x : H p) : I p (a₀ p) (d₀ p) r247Six x = x := by
  apply r247_period_six_of_cubic
  intro y
  have hh := r249C_path_poly p o q (TreeN.zero_le _) c [c] y
  rw [cnnaMixedBinarySixAngle] at hh
  exact hh

private def ffFrontierPad : TreeN → TreeN
  | .zero => .zero
  | .succ n => TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (ffFrontierPad n)))))

private theorem ff_frontier_pad_returns (p : N) (n : TreeN) (x : H p) :
    I p (a₀ p) (d₀ p) (n+ffFrontierPad n) x = x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change I p (a₀ p) (d₀ p) (TreeN.succ n + ffFrontierPad (TreeN.succ n)) x = x
    have hn : TreeN.succ n + ffFrontierPad (TreeN.succ n) = r247Six + (n + ffFrontierPad n) := by
      change TreeN.succ n + TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (ffFrontierPad n))))) = _
      rw [TreeN.succ_add,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ]
      rfl
    rw [hn,omegaHaarCompletion_responseIterate_add,ih,ff_frontier_period_six]

theorem ff_frontier_permanent_label_already_present (p : N) {V : Type} (f : H p → V)
    (x : H p) (n : TreeN) (v : V)
    (hv : ∀ m, f (P p (a₀ p) (I p (a₀ p) (d₀ p) (n+m) x)) = v) :
    f (P p (a₀ p) x) = v := by
  have ht := hv (ffFrontierPad n)
  rw [ff_frontier_pad_returns] at ht
  exact ht

theorem ff_frontier_same_region_no_distinct_permanent_labels (p : N) {V : Type}
    (f : H p → V) (x y : H p) (n m : TreeN) (v w : V) (hp : P p (a₀ p) x = P p (a₀ p) y)
    (hv : ∀ k, f (P p (a₀ p) (I p (a₀ p) (d₀ p) (n+k) x)) = v)
    (hw : ∀ k, f (P p (a₀ p) (I p (a₀ p) (d₀ p) (m+k) y)) = w) :
    v = w :=
  (ff_frontier_permanent_label_already_present p f x n v hv).symm.trans
    ((congrArg f hp).trans (ff_frontier_permanent_label_already_present p f y m w hw))

private theorem ff_frontier_transport_residual (p : N) (t : TreeZ) (a : OmegaHaarAnchorIndex) (x : H p) :
    T t p (R p a x) = R p (L t a) (T t p x) := by
  change T t p (omegaHaarCompletion_difference p x (P p a x)) =
    omegaHaarCompletion_difference p (T t p x) (P p (L t a) (T t p x))
  rw [p3gp_transport_difference,p3sel_transport_covariant]

theorem ff_frontier_transport_step (p : N) (t : TreeZ) (a d : OmegaHaarAnchorIndex) (x : H p) :
    T t p (U p a d x) = U p (L t a) (L t d) (T t p x) := by
  unfold omegaHaarCompletion_responseStep
  rw [p3ps_transport_reflection,p3ps_transport_reflection]

private theorem ff_frontier_transport_hidden (p : N) (t : TreeZ) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (x : H p) :
    T t p (cnnaMemory_iter p (fun y => R p a (U p a d y)) n x) =
      cnnaMemory_iter p (fun y => R p (L t a) (U p (L t a) (L t d) y)) n (T t p x) := by
  induction n with
  | nil => rfl
  | cons k n ih =>
    cases k
    change T t p (R p a (U p a d (cnnaMemory_iter p _ n x))) =
      R p (L t a) (U p (L t a) (L t d) (cnnaMemory_iter p _ n (T t p x)))
    rw [ff_frontier_transport_residual,ff_frontier_transport_step,ih]

theorem ff_frontier_transport_kernel (p : N) (t : TreeZ) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (x : H p) :
    T t p (ffFrontierK p a d n x) = ffFrontierK p (L t a) (L t d) n (T t p x) := by
  unfold ffFrontierK
  rw [p3sel_transport_covariant,ff_frontier_transport_step,ff_frontier_transport_hidden,
    ff_frontier_transport_residual,ff_frontier_transport_step,p3sel_transport_covariant]

def ffFrontierShiftedHidden (p : N) (t : TreeZ) : H p :=
  omegaHaarAngleTransverse p (L t (d₀ p)) r247L4 (T t p (ffOutsideEta p))

theorem ff_frontier_transport_hidden_mode (p : N) (t : TreeZ) :
    T t p (ffOutsideHidden p) = ffFrontierShiftedHidden p t := by
  unfold ffFrontierShiftedHidden ffOutsideHidden omegaHaarAngleTransverse
  rw [p3gp_transport_difference,p3sel_transport_covariant,p3sel_transport_scale]

theorem ff_frontier_transport_signed_information (p : N) (t : TreeZ) (x : H p) :
    B p (ffFrontierShiftedHidden p t) (T t p x) = B p (ffOutsideHidden p) x := by
  rw [← ff_frontier_transport_hidden_mode,p3sel_transport_pair]

theorem ff_frontier_environment_angle (p : N) (b d : TreeN) (hb : TreeN.PathLE b d)
    (i : Child (r248Arity b)) (w : R248Word b) :
    OmegaHaarAngleMode p (r249Base p b) (r249Deep p b d (i::w)) (r249CL b d (i::w))
      (r249Eta p b (i::w)) :=
  ⟨r249_eta_fixed p b _,r249_eta_eigen p b d hb _⟩

theorem ff_frontier_senary_root_vs_deeper :
    r249CL o q [c] = ofQ (inv (natCast (TreeN.succ q) : QStar)) ∧
    r249CL o q [c,c] = r247L4 := by
  constructor
  · apply congrArg ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  · exact cnnaMixedBinarySixAngle

local notation "A" => omegaHaarCompletion_add

def ffFrontierModeTrace (l : TreeR QStar) : TreeR QStar := omegaRealTwo*l + -𝟙

def ffFrontierModeGain (l : TreeR QStar) : TreeR QStar := omegaRealTwo*((𝟙 + -l)*l)

def ffFrontierModeDelay (l : TreeR QStar) : TreeN → TreeR QStar
  | .zero => -omegaRealTwo
  | .succ n => ffFrontierModeDelay l n * ffFrontierModeTrace l

private theorem scale_zero_vec (p : N) (t : TreeR QStar) : S p t (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

private theorem residual_vec (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (t : TreeR QStar) :
    R p a (S p t x) = S p t (R p a x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (omegaHaarCompletion_difference p (S p t x) (P p a (S p t x))) =
    B p z (S p t (omegaHaarCompletion_difference p x (P p a x)))
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

private theorem residual_of_fixed (p : N) (a : OmegaHaarAnchorIndex) (v : H p) (hv : P p a v = v) :
    R p a v = Z p := by
  change omegaHaarCompletion_difference p v (P p a v) = Z p
  rw [hv]
  exact (omegaHaarCompletion_difference_zero_iff p v v).mpr rfl

private theorem residual_of_dark (p : N) (a : OmegaHaarAnchorIndex) (v : H p) (hv : P p a v = Z p) :
    R p a v = v := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (omegaHaarCompletion_difference p v (P p a v)) = _
  rw [hv,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem ff_frontier_mode_kernel (p : N) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (v : H p) (hv : OmegaHaarAngleMode p a d l v) (n : TreeN) :
    ffFrontierK p a d n v = S p (ffFrontierModeDelay l n * ffFrontierModeGain l) v := by
  let w := omegaHaarAngleTransverse p d l v
  have hw : P p a w = Z p := omegaHaarAngleTransverse_projector_zero p a d l v hv
  have hv_step : U p a d v = A p (S p (ffFrontierModeTrace l) v) (S p (-omegaRealTwo) w) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [r240_mode_step_U_pair p a d l v z hv,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]
    rfl
  have hw_step : U p a d w =
      A p (S p (ffFrontierModeGain l) v) (S p (ffFrontierModeTrace l) w) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [r240_mode_step_Z_pair p a d l v z hv,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    rfl
  have hscale (x : H p) (t : TreeR QStar) : U p a d (S p t x) = S p t (U p a d x) :=
    r247_iter_scale p a d TreeN.one x t
  have hs : R p a (U p a d (P p a v)) = S p (-omegaRealTwo) w := by
    rw [hv.1,hv_step,cnnaMemory_residual_add,residual_vec,residual_vec,residual_of_fixed p a v hv.1,
      residual_of_dark p a w hw,scale_zero_vec,omegaHaarCompletion_zero_add]
  have hiter (k : TreeN) :
      cnnaMemory_iter p (fun y => R p a (U p a d y)) k (S p (-omegaRealTwo) w) =
        S p (ffFrontierModeDelay l k) w := by
    induction k with
    | nil => rfl
    | cons u k ih =>
      cases u
      change R p a (U p a d (cnnaMemory_iter p _ k (S p (-omegaRealTwo) w))) = _
      rw [ih,hscale,residual_vec,hw_step,cnnaMemory_residual_add,residual_vec,residual_vec,
        residual_of_fixed p a v hv.1,residual_of_dark p a w hw,scale_zero_vec,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_mul]
      rfl
  unfold ffFrontierK
  rw [hs,hiter,hscale,omegaHaarCompletion_reminimize_scale,hw_step,
    omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,hv.1,hw,scale_zero_vec,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_mul]

theorem ff_frontier_actual_arity_kernels (p : N) (b d : TreeN) (hb : TreeN.PathLE b d)
    (i : Child (r248Arity b)) (w : R248Word b) (n : TreeN) :
    let l := r249CL b d (i::w)
    let v := r249Eta p b (i::w)
    ffFrontierK p (r249Base p b) (r249Deep p b d (i::w)) n v =
      S p (ffFrontierModeDelay l n * ffFrontierModeGain l) v :=
  ff_frontier_mode_kernel p _ _ _ _ (ff_frontier_environment_angle p b d hb i w) n

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_frontier_period_six
#print axioms LocalStar.Rootless.ff_frontier_permanent_label_already_present
#print axioms LocalStar.Rootless.ff_frontier_same_region_no_distinct_permanent_labels
#print axioms LocalStar.Rootless.ff_frontier_transport_step
#print axioms LocalStar.Rootless.ff_frontier_transport_kernel
#print axioms LocalStar.Rootless.ff_frontier_transport_hidden_mode
#print axioms LocalStar.Rootless.ff_frontier_transport_signed_information
#print axioms LocalStar.Rootless.ff_frontier_environment_angle
#print axioms LocalStar.Rootless.ff_frontier_senary_root_vs_deeper

#print axioms LocalStar.Rootless.ff_frontier_mode_kernel
#print axioms LocalStar.Rootless.ff_frontier_actual_arity_kernels
