import Phase3_0173.GenesisComplexCutObstruction
import Phase3_0169.GenesisPhaseDiscrimination

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "C" => ffComplexCut
local notation "E" => r181ResponseEval
local notation "st" => r181ResponseStar
local notation "En" => omegaHaarCompletion_energy

theorem ff_lateral_limit_pair (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    B p (L p g r x) (L p g r y) = B p x y := by
  unfold omegaHaarCompletion_pair
  rw [← ff_lateral_limit_add,ff_lateral_limit_energy,ff_lateral_limit_energy,ff_lateral_limit_energy]

theorem ff_lateral_limit_off_bank (p : N) (g : FFLateralSite) (r : Bool) (x : H p)
    (hx : ∀ j, B p (X p g j) x = 𝟘 ∧ B p (Y p g j) x = 𝟘) : L p g r x = x := by
  apply omegaHaarCompletion_limit_unique p _ _ _ (ff_lateral_limit p g r x)
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  refine ⟨o,fun m _ => ?_⟩
  have he := ff_window_fixed_off_bank p g.node g.arity g.out g.inlet
    (fun h => g.separate (congrArg Child.idx h)) m x (fun j _ => hx j)
  have hf : E p (ffWindowDirection p g r m) x = x := by
    cases r
    · exact he.1
    · exact he.2
  rw [hf]
  unfold r73HaarSqDist
  rw [(omegaHaarCompletion_difference_zero_iff p x x).2 rfl,
    ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

theorem ff_lateral_limit_entry_pullback (p : N) (g : FFLateralSite) (x : H p) :
    B p (X p g o) (L p g false x) = B p (Y p g o) x := by
  rw [← (ff_lateral_limit_arrows p g o).1,ff_lateral_limit_pair]

private theorem ff_capture_cycle_inside (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (C g) x = x) : P p (C g) (ffLateralCycle p (X p g) l x) = ffLateralCycle p (X p g) l x := by
  induction l with
  | nil => exact hx
  | cons c l ih =>
    cases c
    let d := D p (X p g o) (X p g (TreeN.succ l))
    let v := ffLateralCycle p (X p g) l x
    change P p (C g) (D p v (S p (B p d v) d)) = D p v (S p (B p d v) d)
    have hd : P p (C g) d = d := by
      unfold d
      rw [omegaHaarCompletion_reminimize_difference]
      change D p (P p (ffBufferRead g.node g.arity g.out) (X p g o))
        (P p (ffBufferRead g.node g.arity g.out) (X p g (TreeN.succ l))) = _
      exact congr (congrArg (D p) (ff_buffer_read_same p g.node g.arity g.out o)) (ff_buffer_read_same p g.node g.arity g.out (TreeN.succ l))
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hd,ih]

private theorem ff_capture_inlet_star_pass (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (C g) x = x) :
    E p (st (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l)) x = x := by
  let T := ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l
  have hg := ff_buffer_arm_gram p g.node g.arity g.inlet
  have hpass : E p T x = x := by
    unfold T
    rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ hg]
    apply ff_cycle_external
    intro j
    change B p (Y p g j) x = 𝟘
    rw [← hx,← omegaHaarCompletion_reminimize_selfAdjoint]
    change B p (P p (ffBufferRead g.node g.arity g.out) (Y p g j)) x = 𝟘
    rw [show P p (ffBufferRead g.node g.arity g.out) (Y p g j) = Z p from ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j,omegaHaarCompletion_pair_zero_left]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← r181ResponseStar_pair]
  change B p (E p T y) x = _
  calc
    B p (E p T y) x = B p (E p T y) (E p T x) := congrArg (B p (E p T y)) hpass.symm
    _ = B p y x := by
      unfold T
      rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ hg,ff_buffer_eval_cycle p g.node g.arity _ _ _ hg]
      exact ff_cycle_pair_preserved p _ hg _ _ _

private def q0 : PE := PE.var o
private def q1 : PE := PE.var (TreeN.succ o)
private def q2 : PE := PE.var (TreeN.succ (TreeN.succ o))
private def q3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ o)))
private theorem ffCaptureLeakCert : polyCheck
    ((q0 + -(q1*(q2 + -q3))) + -(q0 + -(q1*q2))) (q1*q3) = true := by decide +kernel

theorem ff_lateral_window_outgoing_leak (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (C g) x = x) :
    D p (E p (ffWindowDirection p g false l) x) (P p (C g) (E p (ffWindowDirection p g false l) x)) =
      S p (B p (X p g l) x) (Y p g l) := by
  let T := ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.out) l
  let v := E p T x
  have hg := ff_buffer_arm_gram p g.node g.arity g.out
  have hf : P p (C g) v = v := by
    unfold v T
    rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ hg]
    exact ff_capture_cycle_inside p g l x hx
  have ht : E p T (X p g l) = X p g o := by
    unfold T
    rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ hg]
    exact ff_cycle_top p _ hg l
  have hp : B p (X p g o) v = B p (X p g l) x := by
    rw [← ht]
    unfold v T
    rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ hg,ff_buffer_eval_cycle p g.node g.arity _ _ _ hg]
    exact ff_cycle_pair_preserved p _ hg _ _ _
  have hi : B p (Y p g l) v = 𝟘 := by
    rw [← hf,← omegaHaarCompletion_reminimize_selfAdjoint]
    change B p (P p (ffBufferRead g.node g.arity g.out) (Y p g l)) v = 𝟘
    rw [show P p (ffBufferRead g.node g.arity g.out) (Y p g l) = Z p from ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate l,omegaHaarCompletion_pair_zero_left]
  have ho : P p (C g) (X p g o) = X p g o := ff_buffer_read_same p g.node g.arity g.out o
  have hd : P p (C g) (Y p g l) = Z p := ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate l
  have he : E p (ffWindowDirection p g false l) x =
      D p v (S p (B p (X p g l) x) (D p (X p g o) (Y p g l))) := by
    change E p (ffBufferSwap p g.node g.arity (ffBufferWord g.arity g.out o) (ffBufferWord g.arity g.inlet l))
      (E p T (E p (st (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l)) x)) = _
    rw [ff_capture_inlet_star_pass p g l x hx,ff_buffer_eval_swap p g.node g.arity _ _ _ (hg.1 o)]
    unfold ffJointSwap p3jrDyad
    change D p v (S p (B p (D p (X p g o) (Y p g l)) v) (D p (X p g o) (Y p g l))) = _
    rw [omegaHaarCompletion_pair_difference_left,hp,hi,neg_zero,add_zero]
  rw [he,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_difference,hf,ho,hd,p3gp_difference_zero_right]
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  exact polyCheck_sound (ρ := lookup [B p y v,B p (X p g l) x,B p y (X p g o),B p y (Y p g l)]) ffCaptureLeakCert

theorem ff_lateral_limit_outgoing (p : N) (g : FFLateralSite) (x : H p)
    (hx : P p (C g) x = x) : P p (C g) (L p g false x) = L p g false x := by
  let V := fun l => E p (ffWindowDirection p g false l) x
  let W := fun l => P p (C g) (V l)
  let R := fun l => D p (V l) (W l)
  have hv := ff_lateral_limit p g false x
  have hw := r73_reminimize_strongContinuous p (C g) _ _ hv
  have hr : OmegaHaarCompletionConverges p R (Z p) := by
    apply (r73_haarConverges_iff_sqDist p _ _).2
    intro k
    obtain ⟨m,hm⟩ := ff_tail_uniform_sector p x k
    refine ⟨m,fun l hl => ?_⟩
    rw [p3g_sqdist_symm]
    change En p (D p (R l) (Z p)) ≤ _
    rw [p3gp_difference_zero_right]
    change En p (D p (E p (ffWindowDirection p g false l) x) (P p (C g) (E p (ffWindowDirection p g false l) x))) ≤ _
    rw [ff_lateral_window_outgoing_leak p g l x hx,omegaHaarCompletion_energy_scale,
      ← omegaHaarCompletion_pair_self p (Y p g l),show B p (Y p g l) (Y p g l) = 𝟙 from (ff_buffer_arm_gram p g.node g.arity g.inlet).1 l,mul_one]
    let a := ffTailArm g.node g.arity g.out l
    have ha : P p a (X p g l) = X p g l := ff_window_front_contains p g.node g.arity g.out l l (TreeN.le_refl l)
    have hp : B p (X p g l) x = B p (X p g l) (P p a x) := by
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,ha]
    rw [hp]
    have hbound := ff_amp_unit_pair_square p (X p g l) (P p a x) ((ff_buffer_arm_gram p g.node g.arity g.out).1 l)
    rw [omegaHaarCompletion_pair_self] at hbound
    apply TreeR.le_trans hbound
    apply hm a
    unfold a
    have hd := ff_tail_arm_depth g.z g.height g.side g.address g.arity g.out l
    change TreeN.PathLT m (ffSideDepth (ffTailArm (OmegaNode.side g.z g.height g.side g.address) g.arity g.out l).root)
    rw [hd]
    exact TreeN.lt_of_le_of_lt hl (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self l) (TreeN.le_add _ _))
  have he : L p g false x = A p (Z p) (P p (C g) (L p g false x)) := by
    apply p3h_limit_add p R W V (Z p) _ _ hr hw hv
    intro l
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]
  rw [omegaHaarCompletion_zero_add] at he
  exact he.symm

theorem ff_lateral_limit_cut_capture (p : N) (g : FFLateralSite) (x : H p) :
    L p g true (P p (C g) (L p g false x)) =
      A p (P p (C g) x) (S p (B p (Y p g o) x) (Y p g o)) := by
  let u := P p (C g) x
  let v := D p x u
  have hs : x = A p v u := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_assoc,neg_add_cancel,add_zero]
  have hv : P p (C g) (L p g false v) = S p (B p (Y p g o) x) (X p g o) := ff_complex_cut_rank_one p g x
  have hu : P p (C g) u = u := omegaHaarCompletion_reminimize_idem p _ _
  have hf := ff_lateral_limit_outgoing p g u hu
  have he : P p (C g) (L p g false x) = A p (S p (B p (Y p g o) x) (X p g o)) (L p g false u) := by
    calc
      _ = P p (C g) (L p g false (A p v u)) := congrArg (fun y => P p (C g) (L p g false y)) hs
      _ = _ := by rw [ff_lateral_limit_add,omegaHaarCompletion_reminimize_add,hv,hf]
  rw [he,ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).2.2.2.1]
  have hi := ff_lateral_limit_inverse p g false u
  change L p g true (L p g false u) = u at hi
  rw [hi,omegaHaarCompletion_add_comm]

theorem ff_lateral_limit_capture_energy (p : N) (g : FFLateralSite) (x : H p) :
    En p (P p (C g) (L p g false x)) =
      En p (P p (C g) x) + B p (Y p g o) x * B p (Y p g o) x := by
  have h := ff_lateral_limit_cut_capture p g x
  have hi := ff_lateral_limit_inverse p g true (P p (C g) (L p g false x))
  change L p g false (L p g true (P p (C g) (L p g false x))) = _ at hi
  have he : B p (L p g false x) (P p (C g) (L p g false x)) =
      B p x (L p g true (P p (C g) (L p g false x))) := by
    rw [← ff_lateral_limit_pair p g false x (L p g true (P p (C g) (L p g false x))),hi]
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,he,h,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p x (Y p g o)]
  have hh : B p x (P p (C g) x) = En p (P p (C g) x) := by
    calc
      _ = B p x (P p (C g) (P p (C g) x)) := by rw [omegaHaarCompletion_reminimize_idem]
      _ = B p (P p (C g) x) (P p (C g) x) := (omegaHaarCompletion_reminimize_selfAdjoint p _ _ _).symm
      _ = _ := omegaHaarCompletion_pair_self p _
  rw [hh]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_lateral_limit_pair
#print axioms LocalStar.Rootless.ff_lateral_limit_off_bank
#print axioms LocalStar.Rootless.ff_lateral_limit_entry_pullback
#print axioms LocalStar.Rootless.ff_lateral_window_outgoing_leak
#print axioms LocalStar.Rootless.ff_lateral_limit_outgoing
#print axioms LocalStar.Rootless.ff_lateral_limit_cut_capture
#print axioms LocalStar.Rootless.ff_lateral_limit_capture_energy
