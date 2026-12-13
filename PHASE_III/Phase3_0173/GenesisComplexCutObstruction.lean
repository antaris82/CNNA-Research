import Phase3_0172.GenesisLateralNamed
import Phase3_0163.ComplementInteraction

open CSR CRing TreeR TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => r181ResponseEval
local notation "st" => r181ResponseStar
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

def ffComplexCut (g : FFLateralSite) : OmegaHaarAnchorIndex :=
  ffBufferRead g.node g.arity g.out

private theorem ff_complex_out_fixed (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffComplexCut g) (X p g j) = X p g j :=
  ff_buffer_read_same p g.node g.arity g.out j

private theorem ff_complex_in_dark (p : N) (g : FFLateralSite) (j : TreeN) :
    P p (ffComplexCut g) (Y p g j) = Z p :=
  ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate j

private theorem ff_complex_out_cycle_pass (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (ffComplexCut g) x = Z p) :
    E p (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.out) l) x = x := by
  rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ (ff_buffer_arm_gram p g.node g.arity g.out)]
  apply ff_cycle_external
  intro j
  change B p (X p g j) x = 𝟘
  calc
    B p (X p g j) x = B p (P p (ffComplexCut g) (X p g j)) x := by rw [ff_complex_out_fixed]
    _ = B p (X p g j) (P p (ffComplexCut g) x) :=
      omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
    _ = 𝟘 := by rw [hx,omegaHaarCompletion_pair_zero_right]

private theorem ff_complex_in_cycle_pass (p : N) (g : FFLateralSite) (l : TreeN) (x : H p) :
    E p (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l)
      (P p (ffComplexCut g) x) = P p (ffComplexCut g) x := by
  rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ (ff_buffer_arm_gram p g.node g.arity g.inlet)]
  apply ff_cycle_external
  intro j
  change B p (Y p g j) (P p (ffComplexCut g) x) = 𝟘
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,ff_complex_in_dark,omegaHaarCompletion_pair_zero_left]

private theorem ff_complex_in_star_dark (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (ffComplexCut g) x = Z p) :
    P p (ffComplexCut g) (E p (st (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l)) x) =
      Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,← r181ResponseStar_pair,ff_complex_in_cycle_pass,
    omegaHaarCompletion_reminimize_selfAdjoint,hx]

private theorem ff_complex_in_cycle_top (p : N) (g : FFLateralSite) (l : TreeN) :
    E p (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l) (Y p g l) = Y p g o := by
  rw [ff_buffer_eval_cycle p g.node g.arity _ _ _ (ff_buffer_arm_gram p g.node g.arity g.inlet)]
  exact ff_cycle_top p _ (ff_buffer_arm_gram p g.node g.arity g.inlet) l

theorem ff_complex_window_dark_transfer (p : N) (g : FFLateralSite) (l : TreeN) (x : H p)
    (hx : P p (ffComplexCut g) x = Z p) :
    P p (ffComplexCut g) (E p (ffWindowDirection p g false l) x) =
      S p (B p (Y p g o) x) (X p g o) := by
  let R := ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.inlet) l
  let x' := E p (st R) x
  have hd : P p (ffComplexCut g) x' = Z p := ff_complex_in_star_dark p g l x hx
  have ho : B p (X p g o) x' = 𝟘 := by
    calc
      B p (X p g o) x' = B p (P p (ffComplexCut g) (X p g o)) x' := by rw [ff_complex_out_fixed]
      _ = B p (X p g o) (P p (ffComplexCut g) x') := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
      _ = 𝟘 := by rw [hd,omegaHaarCompletion_pair_zero_right]
  have hi : B p (Y p g l) x' = B p (Y p g o) x := by
    change B p (Y p g l) (E p (st R) x) = _
    rw [← r181ResponseStar_pair,ff_complex_in_cycle_top]
  change P p (ffComplexCut g) (E p
    (ffBufferSwap p g.node g.arity (ffBufferWord g.arity g.out o) (ffBufferWord g.arity g.inlet l))
      (E p (ffBufferCycle p g.node g.arity (ffBufferWord g.arity g.out) l) x')) = _
  rw [ff_complex_out_cycle_pass p g l x' hd,ff_buffer_eval_swap p g.node g.arity _ _ _
      ((ff_buffer_arm_gram p g.node g.arity g.out).1 o)]
  unfold ffJointSwap p3jrDyad
  change P p (ffComplexCut g)
    (D p x' (S p (B p (D p (X p g o) (Y p g l)) x') (D p (X p g o) (Y p g l)))) = _
  rw [omegaHaarCompletion_pair_difference_left,ho,hi,zero_add,
    omegaHaarCompletion_reminimize_difference,hd,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_difference,ff_complex_out_fixed,ff_complex_in_dark,p3gp_difference_zero_right]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,zero_add]

theorem ff_complex_dark_transfer (p : N) (g : FFLateralSite) (x : H p)
    (hx : P p (ffComplexCut g) x = Z p) :
    P p (ffComplexCut g) (L p g false x) = S p (B p (Y p g o) x) (X p g o) := by
  have h := r73_reminimize_strongContinuous p (ffComplexCut g) _ _ (ff_lateral_limit p g false x)
  apply omegaHaarCompletion_limit_unique p _ _ _ h
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  refine ⟨o,fun m _ => ?_⟩
  rw [ff_complex_window_dark_transfer p g m x hx]
  unfold r73HaarSqDist
  rw [(omegaHaarCompletion_difference_zero_iff p _ _).2 rfl,
    ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

theorem ff_complex_cut_rank_one (p : N) (g : FFLateralSite) (x : H p) :
    P p (ffComplexCut g) (L p g false (D p x (P p (ffComplexCut g) x))) =
      S p (B p (Y p g o) x) (X p g o) := by
  have hd : P p (ffComplexCut g) (D p x (P p (ffComplexCut g) x)) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
  rw [ff_complex_dark_transfer p g _ hd,omegaHaarCompletion_pair_difference_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint p (ffComplexCut g) (Y p g o) x,
    ff_complex_in_dark,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

private theorem ff_complex_rank_one_no_I (p : N) (g : FFLateralSite) (U J : H p → H p)
    (ht : ∀ x, P p (ffComplexCut g) x = Z p →
      P p (ffComplexCut g) (U x) = S p (B p (Y p g o) x) (X p g o))
    (hw : U (Y p g o) = X p g o)
    (hz : J (Z p) = Z p)
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : ∀ x, J (J x) = S p (-𝟙) x)
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x))
    (hU : ∀ x, U (J x) = J (U x)) : False := by
  let u := X p g o
  let v := Y p g o
  have hdu : P p (ffComplexCut g) (J v) = Z p := by
    rw [hP,show P p (ffComplexCut g) v = Z p from ff_complex_in_dark p g o,hz]
  have hwrite : U v = u := hw
  have hfix : P p (ffComplexCut g) u = u := ff_complex_out_fixed p g o
  let a := B p v (J v)
  have he : J u = S p a u := by
    have hh := ht (J v) hdu
    change P p (ffComplexCut g) (U (J v)) = S p a u at hh
    rw [hU,hwrite,hP,hfix] at hh
    exact hh
  have hj := hJ u
  rw [he,hs,he,omegaHaarCompletion_scale_mul] at hj
  have hu : B p u u = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 o
  have hscalar := congrArg (B p u) hj
  change B p u (S p (a*a) u) = B p u (S p (-𝟙) u) at hscalar
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hu,mul_one,mul_one] at hscalar
  have hnn := omegaHaarCompletion_pair_nonneg p (S p a u)
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu,mul_one,hscalar] at hnn
  have hn := TreeR.add_lt_add_right (-(𝟙 : TreeR QStar)) (TreeR.zero_lt_one (K := QStar))
  rw [zero_add,add_neg_cancel] at hn
  exact TreeR.not_lt_of_le hnn hn

theorem ff_complex_no_cut_transport (p : N) (g : FFLateralSite) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : ∀ x, J (J x) = S p (-𝟙) x)
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x))
    (hU : ∀ x, L p g false (J x) = J (L p g false x)) : False :=
  ff_complex_rank_one_no_I p g (L p g false) J (ff_complex_dark_transfer p g)
    (ff_lateral_limit_arrows p g o).1 hz hs hJ hP hU

theorem ff_complex_no_cut_finite_window (p : N) (g : FFLateralSite) (l : TreeN) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : ∀ x, J (J x) = S p (-𝟙) x)
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x))
    (hU : ∀ x, E p (ffWindowDirection p g false l) (J x) =
      J (E p (ffWindowDirection p g false l) x)) : False :=
  ff_complex_rank_one_no_I p g (E p (ffWindowDirection p g false l)) J (ff_complex_window_dark_transfer p g l)
    (ff_buffer_admit p g.node g.arity g.out g.inlet (fun h => g.separate (congrArg Child.idx h)) l)
    hz hs hJ hP hU

theorem ff_complex_cut_forces_commutator_gap (p : N) (g : FFLateralSite) (J : H p → H p)
    (hz : J (Z p) = Z p)
    (hJ : ∀ x, J (J x) = S p (-𝟙) x)
    (hi : ∀ x y, B p (J x) (J y) = B p x y)
    (hP : ∀ x, P p (ffComplexCut g) (J x) = J (P p (ffComplexCut g) x)) :
    let v := Y p g o
    𝟙 ≤ r73HaarSqDist p (J (L p g false v)) (L p g false (J v)) := by
  let v := Y p g o
  let u := X p g o
  have ha := hi v (J v)
  rw [hJ,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,
    omegaHaarCompletion_pair_comm p (J v) v] at ha
  have hzero : B p v (J v) = 𝟘 := by
    have hh : omegaRealTwo * B p v (J v) = 𝟘 := by
      rw [omegaRealTwo_mul_eq_add]
      exact (congrArg (fun x => x + B p v (J v)) ha.symm).trans (neg_add_cancel _)
    have hh' := congrArg (fun x : TreeR QStar => TreeR.ofQ omegaHalfQ * x) hh
    change TreeR.ofQ omegaHalfQ * (omegaRealTwo * B p v (J v)) = TreeR.ofQ omegaHalfQ * 𝟘 at hh'
    rw [omegaRealHalf_two_mul,mul_zero] at hh'
    exact hh'
  have hdark : P p (ffComplexCut g) (J v) = Z p := by
    rw [hP,show P p (ffComplexCut g) v = Z p from ff_complex_in_dark p g o,hz]
  have h₁ := ff_complex_dark_transfer p g (J v) hdark
  change P p (ffComplexCut g) (L p g false (J v)) = S p (B p v (J v)) u at h₁
  rw [hzero,omegaHaarCompletion_scale_zero] at h₁
  have h₂ : P p (ffComplexCut g) (J u) = J u := by
    rw [hP,show P p (ffComplexCut g) u = u from ff_complex_out_fixed p g o]
  have h := r73_sqDist_reminimize_le p (ffComplexCut g) (J u) (L p g false (J v))
  rw [h₂,h₁] at h
  have hu : B p u u = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 o
  have hwrite : L p g false v = u := (ff_lateral_limit_arrows p g o).1
  change 𝟙 ≤ r73HaarSqDist p (J (L p g false v)) (L p g false (J v))
  rw [hwrite]
  unfold r73HaarSqDist at h
  rw [p3gp_difference_zero_right,← omegaHaarCompletion_pair_self,hi,hu] at h
  exact h

theorem ff_complex_no_edge_complements (p : N) (g : FFLateralSite) (J : H p → H p)
    (ha : ∀ x y, J (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (J x) (J y))
    (hs : ∀ a x, J (S p a x) = S p a (J x))
    (hJ : ∀ x, J (J x) = S p (-𝟙) x)
    (hE : ∀ (u : N) (b c : TreeN), TreeN.PathLT c (r248Arity b) →
      ∀ x, J (p3gpEdge p u b c x) = p3gpEdge p u b c (J x)) : False := by
  obtain ⟨a,hscl⟩ := p3og_edge_commutant_scalar p J ha hs hE
  let u := X p g o
  have he := hJ u
  rw [hscl u,hs,hscl u,omegaHaarCompletion_scale_mul] at he
  have hu : B p u u = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 o
  have he' := congrArg (B p u) he
  change B p u (S p (a*a) u) = B p u (S p (-𝟙) u) at he'
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hu,mul_one,mul_one] at he'
  have hnn := omegaHaarCompletion_pair_nonneg p (S p a u)
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hu,mul_one,he'] at hnn
  have hn := TreeR.add_lt_add_right (-(𝟙 : TreeR QStar)) (TreeR.zero_lt_one (K := QStar))
  rw [zero_add,add_neg_cancel] at hn
  exact TreeR.not_lt_of_le hnn hn

#print axioms LocalStar.Rootless.ff_complex_window_dark_transfer
#print axioms LocalStar.Rootless.ff_complex_dark_transfer
#print axioms LocalStar.Rootless.ff_complex_cut_rank_one
#print axioms LocalStar.Rootless.ff_complex_no_cut_transport
#print axioms LocalStar.Rootless.ff_complex_no_cut_finite_window
#print axioms LocalStar.Rootless.ff_complex_cut_forces_commutator_gap
#print axioms LocalStar.Rootless.ff_complex_no_edge_complements

end LocalStar.Rootless
