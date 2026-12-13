import Phase3_0149.ComplementForkDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "sc" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "ng" => omegaHaarCompletion_neg
local notation "S" => omegaStep TreeN.zero
local notation "two" => omegaRealTwo

def p3meInput (u : N) (b : TreeN) (c : Child (r248Arity b)) : H u := r249Eval u b [] c

def p3meWord (u : N) (b f c : TreeN) : List OmegaHaarAnchorIndex :=
  [A (S u c) f,A (S u c) b,A u b]

theorem p3me_root_edge_fixed (u : N) (b : TreeN) (c : Child (r248Arity b)) :
    p3gpEdge u u b c.idx (p3meInput u b c) = p3meInput u b c :=
  (p3gp_fixed_iff u u b c.idx c.lt _).mpr
    ⟨r249_eval_fixed u b [] c,
      p3net_root_detail_child_zero u b c _ (r249_amp_balanced b c)⟩

theorem p3me_child_projection (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    P u (A (S u c.idx) f) (p3meInput u b c) = r249Profile u b f h [c] := by
  have he := r249_Q_ancestor u b f h [] c [] (r249Amplitude b c) (r249_amp_balanced b c)
  change _ = sc u (TreeR.ofQ (r249Coeff b (r249Amplitude b c) c [])) (r249Profile u b f h [c]) at he
  rw [r249_coeff_nil,r249_amp_selected,TreeR.ofQ_one,omegaHaarCompletion_scale_one] at he
  exact he

theorem p3me_profile_shadow (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    p3gpEdge u u b c.idx (r249Profile u b f h [c]) =
      sc u (TreeR.ofQ (r248CEnergy b f)) (p3meInput u b c) := by
  let y := r249Profile u b f h [c]
  have hp := p3ncr_mixed_profile_root_projection u b f h c
  have hz : P u (A (S u c.idx) b) y = Z u := by
    calc
      _ = P u (A (S u c.idx) b) (P u (A u b) y) :=
        (omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b c.idx c.lt) y).symm
      _ = _ := by
        change P u (A (S u c.idx) b) (P u (A u b) (r249Profile u b f h [c])) = _
        have hzero : P u (A (S u c.idx) b) (r249Eval u b [] c) = Z u :=
          p3net_root_detail_child_zero u b c _ (r249_amp_balanced b c)
        rw [hp,omegaHaarCompletion_reminimize_scale,hzero]
        apply omegaHaarCompletion_pair_ext u
        intro w
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  unfold p3gpEdge
  rw [hp,hz,p3gp_difference_zero_right]
  rfl

theorem p3me_profile_cross (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    ip u (p3meInput u b c) (r249Profile u b f h [c]) = TreeR.ofQ (r248CEnergy b f) := by
  have he := omegaHaarCompletion_reminimize_selfAdjoint u (A u b)
    (p3meInput u b c) (r249Profile u b f h [c])
  have hx : P u (A u b) (p3meInput u b c) = p3meInput u b c := r249_eval_fixed u b [] c
  rw [hx,p3ncr_mixed_profile_root_projection,omegaHaarCompletion_pair_scale_right] at he
  have hu : ip u (p3meInput u b c) (r249Eval u b [] c) = 𝟙 := r249_eval_unit u b [] c
  rw [hu,mul_one] at he
  exact he

theorem p3me_reflection_neg (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    R p a (ng p x) = ng p (R p a x) := by
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [← omegaHaarCompletion_reflection_selfAdjoint,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_reflection_selfAdjoint]

theorem p3me_edge_flip (u : N) (b : TreeN) (c : Child (r248Arity b)) :
    R u (A (S u c.idx) b) (R u (A u b) (p3meInput u b c)) = ng u (p3meInput u b c) := by
  let x := p3meInput u b c
  rw [p3wl_endpoint_reflects_complement _ _ _ (p3gp_anchor_le u b c.idx c.lt)]
  change D u x (sc u two (p3gpEdge u u b c.idx x)) = _
  rw [p3me_root_edge_fixed]
  apply omegaHaarCompletion_pair_ext u
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,omegaRealTwo_mul_eq_add,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem p3me_word_exact (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    p3wlEvalLetters u (p3meWord u b f c.idx) (p3meInput u b c) =
      D u (p3meInput u b c) (sc u two (r249Profile u b f h [c])) := by
  let x := p3meInput u b c
  change R u (A (S u c.idx) f) (R u (A (S u c.idx) b) (R u (A u b) x)) = _
  rw [p3me_edge_flip,p3me_reflection_neg]
  unfold omegaHaarCompletion_reflection
  rw [p3me_child_projection u b f h c]
  apply omegaHaarCompletion_pair_ext u
  intro w
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,neg_add,neg_neg,add_comm]

private theorem p3me_edge_difference (p u : N) (b c : TreeN) (x y : H p) :
    p3gpEdge p u b c (D p x y) = D p (p3gpEdge p u b c x) (p3gpEdge p u b c y) := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [add_add_add_comm]

private theorem p3me_edge_scale (p u : N) (b c : TreeN) (a : TreeR QStar) (x : H p) :
    p3gpEdge p u b c (sc p a x) = sc p a (p3gpEdge p u b c x) := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

def p3meEscaped (u : N) (b f : TreeN) (c : Child (r248Arity b)) : H u :=
  let y := p3wlEvalLetters u (p3meWord u b f c.idx) (p3meInput u b c)
  D u y (p3gpEdge u u b c.idx y)

theorem p3me_escaped_exact (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    p3meEscaped u b f c =
      sc u (-two) (D u (r249Profile u b f h [c])
        (sc u (TreeR.ofQ (r248CEnergy b f)) (p3meInput u b c))) := by
  unfold p3meEscaped
  dsimp only
  rw [p3me_word_exact u b f h c,p3me_edge_difference,p3me_edge_scale,p3me_root_edge_fixed,
    p3me_profile_shadow]
  apply omegaHaarCompletion_pair_ext u
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    neg_add,neg_neg,left_distrib,mul_neg,neg_mul]
  let a := ip u w (p3meInput u b c)
  let d := two * ip u w (r249Profile u b f h [c])
  let e := two * (TreeR.ofQ (r248CEnergy b f)*a)
  change (a+-d)+(-a+e) = -d+e
  rw [add_add_add_comm,add_neg_cancel,zero_add]

theorem p3me_residual_energy (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    let e := TreeR.ofQ (r248CEnergy b f)
    let z := D u (r249Profile u b f h [c]) (sc u e (p3meInput u b c))
    ip u z z = e + -(e*e) := by
  dsimp only
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,p3me_profile_cross,
    r249_profile_self]
  rw [omegaHaarCompletion_pair_comm _ (r249Profile u b f h [c]) (p3meInput u b c),
    p3me_profile_cross]
  have hu : ip u (p3meInput u b c) (p3meInput u b c) = 𝟙 := r249_eval_unit u b [] c
  rw [hu,mul_one,add_neg_cancel,mul_zero,neg_zero,add_zero]

theorem p3me_word_escape_energy (u : N) (b f : TreeN) (h : TreeN.PathLE b f)
    (c : Child (r248Arity b)) :
    let e := TreeR.ofQ (r248CEnergy b f)
    ip u (p3meEscaped u b f c) (p3meEscaped u b f c) = (two*two) * (e+ -(e*e)) := by
  dsimp only
  rw [p3me_escaped_exact u b f h c,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,← mul_assoc,neg_mul_neg,p3me_residual_energy]

theorem p3me_equal_stage_no_escape (u : N) (b : TreeN) (c : Child (r248Arity b)) :
    ip u (p3meEscaped u b b c) (p3meEscaped u b b c) = 𝟘 := by
  rw [p3me_word_escape_energy u b b (TreeN.le_refl b) c]
  have h : TreeR.ofQ (r248CEnergy b b) = 𝟘 := by
    rw [r249C_energy_regroup,add_neg_cancel,zero_mul,mul_zero,mul_zero,TreeR.ofQ_zero]
  rw [h,mul_zero,neg_zero,add_zero,mul_zero]

def p3meOtherOrder (u : N) (b f c : TreeN) : List OmegaHaarAnchorIndex :=
  [A (S u c) b,A u b,A (S u c) f]

def p3meOrderDifference (u : N) (b f : TreeN) (c : Child (r248Arity b)) : H u :=
  let x := p3meInput u b c
  D u (p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x)
    (p3wlEvalLetters u (p3meWord u b f c.idx) x)

private theorem p3me_edge_neg (p u : N) (b c : TreeN) (x : H p) :
    p3gpEdge p u b c (ng p x) = ng p (p3gpEdge p u b c x) := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_reminimize_neg]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,neg_add,neg_neg]

theorem p3me_order_difference (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    p3meOrderDifference u b f c = sc u (-two) (p3meEscaped u b f c) := by
  let x := p3meInput u b c
  let y := R u (A (S u c.idx) f) x
  have he : p3wlEvalLetters u (p3meWord u b f c.idx) x = ng u y := by
    change R u (A (S u c.idx) f) (R u (A (S u c.idx) b) (R u (A u b) x)) = _
    rw [p3me_edge_flip,p3me_reflection_neg]
  have ho : p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x =
      D u y (sc u two (p3gpEdge u u b c.idx y)) := by
    change R u (A (S u c.idx) b) (R u (A u b) y) = _
    exact p3wl_endpoint_reflects_complement _ _ _ (p3gp_anchor_le u b c.idx c.lt) _
  unfold p3meOrderDifference p3meEscaped
  dsimp only
  rw [ho,he,p3me_edge_neg]
  apply omegaHaarCompletion_pair_ext u
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_neg_right,neg_neg]
  let a := ip u w y
  let d := ip u w (p3gpEdge u u b c.idx y)
  change (a+ -(two*d))+a = (-two)*(-a+d)
  rw [left_distrib,neg_mul_neg,neg_mul,omegaRealTwo_mul_eq_add a,add_right_comm a (-(two*d)) a]

theorem p3me_order_difference_energy (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    ip u (p3meOrderDifference u b f c) (p3meOrderDifference u b f c) =
      (two * two) * ip u (p3meEscaped u b f c) (p3meEscaped u b f c) := by
  rw [p3me_order_difference,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,← mul_assoc,neg_mul_neg]

theorem p3me_escaped_in_complement_kernel (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    p3gpEdge u u b c.idx (p3meEscaped u b f c) = Z u := by
  unfold p3meEscaped
  dsimp only
  rw [p3me_edge_difference,p3gp_idem u u b c.idx c.lt]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem p3me_same_inside_read (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    let x := p3meInput u b c
    let y := p3wlEvalLetters u (p3meWord u b f c.idx) x
    let z := p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x
    p3gpEdge u u b c.idx z = p3gpEdge u u b c.idx y := by
  dsimp only
  apply (omegaHaarCompletion_difference_zero_iff _ _ _).mp
  rw [← p3me_edge_difference]
  change p3gpEdge u u b c.idx (p3meOrderDifference u b f c) = _
  rw [p3me_order_difference,p3me_edge_scale,p3me_escaped_in_complement_kernel]
  apply omegaHaarCompletion_pair_ext u
  intro w
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem p3me_opposite_outside_phase (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    let z := p3wlEvalLetters u (p3meOtherOrder u b f c.idx) (p3meInput u b c)
    D u z (p3gpEdge u u b c.idx z) = ng u (p3meEscaped u b f c) := by
  let x := p3meInput u b c
  let y := p3wlEvalLetters u (p3meWord u b f c.idx) x
  let z := p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x
  have he : p3gpEdge u u b c.idx z = p3gpEdge u u b c.idx y := p3me_same_inside_read u b f c
  change D u z (p3gpEdge u u b c.idx z) = ng u (D u y (p3gpEdge u u b c.idx y))
  rw [he]
  apply omegaHaarCompletion_pair_ext u
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_difference_right]
  let a := ip u w y
  let k := ip u w (p3gpEdge u u b c.idx y)
  let d := ip u w z
  have hs := congrArg (ip u w) (p3me_order_difference u b f c)
  change ip u w (D u z y) = ip u w (sc u (-two) (D u y (p3gpEdge u u b c.idx y))) at hs
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right] at hs
  change d+-a = (-two)*(a+-k) at hs
  change d+-k = -(a+-k)
  rw [← CRing.sub_add_sub d a k,hs,neg_mul,omegaRealTwo_mul_eq_add,neg_add,
    add_assoc,neg_add_cancel,add_zero]

theorem p3me_word_count (u : N) (b f c : TreeN) :
    Word.depth (p3meWord u b f c) = TreeN.succ (TreeN.succ TreeN.one) ∧
    Word.depth (p3meOtherOrder u b f c) = TreeN.succ (TreeN.succ TreeN.one) :=
  ⟨rfl,rfl⟩

theorem p3me_mixed_anchors_distinct (u : N) (b f c : TreeN) (h : b ≠ f) :
    A (S u c) f ≠ A (S u c) b ∧ A (S u c) f ≠ A u b ∧ A (S u c) b ≠ A u b := by
  refine ⟨fun he => h (congrArg OmegaHaarAnchorIndex.b he).symm,
    fun he => h (congrArg OmegaHaarAnchorIndex.b he).symm,?_⟩
  intro he
  have hb : omegaDescend TreeN.zero u [c] = u := congrArg OmegaHaarAnchorIndex.root he
  have hf := omega_no_forward_cycle TreeN.zero u [c] hb
  cases hf

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3me_root_edge_fixed
#print axioms LocalStar.Rootless.p3me_child_projection
#print axioms LocalStar.Rootless.p3me_profile_shadow
#print axioms LocalStar.Rootless.p3me_profile_cross
#print axioms LocalStar.Rootless.p3me_reflection_neg
#print axioms LocalStar.Rootless.p3me_edge_flip
#print axioms LocalStar.Rootless.p3me_word_exact
#print axioms LocalStar.Rootless.p3me_escaped_exact
#print axioms LocalStar.Rootless.p3me_residual_energy
#print axioms LocalStar.Rootless.p3me_word_escape_energy
#print axioms LocalStar.Rootless.p3me_equal_stage_no_escape
#print axioms LocalStar.Rootless.p3me_order_difference
#print axioms LocalStar.Rootless.p3me_order_difference_energy
#print axioms LocalStar.Rootless.p3me_escaped_in_complement_kernel
#print axioms LocalStar.Rootless.p3me_same_inside_read
#print axioms LocalStar.Rootless.p3me_opposite_outside_phase
#print axioms LocalStar.Rootless.p3me_word_count
#print axioms LocalStar.Rootless.p3me_mixed_anchors_distinct
