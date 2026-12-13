import Phase3_0149.BinaryTernaryMixedReadout
import Phase3_0104.BinaryAtoms

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "sc" => omegaHaarCompletion_scale
local notation "two" => omegaRealTwo

theorem p3pr_reverse_inverse (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) :
    p3wlEvalLetters p w (p3wlEvalLetters p w.reverse x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,p3fd_eval_append]
    change R p a (p3wlEvalLetters p w (p3wlEvalLetters p w.reverse (R p a x))) = x
    rw [ih,omegaHaarCompletion_reflection_involution]

theorem p3pr_inverse_read (p : N) (w : List OmegaHaarAnchorIndex) (x y : H p) :
    ip p x (p3wlEvalLetters p w.reverse y) = ip p (p3wlEvalLetters p w x) y := by
  have he := p3fd_word_isometry p w x (p3wlEvalLetters p w.reverse y)
  rw [p3pr_reverse_inverse] at he
  exact he.symm

theorem p3pr_overlap_from_escape (u : N) (b f : TreeN) (c : Child (r248Arity b)) :
    let x := p3meInput u b c
    let y := p3wlEvalLetters u (p3meWord u b f c.idx) x
    let z := p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x
    let e := p3meEscaped u b f c
    ip u y z = 𝟙 + -(two * ip u e e) := by
  let x := p3meInput u b c
  let y := p3wlEvalLetters u (p3meWord u b f c.idx) x
  let z := p3wlEvalLetters u (p3meOtherOrder u b f c.idx) x
  let e := p3meEscaped u b f c
  have hu : ip u y y = 𝟙 :=
    (p3fd_word_isometry u (p3meWord u b f c.idx) x x).trans (r249_eval_unit u b [] c)
  have hc : ip u (p3gpEdge u u b c.idx y) e = 𝟘 := by
    change ip u (p3netDelta u _ _ y) e = _
    rw [p3net_delta_symm]
    change ip u y (p3gpEdge u u b c.idx e) = _
    rw [p3me_escaped_in_complement_kernel,omegaHaarCompletion_pair_zero_right]
  have hp : ip u e e = ip u y e := by
    change ip u (D u y (p3gpEdge u u b c.idx y)) e = _
    rw [omegaHaarCompletion_pair_difference_left,hc,neg_zero,add_zero]
  have hd := congrArg (ip u y) (p3me_order_difference u b f c)
  change ip u y (D u z y) = ip u y (sc u (-two) e) at hd
  rw [omegaHaarCompletion_pair_difference_right,hu,omegaHaarCompletion_pair_scale_right,← hp] at hd
  change ip u y z = _
  calc
    _ = (ip u y z + -𝟙) + 𝟙 := by rw [add_assoc,neg_add_cancel,add_zero]
    _ = (-two)*ip u e e + 𝟙 := congrArg (fun t => t+𝟙) hd
    _ = _ := by rw [neg_mul,add_comm]

def p3prEighth : QStar := inv ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))

theorem p3pr_binary_ternary_pair (u : N) (c : Child (r248Arity TreeN.zero)) :
    let x := p3meInput u TreeN.zero c
    let y := p3wlEvalLetters u (p3meWord u TreeN.zero TreeN.one c.idx) x
    let z := p3wlEvalLetters u (p3meOtherOrder u TreeN.zero TreeN.one c.idx) x
    ip u y z = TreeR.ofQ p3prEighth := by
  dsimp only
  rw [p3pr_overlap_from_escape,p3me_word_escape_energy u TreeN.zero TreeN.one (TreeN.zero_le _) c]
  have ht : two = TreeR.ofQ (𝟙+𝟙 : QStar) := by
    unfold omegaRealTwo
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
  rw [ht,p3df_ternCEnergy,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,
    ← TreeR.ofQ_add,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_one,← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  let a : QStar := 𝟙+𝟙
  let t := a*(a*a)
  have ha : (𝟘 : QStar) < a := by
    have hh := TOField.add_lt_add_left (𝟙 : QStar) (TOField.zero_lt_one (K := QStar))
    rw [add_zero] at hh
    exact TOField.lt_trans TOField.zero_lt_one hh
  have hn : t ≠ 𝟘 := (TOField.ne_of_lt (TOField.mul_pos ha (TOField.mul_pos ha ha))).symm
  change 𝟙 + -(a*((a*a)*(inv t + -(inv t*inv t)))) = inv t
  rw [← mul_assoc a (a*a),left_distrib,mul_neg,mul_inv_cancel' hn,
    ← mul_assoc t (inv t) (inv t),mul_inv_cancel' hn,one_mul,neg_add,neg_neg,
    ← add_assoc,add_neg_cancel,zero_add]

theorem p3pr_sharp_shell_weight (u : N) (w : H u) :
    ip u w (cnnaBinaryShell u [] w) =
      ip u (p3meInput u TreeN.zero p3daBinaryChild) w * ip u (p3meInput u TreeN.zero p3daBinaryChild) w := by
  rw [cnna_binary_shell_rank_one,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm _ w]
  rfl

theorem p3pr_binary_ternary_recovery (u : N) :
    let c := p3daBinaryChild
    let x := p3meInput u TreeN.zero c
    let w := p3meWord u TreeN.zero TreeN.one c.idx
    let v := p3meOtherOrder u TreeN.zero TreeN.one c.idx
    let control := p3wlEvalLetters u w.reverse (p3wlEvalLetters u w x)
    let test := p3wlEvalLetters u w.reverse (p3wlEvalLetters u v x)
    ip u control (cnnaBinaryShell u [] control) = 𝟙 ∧
      ip u test (cnnaBinaryShell u [] test) = TreeR.ofQ (p3prEighth*p3prEighth) := by
  dsimp only
  rw [p3pr_sharp_shell_weight,p3pr_sharp_shell_weight,p3pr_inverse_read,p3pr_inverse_read,
    p3pr_binary_ternary_pair]
  have he := p3fd_word_isometry u (p3meWord u TreeN.zero TreeN.one p3daBinaryChild.idx)
    (p3meInput u TreeN.zero p3daBinaryChild) (p3meInput u TreeN.zero p3daBinaryChild)
  have hu : ip u (p3meInput u TreeN.zero p3daBinaryChild) (p3meInput u TreeN.zero p3daBinaryChild) = 𝟙 :=
    r249_eval_unit u TreeN.zero [] p3daBinaryChild
  rw [he,hu,one_mul,TreeR.ofQ_mul]
  exact ⟨rfl,rfl⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3pr_reverse_inverse
#print axioms LocalStar.Rootless.p3pr_inverse_read
#print axioms LocalStar.Rootless.p3pr_overlap_from_escape
#print axioms LocalStar.Rootless.p3pr_binary_ternary_pair
#print axioms LocalStar.Rootless.p3pr_sharp_shell_weight
#print axioms LocalStar.Rootless.p3pr_binary_ternary_recovery
