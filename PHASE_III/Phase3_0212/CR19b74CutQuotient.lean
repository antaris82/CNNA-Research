import Phase3_0212.CR19b74FiniteRankRoute
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74/CutQuotient.lean, body verbatim, candidate-module imports renamed; integrated as native module Phase3_0212.CR19b74CutQuotient.

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => r181ResponseEval
local notation "J" => r181ResponseStar
local notation "C" => omegaHaarCompletion_commutator
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair

inductive Cl104Small (p : N) : (H p → H p) → Prop
  | zero : Cl104Small p (fun _ => Z p)
  | line (u v : H p) : Cl104Small p (fun x => S p (B p x u) v)
  | sum {f g : H p → H p} : Cl104Small p f → Cl104Small p g →
      Cl104Small p (fun x => A p (f x) (g x))

private theorem cl104_small_right (p : N) {f : H p → H p} (h : Cl104Small p f) (T : R181ResponseExpr) :
    Cl104Small p (fun x => f (E p T x)) := by
  induction h with
  | zero => exact .zero
  | line u v =>
    simpa only [r181ResponseStar_pair] using (Cl104Small.line (p := p) (E p (J T) u) v)
  | sum _ _ ihf ihg => exact .sum ihf ihg

private theorem cl104_small_left (p : N) {f : H p → H p} (h : Cl104Small p f) (T : R181ResponseExpr) :
    Cl104Small p (fun x => E p T (f x)) := by
  induction h with
  | zero =>
    have hz : E p T (Z p) = Z p := by
      calc
        _ = E p T (S p 𝟘 (Z p)) := congrArg (E p T) (omegaHaarCompletion_scale_zero p _).symm
        _ = _ := by rw [r181ResponseEval_scale,omegaHaarCompletion_scale_zero]
    simpa only [hz] using (Cl104Small.zero (p := p))
  | line u v =>
    simpa only [r181ResponseEval_scale] using (Cl104Small.line (p := p) u (E p T v))
  | sum _ _ ihf ihg =>
    simpa only [r181ResponseEval_add] using (Cl104Small.sum ihf ihg)

private theorem cl104_small_scale (p : N) (r : TreeR QStar) {f : H p → H p} (h : Cl104Small p f) :
    Cl104Small p (fun x => S p r (f x)) :=
  cl104_small_left p h (.scale r .unit)

def Cl104Equivalent (p : N) (T V : R181ResponseExpr) : Prop :=
  Cl104Small p (fun x => D p (E p T x) (E p V x))

private theorem cl104_equiv_refl (p : N) (T : R181ResponseExpr) : Cl104Equivalent p T T := by
  unfold Cl104Equivalent
  have hz (x : H p) : D p (E p T x) (E p T x) = Z p :=
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  simpa only [hz] using (Cl104Small.zero (p := p))

private theorem cl104_equiv_trans (p : N) {T V W : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) (hv : Cl104Equivalent p V W) : Cl104Equivalent p T W := by
  have he (x : H p) : A p (D p (E p T x) (E p V x)) (D p (E p V x) (E p W x)) =
      D p (E p T x) (E p W x) := by
    apply omegaHaarCompletion_pair_ext p
    intro q
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
    rw [add_assoc, ← add_assoc (-omegaHaarCompletion_pair p q (E p V x)),
      neg_add_cancel,zero_add]
  simpa only [Cl104Equivalent,he] using (Cl104Small.sum ht hv)

private theorem cl104_equiv_symm (p : N) {T V : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) : Cl104Equivalent p V T := by
  have he (x : H p) : S p (-𝟙) (D p (E p T x) (E p V x)) = D p (E p V x) (E p T x) := by
    apply omegaHaarCompletion_pair_ext p
    intro q
    simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
      neg_mul,one_mul,neg_add,neg_neg]
    exact add_comm _ _
  simpa only [Cl104Equivalent,he] using (cl104_small_scale p (-𝟙) ht)

private theorem cl104_equiv_add (p : N) {T V R U : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) (hr : Cl104Equivalent p R U) :
    Cl104Equivalent p (.sum T R) (.sum V U) := by
  have he (x : H p) : A p (D p (E p T x) (E p V x)) (D p (E p R x) (E p U x)) =
      D p (A p (E p T x) (E p R x)) (A p (E p V x) (E p U x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro q
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,neg_add]
    exact add_add_add_comm _ _ _ _
  simpa only [Cl104Equivalent,r181ResponseEval,he] using (Cl104Small.sum ht hr)

private theorem cl104_equiv_scale (p : N) (r : TreeR QStar) {T V : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) : Cl104Equivalent p (.scale r T) (.scale r V) := by
  have he (x : H p) : S p r (D p (E p T x) (E p V x)) =
      D p (S p r (E p T x)) (S p r (E p V x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro q
    simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
      left_distrib,mul_neg]
  simpa only [Cl104Equivalent,r181ResponseEval,he] using (cl104_small_scale p r ht)

private theorem cl104_equiv_mul_left (p : N) (R : R181ResponseExpr) {T V : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) : Cl104Equivalent p (.product R T) (.product R V) := by
  have he (x : H p) : E p R (D p (E p T x) (E p V x)) =
      D p (E p R (E p T x)) (E p R (E p V x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro q
    have hh := r181ResponseStar_pair p (J R)
    rw [r181ResponseStar_involutive] at hh
    rw [← hh q _,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      hh,hh]
  simpa only [Cl104Equivalent,r181ResponseEval,he] using (cl104_small_left p ht R)

private theorem cl104_equiv_mul_right (p : N) (R : R181ResponseExpr) {T V : R181ResponseExpr}
    (ht : Cl104Equivalent p T V) : Cl104Equivalent p (.product T R) (.product V R) :=
  cl104_small_right p ht R


private theorem cl104_cut_commutator_dyad_cross (p : N) (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    Cl104Equivalent p (.product (.sector a) (.sector d)) (.product (.sector d) (.sector a)) := by
  obtain ⟨F⟩ := r252_cross_rank_at p a d h
  let k := F.r*((𝟙 + -F.l)*F.l)
  have he (x : H p) : C p a d x =
      A p (S p (B p x (r252V F)) (S p (-(k*F.kappa)) F.U))
        (S p (B p x F.U) (S p (k*F.kappa) (r252V F))) := by
    rw [r252_C_from_J F x,r252_J_formula]
    change S p k (A p (S p (-(F.kappa*B p x (r252V F))) F.U)
      (S p (F.kappa*B p x F.U) (r252V F))) = _
    rw [omegaHaarCompletion_scale_add]
    simp only [omegaHaarCompletion_scale_mul, mul_neg,← mul_assoc]
    rw [mul_comm (k*F.kappa) (B p x (r252V F)),mul_comm (k*F.kappa) (B p x F.U)]
    simp only [mul_assoc]
  change Cl104Small p (C p a d)
  rw [funext he]
  exact .sum (.line (r252V F) (S p (-(k*F.kappa)) F.U))
    (.line F.U (S p (k*F.kappa) (r252V F)))

private theorem cl104_cut_commutator_dyad_zero (p : N) (a d : OmegaHaarAnchorIndex)
    (h : ∀ x : H p, P p a (P p d x) = P p d (P p a x)) :
    Cl104Equivalent p (.product (.sector a) (.sector d)) (.product (.sector d) (.sector a)) := by
  have he (x : H p) : C p a d x = Z p :=
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr (h x)
  change Cl104Small p (C p a d)
  rw [funext he]
  exact .zero

private theorem cl104_cut_commutator_dyad (p : N) (a d : OmegaHaarAnchorIndex) :
    Cl104Equivalent p (.product (.sector a) (.sector d)) (.product (.sector d) (.sector a)) := by
  rcases r251_sector_cases a d with h | h | h | h | h
  · apply cl104_cut_commutator_dyad_zero
    intro x
    rw [omegaHaarCompletion_reminimize_nested_up p a d h,
      omegaHaarCompletion_reminimize_nested_down p a d h]
  · apply cl104_cut_commutator_dyad_zero
    intro x
    rw [omegaHaarCompletion_reminimize_nested_up p d a h,
      omegaHaarCompletion_reminimize_nested_down p d a h]
  · apply cl104_cut_commutator_dyad_zero
    intro x
    rw [omegaHaarCompletion_reminimize_disjoint_zero p a d x h,
      omegaHaarCompletion_reminimize_disjoint_zero p d a x (fun e => (h e).symm)]
  · exact cl104_cut_commutator_dyad_cross p a d h
  · exact cl104_equiv_symm p (cl104_cut_commutator_dyad_cross p d a h)

private def Cl104Comm (p : N) (T V : R181ResponseExpr) : Prop :=
  Cl104Equivalent p (.product T V) (.product V T)

private theorem cl104_comm_symm (p : N) {T V : R181ResponseExpr} (h : Cl104Comm p T V) :
    Cl104Comm p V T := cl104_equiv_symm p h

private theorem cl104_comm_sum (p : N) (T V W : R181ResponseExpr)
    (hV : Cl104Comm p T V) (hW : Cl104Comm p T W) : Cl104Comm p T (.sum V W) := by
  have he := cl104_equiv_add p hV hW
  simpa only [Cl104Comm,Cl104Equivalent,r181ResponseEval,r181ResponseEval_add] using he

private theorem cl104_comm_scale (p : N) (T V : R181ResponseExpr) (r : TreeR QStar)
    (hV : Cl104Comm p T V) : Cl104Comm p T (.scale r V) := by
  have he := cl104_equiv_scale p r hV
  simpa only [Cl104Comm,Cl104Equivalent,r181ResponseEval,r181ResponseEval_scale] using he

private theorem cl104_equiv_eval (p : N) {T V R U : R181ResponseExpr}
    (h : Cl104Equivalent p T V) (hT : E p T = E p R) (hV : E p V = E p U) :
    Cl104Equivalent p R U := by
  unfold Cl104Equivalent at h ⊢
  rw [hT,hV] at h
  exact h

private theorem cl104_comm_product (p : N) (T V W : R181ResponseExpr)
    (hV : Cl104Comm p T V) (hW : Cl104Comm p T W) : Cl104Comm p T (.product V W) := by
  have h₁ := cl104_equiv_mul_right p W hV
  have h₂ := cl104_equiv_mul_left p V hW
  have h₃ : Cl104Equivalent p (.product (.product V T) W) (.product V (.product W T)) :=
    cl104_equiv_eval p h₂ rfl rfl
  exact cl104_equiv_eval p (cl104_equiv_trans p h₁ h₃) rfl rfl

private theorem cl104_comm_sector (p : N) (a : OmegaHaarAnchorIndex) (T : R181ResponseExpr) :
    Cl104Comm p (.sector a) T := by
  induction T with
  | unit => exact cl104_equiv_eval p (cl104_equiv_refl p (.sector a)) rfl rfl
  | sector d => exact cl104_cut_commutator_dyad p a d
  | sum T V ihT ihV => exact cl104_comm_sum p _ T V ihT ihV
  | scale r T ih => exact cl104_comm_scale p _ T r ih
  | product T V ihT ihV => exact cl104_comm_product p _ T V ihT ihV

private theorem cl104_comm_all (p : N) (T V : R181ResponseExpr) : Cl104Comm p T V := by
  induction T with
  | unit => exact cl104_equiv_eval p (cl104_equiv_refl p V) rfl rfl
  | sector a => exact cl104_comm_sector p a V
  | sum T W ihT ihW => exact cl104_comm_symm p (cl104_comm_sum p V T W
      (cl104_comm_symm p ihT) (cl104_comm_symm p ihW))
  | scale r T ih => exact cl104_comm_symm p (cl104_comm_scale p V T r (cl104_comm_symm p ih))
  | product T W ihT ihW => exact cl104_comm_symm p (cl104_comm_product p V T W
      (cl104_comm_symm p ihT) (cl104_comm_symm p ihW))

theorem cl104_cut_skew_small (p : N) (T : R181ResponseExpr) : Cl104Equivalent p T (J T) := by
  induction T with
  | unit => exact cl104_equiv_refl p .unit
  | sector a => exact cl104_equiv_refl p (.sector a)
  | sum T V ihT ihV => exact cl104_equiv_add p ihT ihV
  | scale r T ih => exact cl104_equiv_scale p r ih
  | product T V ihT ihV =>
    exact cl104_equiv_trans p (cl104_equiv_mul_right p V ihT)
      (cl104_equiv_trans p (cl104_equiv_mul_left p (J T) ihV) (cl104_comm_all p (J T) (J V)))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_cut_skew_small
