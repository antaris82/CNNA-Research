import Phase3_0147.ActualWander

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "L" => p3csStep
local notation "B" => p3caBack
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "i0" => (fun z => p3daBinaryMode (oZ z) [])
local notation "u" => p3awPast
local notation "s" => p3awAux
local notation "v" => p3slSeed

def p3rqDark (z : TreeZ) (x : H (oZ z)) : Prop :=
  ∀ y : H (oZ z), p3slSector z y → ip (oZ z) y x = 𝟘

def p3rqBackIter (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
  | [], x => x
  | _::k, x => B z (p3rqBackIter z k x)

theorem p3rq_dark_back (z : TreeZ) (x : H (oZ z)) (hx : p3rqDark z x) :
    p3rqDark z (B z x) := by
  intro y hy
  rw [omegaHaarCompletion_pair_comm _ y,← p3ca_step_adj,omegaHaarCompletion_pair_comm]
  exact hx _ (p3sl_step_sector z _ hy)

theorem p3rq_dark_all_past (z : TreeZ) (x : H (oZ z)) (hx : p3rqDark z x) (m : TreeN) :
    p3rqDark z (p3rqBackIter z m x) := by
  induction m with
  | nil => exact hx
  | cons _ m ih => exact p3rq_dark_back z _ ih

theorem p3rq_past_dark (z : TreeZ) (k : TreeN) : p3rqDark z (u z (TreeN.succ k)) := by
  intro y hy
  rw [omegaHaarCompletion_pair_comm]
  exact p3aw_past_dark z k y hy

theorem p3rq_cancel (z : TreeZ) (n k : TreeN) :
    p3pmIter z n (u z (n+k)) = u z k := by
  induction n generalizing k with
  | nil => rfl
  | cons uhead n ih =>
    cases uhead
    change L z (p3pmIter z n (u z (TreeN.succ (n+k)))) = _
    rw [← p3pm_iter_commute]
    change p3pmIter z n (L z (B z (u z (n+k)))) = _
    rw [p3ca_step_back,ih]

theorem p3rq_exact_delayed_arrival (z : TreeZ) (N : TreeN) :
    ∃ x : H (oZ z), ip (oZ z) x x = 𝟙 ∧
      (∀ k : TreeN, p3rqDark z (p3rqBackIter z k x)) ∧
      (∀ m : TreeN, TreeN.PathLE m N → p3rqDark z (p3pmIter z m x)) ∧
      p3pmIter z (TreeN.succ N) x = v z := by
  refine ⟨u z (TreeN.succ N),p3aw_past_unit z _,fun k => p3rq_dark_all_past z _ (p3rq_past_dark z N) k,?_,?_⟩
  · intro m hm
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hm
    have hc : TreeN.succ N = m + TreeN.succ k := by rw [hk,TreeN.add_succ]
    rw [hc,p3rq_cancel]
    exact p3rq_past_dark z k
  · have hh := p3rq_cancel z (TreeN.succ N) TreeN.zero
    rw [TreeN.add_zero] at hh
    exact hh

def p3rqQuiet (z : TreeZ) (x : H (oZ z)) : Prop :=
  ∀ n : TreeN, ip (oZ z) (u z (TreeN.succ n)) x = 𝟘

theorem p3rq_quiet_exact (z : TreeZ) (x : H (oZ z)) :
    p3rqQuiet z x ↔ ∀ n : TreeN, ip (oZ z) (v z) (p3pmIter z (TreeN.succ n) x) = 𝟘 := by
  unfold p3rqQuiet
  constructor
  · intro h n
    rw [← p3aw_past_adj]
    exact h n
  · intro h n
    rw [p3aw_past_adj]
    exact h n

def p3rqProtected (z : TreeZ) (x : H (oZ z)) : Prop :=
  (∀ n : TreeN, ip (oZ z) (u z n) x = 𝟘) ∧ (∀ n : TreeN, ip (oZ z) (s z n) x = 𝟘)

theorem p3rq_protected_step (z : TreeZ) (x : H (oZ z)) (hx : p3rqProtected z x) :
    p3rqProtected z (L z x) := by
  constructor
  · intro n
    rw [p3ca_step_adj]
    exact hx.1 (TreeN.succ n)
  · intro n
    cases n with
    | nil =>
      change ip (oZ z) (v z) (L z x) = 𝟘
      rw [p3ca_step_adj]
      exact hx.1 TreeN.one
    | cons uhead k =>
      cases uhead
      change ip (oZ z) (L z (s z k)) (L z x) = 𝟘
      rw [p3cs_step_pair]
      exact hx.2 k

theorem p3rq_protected_back (z : TreeZ) (x : H (oZ z)) (hx : p3rqProtected z x) :
    p3rqProtected z (B z x) := by
  have hh (n : TreeN) : ip (oZ z) (s z n) (B z x) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm _ (s z n),← p3ca_step_adj,p3aw_aux_shift,
      omegaHaarCompletion_pair_comm]
    exact hx.2 (TreeN.succ n)
  refine ⟨?_,hh⟩
  intro n
  cases n with
  | nil => exact hh TreeN.zero
  | cons uhead k =>
    cases uhead
    change ip (oZ z) (B z (u z k)) (B z x) = 𝟘
    rw [p3ra_back_pair]
    exact hx.1 k

theorem p3rq_dark_quiet_iff (z : TreeZ) (x : H (oZ z)) (hx : p3rqDark z x) :
    p3rqQuiet z x ↔ p3rqProtected z x := by
  constructor
  · intro h
    refine ⟨?_,fun n => hx _ (p3aw_aux_sector z n)⟩
    intro n
    cases n with
    | nil => exact hx _ (p3aw_seed_sector z)
    | cons _ k => exact h k
  · intro h n
    exact h.1 (TreeN.succ n)

theorem p3rq_hold_protected (z : TreeZ) : p3rqProtected z (hld z) := by
  constructor
  · intro n
    rw [p3aw_past_adj]
    exact p3aw_held_aux_dark z TreeN.zero n
  · intro n
    exact p3aw_held_aux_dark z n TreeN.zero

theorem p3rq_protected_add (z : TreeZ) (x y : H (oZ z))
    (hx : p3rqProtected z x) (hy : p3rqProtected z y) :
    p3rqProtected z (omegaHaarCompletion_add (oZ z) x y) := by
  constructor <;> intro n <;>
    rw [omegaHaarCompletion_pair_add_right]
  · rw [hx.1,hy.1,add_zero]
  · rw [hx.2,hy.2,add_zero]

theorem p3rq_protected_scale (z : TreeZ) (a : TreeR QStar) (x : H (oZ z))
    (hx : p3rqProtected z x) :
    p3rqProtected z (omegaHaarCompletion_scale (oZ z) a x) := by
  constructor <;> intro n <;> rw [omegaHaarCompletion_pair_scale_right]
  · rw [hx.1,mul_zero]
  · rw [hx.2,mul_zero]


theorem p3rq_inlet_protected (z : TreeZ) : p3rqProtected z (i0 z) := by
  constructor
  · intro n
    cases n with
    | nil =>
      change ip (oZ z) (v z) (i0 z) = 𝟘
      rw [omegaHaarCompletion_pair_comm]
      exact p3aw_sector_inlet_orth z _ (p3aw_seed_sector z)
    | cons uhead k =>
      cases uhead
      change ip (oZ z) (u z (TreeN.succ k)) (i0 z) = 𝟘
      rw [p3aw_past_adj]
      change ip (oZ z) (v z) (L z (p3pmIter z k (i0 z))) = 𝟘
      rw [← p3pm_iter_commute,p3ca_actual_i,p3pm_iter_frame,p3pm_iter_emit,
        r169Frame_pair_right]
      have h := p3aw_held_aux_dark z TreeN.zero k
      change ip (oZ z) (v z) (p3pmIter z k (hld z)) = 𝟘 at h
      rw [h,omegaHaarCompletion_pair_comm _ (v z)]
      have hs := p3aw_cross_orth z k TreeN.zero
      change ip (oZ z) (p3csEmitted z k) (v z) = 𝟘 at hs
      rw [hs,mul_zero,mul_zero,add_zero]
  · intro n
    rw [omegaHaarCompletion_pair_comm]
    exact p3aw_sector_inlet_orth z _ (p3aw_aux_sector z n)

def p3rqPrepare (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  omegaHaarCompletion_add (oZ z) (cnnaBinaryShell (oZ z) [] x)
    (cnnaBinaryShell (oZ z) [p3daBinaryChild] x)

theorem p3rq_prepared_protected (z : TreeZ) (x : H (oZ z)) :
    p3rqProtected z (p3rqPrepare z x) := by
  unfold p3rqPrepare
  rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one]
  exact p3rq_protected_add z _ _
    (p3rq_protected_scale z _ _ (p3rq_inlet_protected z))
    (p3rq_protected_scale z _ _ (p3rq_hold_protected z))

theorem p3rq_prepared_dark (z : TreeZ) (x : H (oZ z)) : p3rqDark z (p3rqPrepare z x) := by
  intro y hy
  unfold p3rqPrepare
  rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm _ y (i0 z),
    omegaHaarCompletion_pair_comm _ y (hld z),p3aw_sector_inlet_orth z y hy,
    p3aw_sector_held_orth z y hy,mul_zero,mul_zero,add_zero]

theorem p3rq_hold_prepared (z : TreeZ) : p3rqPrepare z (hld z) = hld z := by
  unfold p3rqPrepare
  rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one]
  have ho : ip (oZ z) (hld z) (i0 z) = 𝟘 :=
    p3da_binary_mode_orth _ _ _ (by intro h; cases h)
  rw [ho,p3da_binary_mode_unit,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]

theorem p3rq_line_protected (z : TreeZ) (axis x : H (oZ z))
    (ha : p3rqProtected z axis) (hx : p3rqProtected z x) :
    p3rqProtected z (p3cvLine (oZ z) axis x) := by
  unfold p3cvLine
  constructor <;> intro n <;>
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  · rw [ha.1,hx.1,mul_zero,neg_zero,add_zero]
  · rw [ha.2,hx.2,mul_zero,neg_zero,add_zero]

inductive P3rqOp where
  | forward
  | backward
  | holdShell
  | inletShell

def p3rqOperation (z : TreeZ) : P3rqOp → H (oZ z) → H (oZ z)
  | .forward => L z
  | .backward => B z
  | .holdShell => p3cvShellWord (oZ z) [p3daBinaryChild]
  | .inletShell => p3cvShellWord (oZ z) []

theorem p3rq_operation_protects (z : TreeZ) (op : P3rqOp) (x : H (oZ z))
    (hx : p3rqProtected z x) : p3rqProtected z (p3rqOperation z op x) := by
  cases op with
  | forward => exact p3rq_protected_step z x hx
  | backward => exact p3rq_protected_back z x hx
  | holdShell =>
    change p3rqProtected z (p3cvShellWord (oZ z) [p3daBinaryChild] x)
    rw [p3cv_shell_word_line]
    exact p3rq_line_protected z _ _ (p3rq_hold_protected z) hx
  | inletShell =>
    change p3rqProtected z (p3cvShellWord (oZ z) [] x)
    rw [p3cv_shell_word_line]
    exact p3rq_line_protected z _ _ (p3rq_inlet_protected z) hx

def p3rqRun (z : TreeZ) (x : H (oZ z)) : List P3rqOp → H (oZ z)
  | [] => x
  | op::rest => p3rqOperation z op (p3rqRun z x rest)

theorem p3rq_word_after_preparation (z : TreeZ) (x : H (oZ z)) (w : List P3rqOp) :
    p3rqProtected z (p3rqRun z (p3rqPrepare z x) w) := by
  induction w with
  | nil => exact p3rq_prepared_protected z x
  | cons op tail ih => exact p3rq_operation_protects z op _ ih


def p3rqPrepareWord (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  p3cvShellWord (oZ z) [] (p3cvShellWord (oZ z) [p3daBinaryChild] x)

theorem p3rq_prepare_word_pair (z : TreeZ) (w x : H (oZ z)) :
    ip (oZ z) w (p3rqPrepareWord z x) =
      ip (oZ z) w x + -(omegaRealTwo * ip (oZ z) w (p3rqPrepare z x)) := by
  have ho : ip (oZ z) (i0 z) (hld z) = 𝟘 :=
    p3da_binary_mode_orth _ _ _ (by intro h; cases h)
  unfold p3rqPrepareWord p3rqPrepare
  rw [p3cv_shell_word_line,p3cv_shell_word_line,p3cv_line_pair,
    p3cv_line_pair _ (hld z) _ (i0 z),ho,mul_zero,zero_add,p3cv_line_pair,
    cnna_binary_shell_rank_one,cnna_binary_shell_rank_one,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm _ x (i0 z),
    omegaHaarCompletion_pair_comm _ x (hld z),
    CRing.mul_neg,CRing.neg_mul,CRing.neg_add,CRing.neg_neg,left_distrib,CRing.neg_add]
  rw [mul_assoc,mul_assoc]
  dsimp only
  exact (add_assoc _ _ _).symm.trans (add_comm _ _)

theorem p3rq_word_selects_preparation (z : TreeZ) (x : H (oZ z)) :
    (∀ w : H (oZ z), ip (oZ z) w (p3rqPrepareWord z x) = -ip (oZ z) w x) ↔
      p3rqPrepare z x = x := by
  have ht (a : TreeR QStar) : a + -(omegaRealTwo*a) = -a := by
    rw [omegaRealTwo_mul_eq_add,CRing.neg_add,← add_assoc,add_neg_cancel,zero_add]
  constructor
  · intro hm
    apply omegaHaarCompletion_pair_ext
    intro w
    have hh := hm w
    rw [p3rq_prepare_word_pair,← ht (ip (oZ z) w x)] at hh
    have hj := CRing.add_left_cancel hh
    have hk := congrArg (fun y : TreeR QStar => -y) hj
    rw [neg_neg,neg_neg] at hk
    apply TreeR.mul_left_cancel_of_ne _ hk
    intro h0
    have hh := r165Two_half
    rw [h0,zero_mul] at hh
    exact TreeR.zero_ne_one hh
  · intro h w
    rw [p3rq_prepare_word_pair,h,ht]

theorem p3rq_word_selected_quiet (z : TreeZ) (x : H (oZ z))
    (h : ∀ w : H (oZ z), ip (oZ z) w (p3rqPrepareWord z x) = -ip (oZ z) w x) :
    p3rqDark z x ∧ p3rqProtected z x := by
  have he := (p3rq_word_selects_preparation z x).mp h
  rw [← he]
  exact ⟨p3rq_prepared_dark z x,p3rq_prepared_protected z x⟩


local notation "cut" => (fun z w => r249Deep (oZ z) TreeN.zero TreeN.zero w)
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "R" => omegaHaarCompletion_reflection

theorem p3rq_binary_reflections_commute (z : TreeZ) (a b : R248Word TreeN.zero) (x : H (oZ z)) :
    R (oZ z) (cut z a) (R (oZ z) (cut z b) x) =
      R (oZ z) (cut z b) (R (oZ z) (cut z a) x) := by
  apply (omegaHaarCompletion_responseStep_reverse_eq_iff (oZ z) (cut z a) (cut z b) x).mpr
  unfold omegaHaarCompletion_commutator
  rw [p3cz_same_arity_commute (oZ z) (cut z a) (cut z b) rfl]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).2 rfl

def p3rqPreparationLetters (z : TreeZ) : List OmegaHaarAnchorIndex :=
  [cut z [],cut z [rch],cut z [lch,lch],cut z [rch,lch]]

theorem p3rq_preparation_letter_count (z : TreeZ) : Word.depth (p3rqPreparationLetters z) = TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)) := rfl

theorem p3rq_preparation_letters_exact (z : TreeZ) (x : H (oZ z)) :
    p3cvEval (oZ z) (p3rqPreparationLetters z) x = p3rqPrepareWord z x := by
  unfold p3rqPrepareWord p3cvShellWord
  rw [p3rq_binary_reflections_commute z [rch] [lch],
    omegaHaarCompletion_reflection_involution]
  rfl

theorem p3rq_four_reflections_select_quiet (z : TreeZ) (x : H (oZ z))
    (h : ∀ w : H (oZ z), ip (oZ z) w (p3cvEval (oZ z) (p3rqPreparationLetters z) x) =
      -ip (oZ z) w x) :
    p3rqDark z x ∧ p3rqProtected z x := by
  apply p3rq_word_selected_quiet
  intro w
  rw [← p3rq_preparation_letters_exact]
  exact h w


theorem p3rq_prep_main_inlet_shape (z : TreeZ) (x : H (oZ z))
    (hf : p3rqPrepare z x = x) (hh : ip (oZ z) (hld z) x = 𝟘) :
    x = omegaHaarCompletion_scale (oZ z) (ip (oZ z) x (i0 z)) (i0 z) := by
  calc
    x = p3rqPrepare z x := hf.symm
    _ = _ := by
      unfold p3rqPrepare
      rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one,
        omegaHaarCompletion_pair_comm _ x (hld z),hh,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_add_zero]

theorem p3rq_prep_main_inlet_unit_square (z : TreeZ) (x : H (oZ z))
    (hf : p3rqPrepare z x = x) (hh : ip (oZ z) (hld z) x = 𝟘)
    (hu : ip (oZ z) x x = 𝟙) :
    ip (oZ z) x (i0 z) * ip (oZ z) x (i0 z) = 𝟙 := by
  let a := ip (oZ z) x (i0 z)
  have he : x = omegaHaarCompletion_scale (oZ z) a (i0 z) :=
    p3rq_prep_main_inlet_shape z x hf hh
  calc
    a*a = ip (oZ z) (omegaHaarCompletion_scale (oZ z) a (i0 z)) (omegaHaarCompletion_scale (oZ z) a (i0 z)) := by
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        p3da_binary_mode_unit,mul_one]
    _ = 𝟙 := (congrArg (fun y => ip (oZ z) y y) he.symm).trans hu

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3rq_dark_back
#print axioms LocalStar.Rootless.p3rq_dark_all_past
#print axioms LocalStar.Rootless.p3rq_past_dark
#print axioms LocalStar.Rootless.p3rq_cancel
#print axioms LocalStar.Rootless.p3rq_exact_delayed_arrival
#print axioms LocalStar.Rootless.p3rq_quiet_exact
#print axioms LocalStar.Rootless.p3rq_protected_step
#print axioms LocalStar.Rootless.p3rq_protected_back
#print axioms LocalStar.Rootless.p3rq_dark_quiet_iff
#print axioms LocalStar.Rootless.p3rq_hold_protected
#print axioms LocalStar.Rootless.p3rq_protected_add
#print axioms LocalStar.Rootless.p3rq_protected_scale
#print axioms LocalStar.Rootless.p3rq_inlet_protected
#print axioms LocalStar.Rootless.p3rq_prepared_protected
#print axioms LocalStar.Rootless.p3rq_prepared_dark
#print axioms LocalStar.Rootless.p3rq_hold_prepared
#print axioms LocalStar.Rootless.p3rq_line_protected
#print axioms LocalStar.Rootless.p3rq_operation_protects
#print axioms LocalStar.Rootless.p3rq_word_after_preparation
#print axioms LocalStar.Rootless.p3rq_prepare_word_pair
#print axioms LocalStar.Rootless.p3rq_word_selects_preparation
#print axioms LocalStar.Rootless.p3rq_word_selected_quiet
#print axioms LocalStar.Rootless.p3rq_binary_reflections_commute
#print axioms LocalStar.Rootless.p3rq_preparation_letter_count
#print axioms LocalStar.Rootless.p3rq_preparation_letters_exact
#print axioms LocalStar.Rootless.p3rq_four_reflections_select_quiet
#print axioms LocalStar.Rootless.p3rq_prep_main_inlet_shape
#print axioms LocalStar.Rootless.p3rq_prep_main_inlet_unit_square

-- CL-49 (claim bbfa96b30f0d4f0a95d4f9856e2f583f): accepted candidate PreparationDistance.lean, body verbatim (import line omitted), appended after the existing #print axioms lines.

/-!
# CL-49 — quantitative preparation distance from the four-reflection sign defect (P55)

`Phase3_0147.PreparationRule` builds the rank-two preparation `P = p3rqPrepare z` onto the
orthonormal inlet and held modes and the four-reflection word `W = p3rqPrepareWord z`, and shows
that `W` acts as `I - 2P` on pairings (`p3rq_prepare_word_pair`) and that `W x = -x` exactly when
`P x = x` (`p3rq_word_selects_preparation`).  This file makes the selection quantitative in the
native energy completion.

* `p3rq_prepare_pair`: `⟨w, P x⟩ = ⟨x, i₀⟩⟨w, i₀⟩ + ⟨x, h⟩⟨w, h⟩`.
* `p3rq_prepare_selfadjoint` and `p3rq_prepare_idem`: `P` is a self-adjoint idempotent.
* `p3rq_prepare_residual_orth`: `x - P x` is orthogonal to every `y` with `P y = y`.
* `p3rq_sign_defect_vector`: `W x + x = 2 (x - P x)`.
* `p3rq_sign_defect_energy`: `E(W x + x) = 4 E(x - P x)`.
* `p3rq_prepare_pythagoras`: `E(x - y) = E(x - P x) + E(P x - y)` for `P y = y`.
* `p3rq_prepare_nearest`: `E(x - P x) ≤ E(x - y)` for `P y = y`.
* `p3rq_sign_defect_distance`: `P x` lies in `ran P`, it is an energy-nearest point of `ran P`, and
  the sign-defect energy is four times that least squared distance.  So the energy distance from
  `x` to `ran P` is half the energy norm of the sign defect `W x + x`.

`E` is the completion pairing on the diagonal; no square root is taken, and no external Hilbert
realization is used.
-/

open CSR CRing TField TreeR LocalStar.PolyId

namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "i0" => (fun z => p3daBinaryMode (oZ z) [])
local notation "Pp" => p3rqPrepare
local notation "Wp" => p3rqPrepareWord
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "F" => TreeR QStar

private def k0 : TreeN := TreeN.zero
private def k1 : TreeN := TreeN.succ k0
private def k2 : TreeN := TreeN.succ k1
private def k3 : TreeN := TreeN.succ k2

private theorem cl49_defect_ring {K : Type} [CRing K] (a b : K) :
    (a + -((𝟙 + 𝟙) * b)) + a = (𝟙 + 𝟙) * (a + -b) :=
  polyCheck_sound (ρ := lookup [a,b])
    (show polyCheck ((PE.var k0 + -((PE.one + PE.one) * PE.var k1)) + PE.var k0)
      ((PE.one + PE.one) * (PE.var k0 + -(PE.var k1))) = true from by decide +kernel)

private theorem cl49_pyth_ring {K : Type} [CRing K] (a b c d : K) :
    (a + -b) + -(b + -c) = ((a + -d) + -(d + -d)) + ((d + -b) + -(b + -c)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d])
    (show polyCheck ((PE.var k0 + -(PE.var k1)) + -(PE.var k1 + -(PE.var k2)))
      (((PE.var k0 + -(PE.var k3)) + -(PE.var k3 + -(PE.var k3))) +
        ((PE.var k3 + -(PE.var k1)) + -(PE.var k1 + -(PE.var k2)))) = true from by decide +kernel)

private theorem cl49_hold_inlet (z : TreeZ) : ip (oZ z) (hld z) (i0 z) = 𝟘 :=
  p3da_binary_mode_orth _ _ _ (by intro h; cases h)

private theorem cl49_inlet_hold (z : TreeZ) : ip (oZ z) (i0 z) (hld z) = 𝟘 :=
  p3da_binary_mode_orth _ _ _ (by intro h; cases h)

/-- The preparation on pairings: `⟨w, P x⟩ = ⟨x, i₀⟩⟨w, i₀⟩ + ⟨x, h⟩⟨w, h⟩`. -/
theorem p3rq_prepare_pair (z : TreeZ) (w x : H (oZ z)) :
    ip (oZ z) w (Pp z x) =
      ip (oZ z) x (i0 z) * ip (oZ z) w (i0 z) + ip (oZ z) x (hld z) * ip (oZ z) w (hld z) := by
  unfold p3rqPrepare
  rw [cnna_binary_shell_rank_one, cnna_binary_shell_rank_one,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]

/-- `P` is self-adjoint for the completion pairing. -/
theorem p3rq_prepare_selfadjoint (z : TreeZ) (w x : H (oZ z)) :
    ip (oZ z) w (Pp z x) = ip (oZ z) (Pp z w) x := by
  rw [omegaHaarCompletion_pair_comm _ (Pp z w) x, p3rq_prepare_pair, p3rq_prepare_pair,
    mul_comm (ip (oZ z) x (i0 z)), mul_comm (ip (oZ z) x (hld z))]

/-- `P` is idempotent. -/
theorem p3rq_prepare_idem (z : TreeZ) (x : H (oZ z)) : Pp z (Pp z x) = Pp z x := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [p3rq_prepare_pair z w (Pp z x), p3rq_prepare_pair z w x,
    omegaHaarCompletion_pair_comm _ (Pp z x) (i0 z), omegaHaarCompletion_pair_comm _ (Pp z x) (hld z),
    p3rq_prepare_pair z (i0 z) x, p3rq_prepare_pair z (hld z) x, p3da_binary_mode_unit,
    p3da_binary_mode_unit, cl49_hold_inlet, cl49_inlet_hold, mul_one, mul_zero, add_zero,
    mul_zero, mul_one, zero_add]

/-- A vector fixed by `P` pairs with `x` as with `P x`. -/
theorem p3rq_prepare_fixed_pair (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (Pp z x) y = ip (oZ z) x y := by
  rw [← p3rq_prepare_selfadjoint, hy]

/-- The residual `x - P x` is orthogonal to `ran P`. -/
theorem p3rq_prepare_residual_orth (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x (Pp z x)) y = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left, p3rq_prepare_fixed_pair z x y hy, add_neg_cancel]

/-- **Sign defect as a vector.**  `W x + x = 2 (x - P x)`. -/
theorem p3rq_sign_defect_vector (z : TreeZ) (x : H (oZ z)) :
    omegaHaarCompletion_add (oZ z) (Wp z x) x = S (oZ z) omegaRealTwo (D (oZ z) x (Pp z x)) := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [omegaHaarCompletion_pair_add_right, p3rq_prepare_word_pair,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right]
  exact cl49_defect_ring _ _

/-- **Sign-defect energy.**  `E(W x + x) = 4 E(x - P x)`. -/
theorem p3rq_sign_defect_energy (z : TreeZ) (x : H (oZ z)) :
    ip (oZ z) (omegaHaarCompletion_add (oZ z) (Wp z x) x) (omegaHaarCompletion_add (oZ z) (Wp z x) x) =
      (omegaRealTwo * omegaRealTwo) * ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) := by
  rw [p3rq_sign_defect_vector, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, mul_assoc]

/-- **Pythagoras for the preparation.**  For `P y = y`,
`E(x - y) = E(x - P x) + E(P x - y)`. -/
theorem p3rq_prepare_pythagoras (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x y) (D (oZ z) x y) =
      ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) +
        ip (oZ z) (D (oZ z) (Pp z x) y) (D (oZ z) (Pp z x) y) := by
  have hPP : ip (oZ z) (Pp z x) (Pp z x) = ip (oZ z) x (Pp z x) := by
    rw [← p3rq_prepare_selfadjoint, p3rq_prepare_idem]
  have hPx : ip (oZ z) (Pp z x) x = ip (oZ z) x (Pp z x) := omegaHaarCompletion_pair_comm _ _ _
  have hPy : ip (oZ z) (Pp z x) y = ip (oZ z) x y := p3rq_prepare_fixed_pair z x y hy
  have hyP : ip (oZ z) y (Pp z x) = ip (oZ z) x y := by
    rw [omegaHaarCompletion_pair_comm, hPy]
  have hyx : ip (oZ z) y x = ip (oZ z) x y := omegaHaarCompletion_pair_comm _ _ _
  simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right]
  rw [hPP, hPx, hPy, hyP, hyx]
  exact cl49_pyth_ring _ _ _ _

/-- **Nearest point.**  `P x` is an energy-nearest point of `ran P`: `E(x - P x) ≤ E(x - y)` for
every `y` with `P y = y`. -/
theorem p3rq_prepare_nearest (z : TreeZ) (x y : H (oZ z)) (hy : Pp z y = y) :
    ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) ≤ ip (oZ z) (D (oZ z) x y) (D (oZ z) x y) := by
  rw [p3rq_prepare_pythagoras z x y hy]
  have h := TreeR.add_le_add_left (ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)))
    (omegaHaarCompletion_pair_nonneg (oZ z) (D (oZ z) (Pp z x) y))
  rw [add_zero] at h
  exact h

/-- **Quantitative preparation distance (CL-49, P55).**  `P x` lies in `ran P`, it is an
energy-nearest point of `ran P` to `x`, and the energy of the sign defect `W x + x` is four times
the least squared energy distance `E(x - P x)`. -/
theorem p3rq_sign_defect_distance (z : TreeZ) (x : H (oZ z)) :
    Pp z (Pp z x) = Pp z x ∧
      (∀ y : H (oZ z), Pp z y = y →
        ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) ≤ ip (oZ z) (D (oZ z) x y) (D (oZ z) x y)) ∧
      ip (oZ z) (omegaHaarCompletion_add (oZ z) (Wp z x) x) (omegaHaarCompletion_add (oZ z) (Wp z x) x) =
        (omegaRealTwo * omegaRealTwo) * ip (oZ z) (D (oZ z) x (Pp z x)) (D (oZ z) x (Pp z x)) :=
  ⟨p3rq_prepare_idem z x, p3rq_prepare_nearest z x, p3rq_sign_defect_energy z x⟩

end LocalStar.Rootless
