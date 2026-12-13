import Phase3_0145.ChannelStep

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground


local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport (-TreeZ.oneZ)

abbrev p3rcSpineWord (n : TreeN) : W := p3ppSpine n []

def p3rcMode (z : TreeZ) (n : TreeN) : H (oZ z) :=
  p3daBinaryMode (oZ z) (p3rcSpineWord n)

local notation "e" => p3rcMode

theorem p3rc_word_depth (n : TreeN) : Word.depth (p3rcSpineWord n) = n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change Word.depth (p3ppSpine (TreeN.succ n) []) = TreeN.succ n
    rw [p3cs_spine_succ]
    change TreeN.succ (Word.depth (p3rcSpineWord n)) = TreeN.succ n
    rw [ih]

theorem p3rc_mode_unit (z : TreeZ) (n : TreeN) : ip (oZ z) (e z n) (e z n) = 𝟙 :=
  p3da_binary_mode_unit _ _

theorem p3rc_mode_orth (z : TreeZ) (j k : TreeN) (hne : j ≠ k) :
    ip (oZ z) (e z j) (e z k) = 𝟘 := by
  apply p3da_binary_mode_orth
  intro h
  have hh := congrArg Word.depth h
  rw [p3rc_word_depth,p3rc_word_depth] at hh
  exact hne hh

theorem p3rc_root_shift (z : TreeZ) (j : TreeN) :
    omegaTranslate TreeN.zero TreeZ.oneZ
      (omegaSelectedWordNode TreeN.zero (oZ z) (p3rcSpineWord j)) =
      omegaSelectedWordNode TreeN.zero (oZ z) (p3rcSpineWord (TreeN.succ j)) := by
  induction j with
  | nil => rfl
  | cons u j ih =>
    cases u
    change omegaTranslate TreeN.zero TreeZ.oneZ
      (omegaSelectedWordNode TreeN.zero (oZ z) (p3ppSpine (TreeN.succ j) [])) =
      omegaSelectedWordNode TreeN.zero (oZ z) (p3ppSpine (TreeN.succ (TreeN.succ j)) [])
    rw [p3cs_spine_succ j [],p3cs_spine_succ (TreeN.succ j) [],
      omegaSelectedWordNode_cons,omegaSelectedWordNode_cons,omegaTranslate_step,ih]

theorem p3rc_mode_shift (z : TreeZ) (j : TreeN) : U (oZ z) (e z j) = e z (TreeN.succ j) := by
  apply p3cs_mode_transport
  rw [neg_neg]
  exact p3rc_root_shift z j

def p3rcCell (z : TreeZ) (j : TreeN) (x : H (oZ z)) : H (oZ z) :=
  ad (oZ z) (sc (oZ z) (ip (oZ z) x (e z j)) (e z j))
    (sc (oZ z) (ip (oZ z) x (e z (TreeN.succ j))) (e z (TreeN.succ j)))

def p3rcBasePrep (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  ad (oZ z) (cnnaBinaryShell (oZ z) [] x)
    (cnnaBinaryShell (oZ z) [p3daBinaryChild] x)

theorem p3rc_actual_preparation (z : TreeZ) (x : H (oZ z)) : p3rcCell z TreeN.zero x = p3rcBasePrep z x := by
  unfold p3rcBasePrep
  rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one]
  rfl

theorem p3rc_mode_coefficient_covariant (z : TreeZ) (j : TreeN) (x : H (oZ z)) :
    ip (oZ z) (U (oZ z) x) (e z (TreeN.succ j)) = ip (oZ z) x (e z j) := by
  rw [← p3rc_mode_shift,p3sel_transport_pair]

theorem p3rc_cell_covariant (z : TreeZ) (j : TreeN) (x : H (oZ z)) :
    p3rcCell z (TreeN.succ j) (U (oZ z) x) = U (oZ z) (p3rcCell z j x) := by
  unfold p3rcCell
  rw [p3sel_transport_add,p3sel_transport_scale,p3sel_transport_scale,
    p3rc_mode_shift,p3rc_mode_shift,p3rc_mode_coefficient_covariant,p3rc_mode_coefficient_covariant]

theorem p3rc_cell_far_coeff (z : TreeZ) (j k : TreeN) (x : H (oZ z))
    (h₁ : j ≠ k) (h₂ : TreeN.succ j ≠ k) : ip (oZ z) (p3rcCell z j x) (e z k) = 𝟘 := by
  unfold p3rcCell
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,p3rc_mode_orth z j k h₁,p3rc_mode_orth z (TreeN.succ j) k h₂,
    mul_zero,mul_zero,add_zero]

theorem p3rc_disjoint_cells (z : TreeZ) (j k : TreeN) (x : H (oZ z))
    (hne : TreeN.PathLT (TreeN.succ j) k) : p3rcCell z j (p3rcCell z k x) = Z (oZ z) := by
  have hjk := TreeN.lt_trans (TreeN.lt_succ_self j) hne
  have hjks := TreeN.lt_trans hjk (TreeN.lt_succ_self k)
  have hsks := TreeN.lt_trans hne (TreeN.lt_succ_self k)
  rw [p3rcCell]
  rw [p3rc_cell_far_coeff z k j x (Ne.symm (TreeN.ne_of_lt hjk)) (Ne.symm (TreeN.ne_of_lt hjks)),
    p3rc_cell_far_coeff z k (TreeN.succ j) x (Ne.symm (TreeN.ne_of_lt hne)) (Ne.symm (TreeN.ne_of_lt hsks)),
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem p3rc_two_anchors_no_common (z : TreeZ) (j k : TreeN) (x : H (oZ z))
    (hne : TreeN.PathLT (TreeN.succ j) k) (hj : p3rcCell z j x = x) (hk : p3rcCell z k x = x) : x = Z (oZ z) := by
  calc
    x = p3rcCell z j x := hj.symm
    _ = p3rcCell z j (p3rcCell z k x) := congrArg (p3rcCell z j) hk.symm
    _ = Z (oZ z) := p3rc_disjoint_cells z j k x hne

theorem p3rc_adjacent_anchors_shape (z : TreeZ) (j : TreeN) (x : H (oZ z))
    (hj : p3rcCell z j x = x) (hk : p3rcCell z (TreeN.succ j) x = x) :
    x = sc (oZ z) (ip (oZ z) x (e z (TreeN.succ j))) (e z (TreeN.succ j)) := by
  have h : ip (oZ z) x (e z j) = 𝟘 := by
    calc
      _ = ip (oZ z) (p3rcCell z (TreeN.succ j) x) (e z j) := congrArg (fun y => ip (oZ z) y (e z j)) hk.symm
      _ = _ := p3rc_cell_far_coeff z (TreeN.succ j) j x (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j)))
        (Ne.symm (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self j) (TreeN.lt_succ_self (TreeN.succ j)))))
  calc
    x = p3rcCell z j x := hj.symm
    _ = _ := by
      unfold p3rcCell
      rw [h,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem p3rc_no_shift_stable_selection (z : TreeZ)
    (h : ∀ x : H (oZ z), p3rcBasePrep z x = x → p3rcBasePrep z (U (oZ z) x) = U (oZ z) x)
    (x : H (oZ z)) (hx : p3rcBasePrep z x = x) : x = Z (oZ z) := by
  let y := U (oZ z) x
  let w := U (oZ z) y
  have h0 : p3rcCell z TreeN.zero x = x := (p3rc_actual_preparation z x).trans hx
  have h1 : p3rcCell z TreeN.one y = y :=
    (p3rc_cell_covariant z TreeN.zero x).trans (congrArg (U (oZ z)) h0)
  have h2 : p3rcCell z (TreeN.succ TreeN.one) w = w :=
    (p3rc_cell_covariant z TreeN.one y).trans (congrArg (U (oZ z)) h1)
  have hw : w = Z (oZ z) :=
    p3rc_two_anchors_no_common z TreeN.zero (TreeN.succ TreeN.one) w (TreeN.lt_succ_self TreeN.one)
      ((p3rc_actual_preparation z w).trans (h y (h x hx))) h2
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro v
  have hp := p3sel_transport_pair (-TreeZ.oneZ) (oZ z)
    (U (oZ z) v) y
  change ip (oZ z) (U (oZ z) (U (oZ z) v)) w = ip (oZ z) (U (oZ z) v) (U (oZ z) x) at hp
  rw [hw,omegaHaarCompletion_pair_zero_right,p3sel_transport_pair] at hp
  rw [omegaHaarCompletion_pair_zero_right]
  exact hp.symm


theorem p3rc_two_moves_leave_initial_cell (z : TreeZ) (x : H (oZ z))
    (hx : p3rcBasePrep z x = x) :
    p3rcBasePrep z (U (oZ z) (U (oZ z) x)) = Z (oZ z) := by
  let y := U (oZ z) x
  let w := U (oZ z) y
  have h0 : p3rcCell z TreeN.zero x = x := (p3rc_actual_preparation z x).trans hx
  have h1 : p3rcCell z TreeN.one y = y :=
    (p3rc_cell_covariant z TreeN.zero x).trans (congrArg (U (oZ z)) h0)
  have h2 : p3rcCell z (TreeN.succ TreeN.one) w = w :=
    (p3rc_cell_covariant z TreeN.one y).trans (congrArg (U (oZ z)) h1)
  change p3rcBasePrep z w = _
  rw [← p3rc_actual_preparation,← h2]
  exact p3rc_disjoint_cells z TreeN.zero (TreeN.succ TreeN.one) w (TreeN.lt_succ_self TreeN.one)


theorem p3rc_adjacent_overlap_exact (z : TreeZ) (j : TreeN) (x : H (oZ z)) :
    (p3rcCell z j x = x ∧ p3rcCell z (TreeN.succ j) x = x) ↔
      ∃ a : TreeR QStar, x = sc (oZ z) a (e z (TreeN.succ j)) := by
  constructor
  · intro h
    exact ⟨_,p3rc_adjacent_anchors_shape z j x h.1 h.2⟩
  · rintro ⟨a,rfl⟩
    constructor
    · unfold p3rcCell
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        p3rc_mode_orth z (TreeN.succ j) j (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j))),p3rc_mode_unit,mul_zero,mul_one,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    · unfold p3rcCell
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        p3rc_mode_unit,p3rc_mode_orth z (TreeN.succ j) (TreeN.succ (TreeN.succ j)) (TreeN.ne_of_lt (TreeN.lt_succ_self (TreeN.succ j))),mul_one,mul_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

end LocalStar.Rootless


#print axioms LocalStar.Rootless.p3rc_word_depth
#print axioms LocalStar.Rootless.p3rc_mode_unit
#print axioms LocalStar.Rootless.p3rc_mode_orth
#print axioms LocalStar.Rootless.p3rc_root_shift
#print axioms LocalStar.Rootless.p3rc_mode_shift
#print axioms LocalStar.Rootless.p3rc_actual_preparation
#print axioms LocalStar.Rootless.p3rc_mode_coefficient_covariant
#print axioms LocalStar.Rootless.p3rc_cell_covariant
#print axioms LocalStar.Rootless.p3rc_cell_far_coeff
#print axioms LocalStar.Rootless.p3rc_disjoint_cells
#print axioms LocalStar.Rootless.p3rc_two_anchors_no_common
#print axioms LocalStar.Rootless.p3rc_adjacent_anchors_shape
#print axioms LocalStar.Rootless.p3rc_no_shift_stable_selection
#print axioms LocalStar.Rootless.p3rc_two_moves_leave_initial_cell
#print axioms LocalStar.Rootless.p3rc_adjacent_overlap_exact
