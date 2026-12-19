import Phase3_0201.FoilR249CrossingRange
import Phase3_0154.ExteriorPackets
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeFirstPlane.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeFirstPlane.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeFirstPlane

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => omegaHaarCompletion_responseStep

theorem crossing_witness (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (j : Child (r248Arity b)) (xs : R248Word b) (x : H p)
    (hx : P p (r249Base p b) x = Z p) :
    ∃ k : F, P p (r249Base p b) (P p (r249Deep p b d (j::xs)) x) =
      S p k (r249Eta p b (j::xs)) := by
  let q := r249Base p b
  let a := r249Deep p b d (j::xs)
  let l := r249CL b d (j::xs)
  let n := r249CN b d (j::xs)
  let z := r249Eta p b (j::xs)
  let y := P p q (P p a x)
  have hy := ff_r249_middle_contains_crossing p q a l n
    (r249C_path_poly p b d (TreeN.le_of_lt hlt) j xs) (r249C_normalizes b d hlt j xs) x hx
  exact ⟨r249CK b (j::xs) * B p y z,
    hy.symm.trans (r249C_path_rank_one p b d hlt j xs y)⟩

def partner (p : N) (a d : I) (w : H p) : H p :=
  D p (P p d w) (P p a (P p d w))

theorem crossing_exact (p : N) (a d : I) (w : H p)
    (hw : P p a w = w) (hu : B p w w = 𝟙)
    (hline : ∀ x, P p a x = Z p → ∃ k : F, P p a (P p d x) = S p k w)
    (x : H p) :
    P p a (P p d (D p x (P p a x))) = S p (B p (partner p a d w) x) w := by
  have hx : P p a (D p x (P p a x)) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  obtain ⟨k,hk⟩ := hline _ hx
  have ht := congrArg (B p w) hk
  rw [← omegaHaarCompletion_reminimize_selfAdjoint, hw,
    ← omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_pair_difference_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_pair_scale_right,hu,mul_one] at ht
  rw [hk, ← ht, partner, omegaHaarCompletion_pair_difference_left]

theorem commutator_exact (p : N) (a d : I) (w : H p)
    (hw : P p a w = w) (hu : B p w w = 𝟙)
    (hline : ∀ x, P p a x = Z p → ∃ k : F, P p a (P p d x) = S p k w)
    (x : H p) :
    omegaHaarCompletion_commutator p a d x =
      D p (S p (B p (partner p a d w) x) w) (S p (B p w x) (partner p a d w)) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  have hx := congrArg (B p y) (crossing_exact p a d w hw hu hline x)
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right] at hx
  have hy := congrArg (fun z => B p z x) (crossing_exact p a d w hw hu hline y)
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_scale_left] at hy
  rw [omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reminimize_selfAdjoint] at hy
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right, ← hx,
    mul_comm (B p w x), omegaHaarCompletion_pair_comm p y (partner p a d w), ← hy]
  exact add_sub_add_right _ _ _ |>.symm

theorem native_commutator (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (x : H p) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let w := r249Eta p b [c]
    omegaHaarCompletion_commutator p a e x =
       D p (S p (B p (partner p a e w) x) w) (S p (B p w x) (partner p a e w)) := by
  apply commutator_exact
  · exact r249_eta_fixed p b [c]
  · rw [r249_eta_cons]
    change B p (A p (S p _ (Z p)) (r249Eval p b [] c))
      (A p (S p _ (Z p)) (r249Eval p b [] c)) = 𝟙
    rw [omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add, r249_eval_unit]
  · exact crossing_witness p b d hlt c []

theorem reverse_fixed (p : N) (a d : I) (x : H p)
    (h : omegaHaarCompletion_commutator p a d x = Z p) :
    W p a d (W p a d x) = x := by
  rw [(omegaHaarCompletion_responseStep_reverse_eq_iff p a d x).mpr h,
    omegaHaarCompletion_responseStep_inverse]

theorem native_perp_fixed (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (x : H p)
    (h₁ : B p (r249Eta p b [c]) x = 𝟘)
    (h₂ : B p (partner p (r249Base p b) (r249Deep p b d [c]) (r249Eta p b [c])) x = 𝟘) :
    W p (r249Base p b) (r249Deep p b d [c])
      (W p (r249Base p b) (r249Deep p b d [c]) x) = x := by
  apply reverse_fixed
  have h := native_commutator p b d hlt c x
  dsimp only at h
  rw [h,h₁,h₂,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem step_add (p : N) (a d : I) (x y : H p) :
    W p a d (A p x y) = A p (W p a d x) (W p a d y) := by
  unfold omegaHaarCompletion_responseStep
  rw [ff_reflection_add, ff_reflection_add]

theorem step_scale (p : N) (a d : I) (u : F) (x : H p) :
    W p a d (S p u x) = S p u (W p a d x) := by
  unfold omegaHaarCompletion_responseStep
  rw [ff_reflection_scale, ff_reflection_scale]

theorem step_difference (p : N) (a d : I) (x y : H p) :
    W p a d (D p x y) = D p (W p a d x) (W p a d y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a z,
    omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z,
    omegaHaarCompletion_pair_difference_right]

theorem square_defect (p : N) (a d : I) (x : H p) :
    D p (W p a d (W p a d x)) x =
      S p (omegaRealTwo*omegaRealTwo) (W p a d (omegaHaarCompletion_commutator p a d x)) := by
  calc
    _ = W p a d (D p (W p a d x) (W p d a x)) := by
      rw [step_difference, omegaHaarCompletion_responseStep_inverse]
    _ = _ := by rw [omegaHaarCompletion_responseStep_antisym, step_scale]

theorem native_square_defect (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (x : H p) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let w := r249Eta p b [c]
    let v := partner p a e w
    D p (W p a e (W p a e x)) x =
      D p (S p ((omegaRealTwo*omegaRealTwo)*B p v x) (W p a e w))
        (S p ((omegaRealTwo*omegaRealTwo)*B p w x) (W p a e v)) := by
  dsimp only
  rw [square_defect, native_commutator p b d hlt c x]
  rw [step_difference, step_scale, step_scale]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, left_distrib, mul_neg]
  simp only [mul_assoc]

theorem step_expand (p : N) (a d : I) (x : H p) :
    W p a d x = A p (S p (omegaRealTwo*omegaRealTwo) (P p a (P p d x)))
      (A p (S p (-omegaRealTwo) (P p a x)) (A p (S p (-omegaRealTwo) (P p d x)) x)) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right, neg_mul, neg_mul]

theorem first_plane_actions (p : N) (a d : I) (w : H p) (l : F)
    (h : OmegaHaarAngleMode p a d l w) :
    W p a d w =
      A p (S p ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) w)
        (S p (-omegaRealTwo) (P p d w)) ∧
    W p a d (P p d w) =
      A p (S p (omegaRealTwo*l) w) (S p (𝟙 + -omegaRealTwo) (P p d w)) := by
  have hc : P p a (P p d w) = S p l w := by
    have hh := h.2
    unfold omegaHaarAngle at hh
    rw [h.1] at hh
    exact hh
  constructor
  · rw [step_expand,h.1,hc]
    apply omegaHaarCompletion_pair_ext p
    intro y
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    rw [right_distrib, right_distrib, one_mul, mul_assoc (omegaRealTwo*omegaRealTwo)]
    let u := (omegaRealTwo*omegaRealTwo)*(l*B p y w)
    let v := -omegaRealTwo * B p y w
    let z := -omegaRealTwo * B p y (P p d w)
    let s := B p y w
    change u+(v+(z+s)) = ((u+v)+s)+z
    rw [add_comm z s, ← add_assoc u, ← add_assoc (u+v)]
  · rw [step_expand,omegaHaarCompletion_reminimize_idem,hc]
    apply omegaHaarCompletion_pair_ext p
    intro y
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    rw [right_distrib,one_mul, mul_assoc omegaRealTwo l]
    have ht (z : F) : (omegaRealTwo*omegaRealTwo)*z + (-omegaRealTwo)*z = omegaRealTwo*z := by
      rw [mul_assoc, neg_mul, omegaRealTwo_mul_eq_add, add_assoc, add_neg_cancel, add_zero]
    rw [← add_assoc, ht, add_comm (-omegaRealTwo * B p y (P p d w))]

end LocalStar.Rootless.NativeFirstPlane
