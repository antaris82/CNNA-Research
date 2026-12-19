import Phase3_0220.CL218NativeCompoundFrame
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundClosure.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundClosure; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeCompoundClosure
open NativeFirstPlane NativeCompoundFrame

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_responseStep

inductive FourSpan (p : N) (u v y z : H p) : H p → Prop
  | first : FourSpan p u v y z u
  | second : FourSpan p u v y z v
  | third : FourSpan p u v y z y
  | fourth : FourSpan p u v y z z
  | add {a b} : FourSpan p u v y z a → FourSpan p u v y z b → FourSpan p u v y z (A p a b)
  | scale {a} (c : F) : FourSpan p u v y z a → FourSpan p u v y z (S p c a)

theorem diff_add (p : N) (x y : H p) : A p y (D p x y) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    add_left_comm,add_neg_cancel,add_zero]

theorem diff_as_add (p : N) (x y : H p) : D p x y = A p x (S p (-𝟙) y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem FourSpan.diff {p : N} {u v y z x s : H p}
    (hx : FourSpan p u v y z x) (hs : FourSpan p u v y z s) :
    FourSpan p u v y z (D p x s) := by
  rw [diff_as_add]
  exact .add hx (.scale _ hs)

theorem FourSpan.map {p : N} {u v y z : H p} (L : H p → H p)
    (ha : ∀ a b, L (A p a b) = A p (L a) (L b))
    (hs : ∀ c a, L (S p c a) = S p c (L a))
    (hu : FourSpan p u v y z (L u)) (hv : FourSpan p u v y z (L v))
    (hy : FourSpan p u v y z (L y)) (hz : FourSpan p u v y z (L z))
    (x : H p) (h : FourSpan p u v y z x) : FourSpan p u v y z (L x) := by
  induction h with
  | first => exact hu
  | second => exact hv
  | third => exact hy
  | fourth => exact hz
  | add _ _ h₁ h₂ =>
    rw [ha]
    exact .add h₁ h₂
  | scale c _ h₁ =>
    rw [hs]
    exact .scale c h₁

def middle (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (x : H p) : H p :=
  let v := omegaStep TreeN.zero p c.idx
  R v p (StarCompression.turn v d m (R p v x))

def middleProject (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (x : H p) : H p :=
  let v := omegaStep TreeN.zero p c.idx
  R v p (StarCompression.star v d m (R p v x))

theorem middle_add (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (x y : H p) :
    middle p b d m c (A p x y) = A p (middle p b d m c x) (middle p b d m c y) := by
  unfold middle
  dsimp only
  rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]

theorem middle_scale (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (r : F) (x : H p) :
    middle p b d m c (S p r x) = S p r (middle p b d m c x) := by
  unfold middle
  dsimp only
  rw [omegaHaarCompletion_rebase_scale,turn_scale,omegaHaarCompletion_rebase_scale]

theorem middle_roundtrip (p : N) (b d m : TreeN) (c : Child (r248Arity b)) (x : H p) :
    let v := omegaStep TreeN.zero p c.idx
    middle p b d m c (middle p b d m c x) =
      R v p (StarCompression.turn v d m (StarCompression.turn v d m (R p v x))) := by
  unfold middle
  dsimp only
  rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem middle_defect_fixes (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d hd c
    let T := middle p b d m c
    T (T (D p w r)) = D p w r ∧ T (T (D p r y)) = D p r y := by
  dsimp only
  have hh := NativeStarReturn.middle_square_fixes_incoming_hidden p b d m hd hm c
  have hr := middle_residual_fixed p b d m hd hm c
  dsimp only at hh hr
  constructor
  · rw [middle_roundtrip,hh,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  · rw [middle_roundtrip,hr,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem middle_basis_actions (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLE d m) (c : Child (r248Arity b)) :
    let y := StarOverlap.visible p b d hd c
    let z := middleProject p b d m c y
    let l := ofQ (StarCompression.gain d m)
    let T := middle p b d m c
    T y = A p (S p ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) y) (S p (-omegaRealTwo) z) ∧
    T z = A p (S p (omegaRealTwo*l) y) (S p (𝟙 + -omegaRealTwo) z) := by
  let v := omegaStep TreeN.zero p c.idx
  let y := StarOverlap.visible p b d hd c
  let Y := R p v y
  have hm₀ := middle_visible_modal p b d m hd hm c
  have hh := turn_mode_actions v d m Y (ofQ (StarCompression.gain d m)) hm₀.1 hm₀.2
  dsimp only
  constructor
  · unfold middle
    change R v p (StarCompression.turn v d m Y) = _
    rw [hh.1,omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,
      omegaHaarCompletion_rebase_scale]
    unfold Y
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    rfl
  · unfold middle middleProject
    dsimp only
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    change R v p (StarCompression.turn v d m (StarCompression.star v d m Y)) = _
    rw [hh.2,omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,
      omegaHaarCompletion_rebase_scale]
    unfold Y
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem first_square_preserves (p : N) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (y z x : H p) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let U := W p (r249Base p b) (r249Deep p b d [c])
    FourSpan p w r y z x → FourSpan p w r y z (U (U x)) := by
  let a := r249Base p b
  let e := r249Deep p b d [c]
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let U := W p a e
  let L := FourSpan p w r y z
  change L x → L (U (U x))
  intro hx
  have ha := r249_eta_angleMode p b d (TreeN.le_of_lt hlt) [c]
  have hw := first_plane_actions p a e w _ ha
  have h₁ : L (U w) := by
    rw [show U w = _ from hw.1]
    exact .add (.scale _ .first) (.scale _ .second)
  have h₂ : L (U r) := by
    rw [show U r = _ from hw.2]
    exact .add (.scale _ .first) (.scale _ .second)
  have hc : P p a r = S p (ofQ (r249Lambda b d (Word.depth [c]))) w := by
    have hh := ha.2
    unfold omegaHaarAngle at hh
    rw [ha.1] at hh
    exact hh
  have h₃ : L (U (partner p a e w)) := by
    unfold partner
    change L (U (D p r (P p a r)))
    unfold U
    rw [hc,step_difference,step_scale]
    exact FourSpan.diff h₂ (.scale _ h₁)
  suffices hh : L (D p (U (U x)) x) by
    have g := FourSpan.add hx hh
    rw [diff_add] at g
    exact g
  unfold U
  rw [native_square_defect p b d hlt c x]
  exact FourSpan.diff (.scale _ h₁) (.scale _ h₃)

theorem middle_square_preserves (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) (x : H p) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d hd c
    let z := middleProject p b d m c y
    let T := middle p b d m c
    FourSpan p w r y z x → FourSpan p w r y z (T (T x)) := by
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let y := StarOverlap.visible p b d hd c
  let z := middleProject p b d m c y
  let T := middle p b d m c
  let L := FourSpan p w r y z
  change L x → L (T (T x))
  intro hx
  have ha (a b : H p) : T (T (A p a b)) = A p (T (T a)) (T (T b)) := by
    unfold T
    rw [middle_add,middle_add]
  have hs (c₀ : F) (a : H p) : T (T (S p c₀ a)) = S p c₀ (T (T a)) := by
    unfold T
    rw [middle_scale,middle_scale]
  have hb := middle_basis_actions p b d m hd (TreeN.le_of_lt hm) c
  have h₁ : L (T y) := by
    rw [show T y = _ from hb.1]
    exact .add (.scale _ .third) (.scale _ .fourth)
  have h₂ : L (T z) := by
    rw [show T z = _ from hb.2]
    exact .add (.scale _ .third) (.scale _ .fourth)
  have hy : L (T (T y)) := by
    change L (T (T y))
    rw [show T y = _ from hb.1]
    unfold T
    rw [middle_add,middle_scale,middle_scale]
    exact .add (.scale _ h₁) (.scale _ h₂)
  have hz : L (T (T z)) := by
    rw [show T z = _ from hb.2]
    unfold T
    rw [middle_add,middle_scale,middle_scale]
    exact .add (.scale _ h₁) (.scale _ h₂)
  have hk := middle_defect_fixes p b d m hd hm c
  have hr : L (T (T r)) := by
    rw [← diff_add p r y,ha, show T (T (D p r y)) = D p r y from hk.2]
    exact .add hy (.diff .second .third)
  have hw : L (T (T w)) := by
    rw [← diff_add p w r,ha,show T (T (D p w r)) = D p w r from hk.1]
    exact .add hr (.diff .first .second)
  exact FourSpan.map (fun x => T (T x)) ha hs hw hr hy hz x hx

theorem compound_preserves (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) (x : H p) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    let U := W p (r249Base p b) (r249Deep p b d [c])
    let T := middle p b d m c
    FourSpan p w r y z x → FourSpan p w r y z (T (T (U (U x)))) := by
  dsimp only
  intro h
  exact middle_square_preserves p b d m (TreeN.le_of_lt hd) hm c _
    (first_square_preserves p b d hd c _ _ _ h)

end LocalStar.Rootless.NativeCompoundClosure
