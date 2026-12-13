import Phase3_0201.FoilO6LateralLadder

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "X" => ffLateralOut

private def ffO6WindowIndex (reverse : Bool) (j : TreeN) :=
    if reverse then s j else j

private abbrev ffO6WindowMode (p : N) (g : FFLateralSite) (reverse : Bool) (j : TreeN) :=
    X p g (ffO6WindowIndex reverse j)

private theorem ff_o6_window_pair_same (p : N) (g : FFLateralSite) (v : Bool) (j : TreeN) :
    B p (ffO6WindowMode p g v j) (ffO6WindowMode p g v j) = 𝟙 :=
    ff_o6_lateral_unit p g _

private theorem ff_o6_window_pair_distinct (p : N) (g : FFLateralSite) (v : Bool)
    (j k : TreeN) (h : j ≠ k) :
    B p (ffO6WindowMode p g v j) (ffO6WindowMode p g v k) = 𝟘 := by
    apply (ff_buffer_arm_gram p g.node g.arity g.out).2
    intro he
    cases v
    · exact h he
    · exact h (List.cons.inj he).2

def ffO6WindowEdge (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (j : TreeN) (x : H p) : H p :=
    S p (w j * B p (ffO6WindowMode p g v j) x) (ffO6WindowMode p g (!v) j)

def ffO6WeightedWindow (p : N) (g : FFLateralSite) (w : TreeN → F) (v : Bool) :
    TreeN → H p → H p
  | [], _ => Z p
  | _ :: k, x => A p (ffO6WeightedWindow p g w v k x) (ffO6WindowEdge p g w v k x)

private theorem ff_o6_window_step (p : N) (g : FFLateralSite) (w : TreeN → F) (v : Bool)
    (k : TreeN) (x : H p) :
    ffO6WeightedWindow p g w v (UnitChild.only :: k) x =
      A p (ffO6WeightedWindow p g w v k x) (ffO6WindowEdge p g w v k x) := rfl

theorem ff_o6_weighted_window_adjoint (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (x y : H p) :
    B p (ffO6WeightedWindow p g w false k x) y =
      B p x (ffO6WeightedWindow p g w true k y) := by
    induction k with
    | nil =>
        change B p (Z p) y = B p x (Z p)
        rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]
    | cons h k ih =>
        cases h
        rw [ff_o6_window_step,ff_o6_window_step,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,ih]
        congr 1
        unfold ffO6WindowEdge
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_comm p (ffO6WindowMode p g false k) x]
        have hh (a b c : F) : (a*b)*c = (a*c)*b := by
          rw [mul_assoc,mul_comm b c,← mul_assoc]
        exact hh _ _ _

theorem ff_o6_weighted_window_scale (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k : TreeN) (c : F) (x : H p) :
    ffO6WeightedWindow p g w v k (S p c x) = S p c (ffO6WeightedWindow p g w v k x) := by
    induction k with
    | nil =>
        change Z p = S p c (Z p)
        rw [omegaHaarCompletion_scale_zeroVector]
    | cons h k ih =>
        cases h
        rw [ff_o6_window_step,ff_o6_window_step,ih,omegaHaarCompletion_scale_add]
        congr 1
        unfold ffO6WindowEdge
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_scale_mul,
            ← mul_assoc,mul_comm (w k) c,mul_assoc]

private theorem ff_o6_window_edge_same (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (j : TreeN) :
    ffO6WindowEdge p g w v j (ffO6WindowMode p g v j) =
       S p (w j) (ffO6WindowMode p g (!v) j) := by
    unfold ffO6WindowEdge
    rw [ff_o6_window_pair_same,mul_one]

private theorem ff_o6_window_edge_distinct (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k j : TreeN) (h : k ≠ j) :
    ffO6WindowEdge p g w v k (ffO6WindowMode p g v j) = Z p := by
    unfold ffO6WindowEdge
    rw [ff_o6_window_pair_distinct p g v k j h,mul_zero,omegaHaarCompletion_scale_zero]

theorem ff_o6_window_outside (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k j : TreeN) (h : TreeN.PathLE k j) :
    ffO6WeightedWindow p g w v k (ffO6WindowMode p g v j) = Z p := by
    induction k with
    | nil => rfl
    | cons u k ih =>
        cases u
        have h' : TreeN.PathLE (s k) j := h
        have hh := TreeN.lt_of_succ_le h'
        rw [ff_o6_window_step,ih (TreeN.le_of_lt hh),
            ff_o6_window_edge_distinct p g w v k j (fun he => TreeN.lt_irrefl _ (he ▸ hh)),
            omegaHaarCompletion_add_zero]

theorem ff_o6_window_inside (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k j : TreeN) (h : TreeN.PathLT j k) :
    ffO6WeightedWindow p g w v k (ffO6WindowMode p g v j) =
       S p (w j) (ffO6WindowMode p g (!v) j) := by
    induction k with
    | nil => exact False.elim (TreeN.not_lt_zero _ h)
    | cons u k ih =>
        cases u
        have h' : TreeN.PathLT j (s k) := h
        have hle := TreeN.le_of_lt_succ h'
        rcases TreeN.lt_or_eq_or_gt j k with hlt | he | hgt
        · rw [ff_o6_window_step,ih hlt,
              ff_o6_window_edge_distinct p g w v k j (fun he => TreeN.lt_irrefl _ (he ▸ hlt)),
              omegaHaarCompletion_add_zero]
        · subst j
          rw [ff_o6_window_step,ff_o6_window_outside p g w v k k (TreeN.le_refl k),
              ff_o6_window_edge_same,omegaHaarCompletion_zero_add]
        · exact False.elim (TreeN.not_lt_of_le hle hgt)

theorem ff_o6_window_lower_first (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) :
    ffO6WeightedWindow p g w true k (X p g o) = Z p := by
    induction k with
    | nil => rfl
    | cons u k ih =>
        cases u
        rw [ff_o6_window_step,ih]
        unfold ffO6WindowEdge
        have hh : B p (X p g (s k)) (X p g o) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (by intro h; cases h)
        rw [show ffO6WindowMode p g true k = X p g (s k) from rfl,hh,mul_zero,
            omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem ff_o6_window_zero (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k : TreeN) :
    ffO6WeightedWindow p g w v k (Z p) = Z p := by
    induction k with
    | nil => rfl
    | cons u k ih =>
        cases u
        rw [ff_o6_window_step,ih]
        unfold ffO6WindowEdge
        rw [omegaHaarCompletion_pair_zero_right,mul_zero,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_add_zero]


private theorem ff_o6_window_scale_sub (p : N) (x : H p) (a b : F) :
    D p (S p a x) (S p b x) = S p (a+-b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

private theorem ff_o6_window_sub_zero (p : N) (x : H p) :
    D p x (Z p) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

private theorem ff_o6_window_zero_sub (p : N) (x : H p) (c : F) :
    D p (Z p) (S p c x) = S p (-c) x := by
    rw [← omegaHaarCompletion_scale_zero p x,ff_o6_window_scale_sub,zero_add]

def ffO6WeightedWindowBracket (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (x : H p) : H p :=
    D p (ffO6WeightedWindow p g w true k (ffO6WeightedWindow p g w false k x))
        (ffO6WeightedWindow p g w false k (ffO6WeightedWindow p g w true k x))

theorem ff_o6_window_bracket_interior (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (k j : TreeN) (hj : TreeN.PathLT j k) :
    ffO6WeightedWindowBracket p g (ffO6LadderWeight r) k (X p g j) = S p r (X p g j) := by
    let w := ffO6LadderWeight r
    have hg := ff_o6_canonical_sqrt_gains r hr
    change ffO6WeightedWindowBracket p g w k (X p g j) = _
    have h1 (i : TreeN) (hi : TreeN.PathLT i k) :
        ffO6WeightedWindow p g w false k (X p g i) = S p (w i) (X p g (s i)) :=
        ff_o6_window_inside p g w false k i hi
    have h2 (i : TreeN) (hi : TreeN.PathLT i k) :
        ffO6WeightedWindow p g w true k (X p g (s i)) = S p (w i) (X p g i) :=
        ff_o6_window_inside p g w true k i hi
    unfold ffO6WeightedWindowBracket
    rw [h1 j hj,ff_o6_weighted_window_scale,h2 j hj,omegaHaarCompletion_scale_mul]
    cases j with
    | nil =>
        change D p (S p (w o*w o) (X p g o))
            (ffO6WeightedWindow p g w false k (ffO6WeightedWindow p g w true k (X p g o))) = _
        rw [ff_o6_window_lower_first,ff_o6_window_zero,ff_o6_window_sub_zero,hg.1]
        rfl
    | cons t i =>
        cases t
        have hji : TreeN.PathLT (s i) k := hj
        have hi := TreeN.lt_trans (TreeN.lt_succ_self i) hji
        change D p (S p (w (s i)*w (s i)) (X p g (s i)))
            (ffO6WeightedWindow p g w false k (ffO6WeightedWindow p g w true k (X p g (s i)))) = _
        rw [h2 i hi,ff_o6_weighted_window_scale,h1 i hi,omegaHaarCompletion_scale_mul,
            ff_o6_window_scale_sub,hg.2 i]
        rfl

theorem ff_o6_window_bracket_edge (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (j : TreeN) :
    ffO6WeightedWindowBracket p g (ffO6LadderWeight r) (s j) (X p g (s j)) =
        S p (-(ffO6LadderCount (s j)*r)) (X p g (s j)) := by
    let w := ffO6LadderWeight r
    change ffO6WeightedWindowBracket p g w (s j) (X p g (s j)) = _
    have ha : ffO6WeightedWindow p g w false (s j) (X p g (s j)) = Z p :=
        ff_o6_window_outside p g w false (s j) (s j) (TreeN.le_refl _)
    have hd : ffO6WeightedWindow p g w true (s j) (X p g (s j)) = S p (w j) (X p g j) :=
        ff_o6_window_inside p g w true (s j) j (TreeN.lt_succ_self _)
    have hu : ffO6WeightedWindow p g w false (s j) (X p g j) = S p (w j) (X p g (s j)) :=
        ff_o6_window_inside p g w false (s j) j (TreeN.lt_succ_self _)
    unfold ffO6WeightedWindowBracket
    rw [ha,ff_o6_window_zero,hd,ff_o6_weighted_window_scale,hu,omegaHaarCompletion_scale_mul,
        ff_o6_window_zero_sub,ff_o6_ladder_weight_squares r hr]

theorem ff_o6_window_bracket_exterior (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k j : TreeN) (h : TreeN.PathLT k j) :
    ffO6WeightedWindowBracket p g w k (X p g j) = Z p := by
    cases j with
    | nil => exact False.elim (TreeN.not_lt_zero _ h)
    | cons t i =>
        cases t
        have h' : TreeN.PathLT k (s i) := h
        have hu : ffO6WeightedWindow p g w false k (X p g (s i)) = Z p :=
            ff_o6_window_outside p g w false k (s i) (TreeN.le_of_lt h')
        have hd : ffO6WeightedWindow p g w true k (X p g (s i)) = Z p :=
            ff_o6_window_outside p g w true k i (TreeN.le_of_lt_succ h')
        change ffO6WeightedWindowBracket p g w k (X p g (s i)) = Z p
        unfold ffO6WeightedWindowBracket
        rw [hu,hd,ff_o6_window_zero,ff_o6_window_zero]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

private theorem ff_o6_window_add_middle (a b c d : F) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
    rw [add_assoc,add_assoc,← add_assoc b c d,add_comm b c,add_assoc c b d]

private theorem ff_o6_window_sum_swap (p : N) (a b c d : H p) :
    A p (A p a b) (A p c d) = A p (A p a c) (A p b d) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right]
    exact ff_o6_window_add_middle _ _ _ _

theorem ff_o6_weighted_window_add (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k : TreeN) (x y : H p) :
    ffO6WeightedWindow p g w v k (A p x y) =
      A p (ffO6WeightedWindow p g w v k x) (ffO6WeightedWindow p g w v k y) := by
    induction k with
    | nil =>
        change Z p = A p (Z p) (Z p)
        rw [omegaHaarCompletion_add_zero]
    | cons h k ih =>
        cases h
        rw [ff_o6_window_step,ff_o6_window_step,ff_o6_window_step,ih]
        unfold ffO6WindowEdge
        rw [omegaHaarCompletion_pair_add_right,left_distrib,omegaHaarCompletion_scale_add_scalar]
        exact ff_o6_window_sum_swap p _ _ _ _

private theorem ff_o6_window_difference_add (p : N) (a b c d : H p) :
    D p (A p a b) (A p c d) = A p (D p a c) (D p b d) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        neg_add]
    exact ff_o6_window_add_middle _ _ _ _

private theorem ff_o6_window_difference_scale (p : N) (a b : H p) (c : F) :
    D p (S p c a) (S p c b) = S p c (D p a b) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]

private theorem ff_o6_window_bracket_zero (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) :
    ffO6WeightedWindowBracket p g w k (Z p) = Z p := by
    unfold ffO6WeightedWindowBracket
    simp only [ff_o6_window_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_o6_window_bracket_add (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (x y : H p) :
    ffO6WeightedWindowBracket p g w k (A p x y) =
        A p (ffO6WeightedWindowBracket p g w k x) (ffO6WeightedWindowBracket p g w k y) := by
    unfold ffO6WeightedWindowBracket
    simp only [ff_o6_weighted_window_add,ff_o6_window_difference_add]

theorem ff_o6_window_bracket_scale (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (c : F) (x : H p) :
    ffO6WeightedWindowBracket p g w k (S p c x) =
        S p c (ffO6WeightedWindowBracket p g w k x) := by
    unfold ffO6WeightedWindowBracket
    simp only [ff_o6_weighted_window_scale,ff_o6_window_difference_scale]

inductive FFO6WindowCore (p : N) (g : FFLateralSite) (k : TreeN) : H p → Prop
    | zero : FFO6WindowCore p g k (Z p)
    | mode (j : TreeN) : TreeN.PathLT j k → FFO6WindowCore p g k (X p g j)
    | scale (c : F) {x : H p} : FFO6WindowCore p g k x → FFO6WindowCore p g k (S p c x)
    | add {x y : H p} : FFO6WindowCore p g k x → FFO6WindowCore p g k y → FFO6WindowCore p g k (A p x y)

theorem ff_o6_window_bracket_stabilizes (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (k l : TreeN) (hkl : TreeN.PathLE k l) (x : H p) (hx : FFO6WindowCore p g k x) :
    ffO6WeightedWindowBracket p g (ffO6LadderWeight r) l x = S p r x := by
    induction hx with
    | zero => rw [ff_o6_window_bracket_zero,omegaHaarCompletion_scale_zeroVector]
    | mode j hj => exact ff_o6_window_bracket_interior p g r hr l j (TreeN.lt_of_lt_of_le hj hkl)
    | scale c hx ih =>
        rw [ff_o6_window_bracket_scale,ih,omegaHaarCompletion_scale_mul,
            omegaHaarCompletion_scale_mul,mul_comm c r]
    | add hx hy ix iy => rw [ff_o6_window_bracket_add,ix,iy,omegaHaarCompletion_scale_add]

theorem ff_o6_window_edge_scalar_error (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (j : TreeN) :
    B p (X p g (s j))
        (D p (ffO6WeightedWindowBracket p g (ffO6LadderWeight r) (s j) (X p g (s j)))
             (S p r (X p g (s j)))) =
        -(ffO6LadderCount (s j)*r)+-r := by
    rw [ff_o6_window_bracket_edge p g r hr,ff_o6_window_scale_sub,
        omegaHaarCompletion_pair_scale_right,ff_o6_lateral_unit,mul_one]

def ffO6WindowDiagonal (p : N) (g : FFLateralSite) (w : TreeN → F) (v : Bool) :
    TreeN → H p → H p
  | [], _ => Z p
  | _ :: k, x => A p (ffO6WindowDiagonal p g w v k x)
      (S p (w k * B p (ffO6WindowMode p g v k) x) (ffO6WindowMode p g v k))

private theorem ff_o6_lateral_ladder_add (p : N) (g : FFLateralSite) (v : Bool) (x y : H p) :
    ffO6LateralLadder p g v (A p x y) = A p (ffO6LateralLadder p g v x) (ffO6LateralLadder p g v y) := by
    unfold ffO6LateralLadder
    simp only [omegaHaarCompletion_reminimize_add,ff_lateral_limit_add]

private theorem ff_o6_lateral_ladder_scale (p : N) (g : FFLateralSite) (v : Bool) (c : F) (x : H p) :
    ffO6LateralLadder p g v (S p c x) = S p c (ffO6LateralLadder p g v x) := by
    unfold ffO6LateralLadder
    simp only [omegaHaarCompletion_reminimize_scale,ff_lateral_limit_scale]

private theorem ff_o6_lateral_ladder_step_mode (p : N) (g : FFLateralSite) (v : Bool) (j : TreeN) :
    ffO6LateralLadder p g v (ffO6WindowMode p g v j) = ffO6WindowMode p g (!v) j := by
    cases v
    · exact ff_o6_lateral_ladder_raise p g j
    · exact ff_o6_lateral_ladder_lower p g j

theorem ff_o6_weighted_window_factors (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k : TreeN) (x : H p) :
    ffO6WeightedWindow p g w v k x = ffO6LateralLadder p g v (ffO6WindowDiagonal p g w v k x) := by
    induction k with
    | nil =>
        change Z p = ffO6LateralLadder p g v (Z p)
        rw [ff_o6_lateral_ladder_zero]
    | cons h k ih =>
        cases h
        rw [ff_o6_window_step,ih]
        change A p _ (ffO6WindowEdge p g w v k x) =
          ffO6LateralLadder p g v (A p (ffO6WindowDiagonal p g w v k x)
            (S p (w k * B p (ffO6WindowMode p g v k) x) (ffO6WindowMode p g v k)))
        rw [ff_o6_lateral_ladder_add,ff_o6_lateral_ladder_scale,ff_o6_lateral_ladder_step_mode]
        rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_weighted_window_adjoint
#print axioms LocalStar.Rootless.ff_o6_weighted_window_scale
#print axioms LocalStar.Rootless.ff_o6_window_outside
#print axioms LocalStar.Rootless.ff_o6_window_inside
#print axioms LocalStar.Rootless.ff_o6_window_lower_first
#print axioms LocalStar.Rootless.ff_o6_window_zero
#print axioms LocalStar.Rootless.ff_o6_window_bracket_interior
#print axioms LocalStar.Rootless.ff_o6_window_bracket_edge
#print axioms LocalStar.Rootless.ff_o6_window_bracket_exterior

#print axioms LocalStar.Rootless.ff_o6_weighted_window_add
#print axioms LocalStar.Rootless.ff_o6_window_bracket_add
#print axioms LocalStar.Rootless.ff_o6_window_bracket_scale
#print axioms LocalStar.Rootless.ff_o6_window_bracket_stabilizes
#print axioms LocalStar.Rootless.ff_o6_window_edge_scalar_error

#print axioms LocalStar.Rootless.ff_o6_weighted_window_factors
