import Phase3_0201.FoilO6WeightedWindow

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
local notation "W" => ffO6WeightedWindow
local notation "K" => ffO6WeightedWindowBracket
local notation "J" => ffO6WindowDiagonal
local notation "C" => FFO6WindowCore
local notation "count" => ffO6LadderCount
local notation "weight" => ffO6LadderWeight

private theorem ff_o6_window_swap_adjoint (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (x y : H p) :
    B p (W p g w true k x) y = B p x (W p g w false k y) := by
    rw [omegaHaarCompletion_pair_comm p (W p g w true k x) y,
        ← ff_o6_weighted_window_adjoint,omegaHaarCompletion_pair_comm p (W p g w false k y) x]

theorem ff_o6_window_bracket_symmetric (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k : TreeN) (x y : H p) :
    B p (K p g w k x) y = B p x (K p g w k y) := by
    unfold ffO6WeightedWindowBracket
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        ff_o6_window_swap_adjoint,ff_o6_weighted_window_adjoint,
        ff_o6_weighted_window_adjoint,ff_o6_window_swap_adjoint]

theorem ff_o6_window_read_interior (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (k j : TreeN) (hj : TreeN.PathLT j k) (x : H p) :
    B p (X p g j) (K p g (weight r) k x) = r * B p (X p g j) x := by
    rw [← ff_o6_window_bracket_symmetric,ff_o6_window_bracket_interior p g r hr k j hj,
        omegaHaarCompletion_pair_scale_left]

theorem ff_o6_window_read_edge (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (k : TreeN) (x : H p) :
    B p (X p g (s k)) (K p g (weight r) (s k) x) =
        -(count (s k)*r)*B p (X p g (s k)) x := by
    rw [← ff_o6_window_bracket_symmetric,ff_o6_window_bracket_edge p g r hr k,
        omegaHaarCompletion_pair_scale_left]

theorem ff_o6_window_read_exterior (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k j : TreeN) (hj : TreeN.PathLT k j) (x : H p) :
    B p (X p g j) (K p g w k x) = 𝟘 := by
    rw [← ff_o6_window_bracket_symmetric,ff_o6_window_bracket_exterior p g w k j hj,
        omegaHaarCompletion_pair_zero_left]

private theorem ff_o6_core_mono (p : N) (g : FFLateralSite) (k l : TreeN) (h : TreeN.PathLE k l)
    (x : H p) (hx : C p g k x) : C p g l x := by
    induction hx with
    | zero => exact FFO6WindowCore.zero
    | mode j hj => exact FFO6WindowCore.mode j (TreeN.lt_of_lt_of_le hj h)
    | scale c hx ih => exact FFO6WindowCore.scale c ih
    | add hx hy ix iy => exact FFO6WindowCore.add ix iy

private theorem ff_o6_core_pair_zero (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p)
    (hx : C p g k x) (h : ∀ j, TreeN.PathLT j k → B p (X p g j) y = 𝟘) :
    B p x y = 𝟘 := by
    induction hx with
    | zero => exact omegaHaarCompletion_pair_zero_left p y
    | mode j hj => exact h j hj
    | scale c hx ih => rw [omegaHaarCompletion_pair_scale_left,ih,mul_zero]
    | add hx hy ix iy => rw [omegaHaarCompletion_pair_add_left,ix,iy,add_zero]

theorem ff_o6_core_ext (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p)
    (hx : C p g k x) (hy : C p g k y)
    (h : ∀ j, TreeN.PathLT j k → B p (X p g j) x = B p (X p g j) y) : x = y := by
    have hz (j : TreeN) (hj : TreeN.PathLT j k) : B p (X p g j) (D p x y) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_right,h j hj,add_neg_cancel]
    have h1 := ff_o6_core_pair_zero p g k x (D p x y) hx hz
    have h2 := ff_o6_core_pair_zero p g k y (D p x y) hy hz
    have h3 : B p (D p x y) (D p x y) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_left,h1,h2,neg_zero,add_zero]
    have h4 := (omegaHaarCompletion_pair_definite p (D p x y)).mp h3
    exact (omegaHaarCompletion_difference_zero_iff p x y).mp h4

theorem ff_o6_weighted_window_range (p : N) (g : FFLateralSite) (w : TreeN → F)
    (v : Bool) (k : TreeN) (x : H p) :
    C p g (s k) (W p g w v k x) := by
    induction k with
    | nil =>
        change C p g (s o) (Z p)
        exact FFO6WindowCore.zero
    | cons h k ih =>
        cases h
        change C p g (s (s k)) (A p (W p g w v k x) (ffO6WindowEdge p g w v k x))
        apply FFO6WindowCore.add
        · exact ff_o6_core_mono p g (s k) (s (s k))
              (TreeN.le_of_lt (TreeN.lt_succ_self _)) _ ih
        · unfold ffO6WindowEdge
          apply FFO6WindowCore.scale
          cases v
          · exact FFO6WindowCore.mode (s k) (TreeN.lt_succ_self _)
          · exact FFO6WindowCore.mode k (TreeN.lt_trans (TreeN.lt_succ_self k) (TreeN.lt_succ_self _))

private theorem ff_o6_diagonal_range (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) (x : H p) :
    C p g k (J p g w false k x) := by
    induction k with
    | nil => exact FFO6WindowCore.zero
    | cons h k ih =>
        cases h
        change C p g (s k) (A p (J p g w false k x) (S p (w k*B p (X p g k) x) (X p g k)))
        exact FFO6WindowCore.add (ff_o6_core_mono p g k (s k) (TreeN.le_of_lt (TreeN.lt_succ_self _)) _ ih)
            (FFO6WindowCore.scale _ (FFO6WindowCore.mode k (TreeN.lt_succ_self _)))

private theorem ff_o6_difference_as_add (p : N) (x y : H p) :
    D p x y = A p x (S p (-𝟙) y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

private theorem ff_o6_window_bracket_range (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) (x : H p) :
    C p g (s k) (K p g w k x) := by
    unfold ffO6WeightedWindowBracket
    rw [ff_o6_difference_as_add]
    exact FFO6WindowCore.add (ff_o6_weighted_window_range p g w true k _)
        (FFO6WindowCore.scale _ (ff_o6_weighted_window_range p g w false k _))

private theorem ff_o6_read_mode_distinct (p : N) (g : FFLateralSite) (j k : TreeN) (h : j ≠ k) :
    B p (X p g j) (X p g k) = 𝟘 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).2 j k h

private theorem ff_o6_diagonal_step (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) (x : H p) :
    J p g w false (UnitChild.only :: k) x =
      A p (J p g w false k x) (S p (w k*B p (X p g k) x) (X p g k)) := rfl

theorem ff_o6_diagonal_read_outside (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k j : TreeN) (hj : TreeN.PathLE k j) (x : H p) :
    B p (X p g j) (J p g w false k x) = 𝟘 := by
    induction k with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h k ih =>
        cases h
        have h' : TreeN.PathLE (s k) j := hj
        have hh := TreeN.lt_of_succ_le h'
        have hd : j ≠ k := fun he => TreeN.lt_irrefl _ (he ▸ hh)
        rw [ff_o6_diagonal_step,omegaHaarCompletion_pair_add_right,ih (TreeN.le_of_lt hh),
            omegaHaarCompletion_pair_scale_right,ff_o6_read_mode_distinct p g j k hd,mul_zero,add_zero]

theorem ff_o6_diagonal_read_inside (p : N) (g : FFLateralSite) (w : TreeN → F)
    (k j : TreeN) (hj : TreeN.PathLT j k) (x : H p) :
    B p (X p g j) (J p g w false k x) = w j*B p (X p g j) x := by
    induction k with
    | nil => exact False.elim (TreeN.not_lt_zero _ hj)
    | cons h k ih =>
        cases h
        have h' : TreeN.PathLT j (s k) := hj
        rcases TreeN.lt_or_eq_or_gt j k with hlt | he | hgt
        · have hd : j ≠ k := fun he => TreeN.lt_irrefl _ (he ▸ hlt)
          rw [ff_o6_diagonal_step,omegaHaarCompletion_pair_add_right,ih hlt,
              omegaHaarCompletion_pair_scale_right,ff_o6_read_mode_distinct p g j k hd,mul_zero,add_zero]
        · subst j
          rw [ff_o6_diagonal_step,omegaHaarCompletion_pair_add_right,
              ff_o6_diagonal_read_outside p g w k k (TreeN.le_refl k),omegaHaarCompletion_pair_scale_right,
              ff_o6_lateral_unit,mul_one,zero_add]
        · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ h') hgt)

theorem ff_o6_window_global_bracket (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (k : TreeN) (x : H p) :
    K p g (weight r) (s k) x =
      A p (J p g (fun _ => r) false (s k) x)
        (S p (-(count (s k)*r)*B p (X p g (s k)) x) (X p g (s k))) := by
    apply ff_o6_core_ext p g (s (s k))
    · exact ff_o6_window_bracket_range p g _ _ _
    · exact FFO6WindowCore.add (ff_o6_core_mono p g (s k) (s (s k)) (TreeN.le_of_lt (TreeN.lt_succ_self _)) _
          (ff_o6_diagonal_range p g _ _ _)) (FFO6WindowCore.scale _ (FFO6WindowCore.mode _ (TreeN.lt_succ_self _)))
    · intro j hj
      rcases TreeN.lt_or_eq_or_gt j (s k) with hlt | he | hgt
      · have hd : j ≠ s k := fun he => TreeN.lt_irrefl _ (he ▸ hlt)
        rw [ff_o6_window_read_interior p g r hr _ _ hlt,omegaHaarCompletion_pair_add_right,
            ff_o6_diagonal_read_inside p g _ _ _ hlt,omegaHaarCompletion_pair_scale_right,
            ff_o6_read_mode_distinct p g j (s k) hd,mul_zero,add_zero]
      · subst j
        rw [ff_o6_window_read_edge p g r hr k,omegaHaarCompletion_pair_add_right,
            ff_o6_diagonal_read_outside p g _ _ _ (TreeN.le_refl _),omegaHaarCompletion_pair_scale_right,
            ff_o6_lateral_unit,mul_one,zero_add]
      · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ hj) hgt)

def ffO6AgePrefix (p : N) (g : FFLateralSite) (k : TreeN) (x : H p) : H p :=
    J p g (fun _ => 𝟙) false k x

def ffO6AgeLine (p : N) (g : FFLateralSite) (j : TreeN) (x : H p) : H p :=
    S p (B p (X p g j) x) (X p g j)

theorem ff_o6_age_prefix_idempotent (p : N) (g : FFLateralSite) (k : TreeN) (x : H p) :
    ffO6AgePrefix p g k (ffO6AgePrefix p g k x) = ffO6AgePrefix p g k x := by
    unfold ffO6AgePrefix
    apply ff_o6_core_ext p g k
    · exact ff_o6_diagonal_range p g _ _ _
    · exact ff_o6_diagonal_range p g _ _ _
    · intro j hj
      rw [ff_o6_diagonal_read_inside p g _ _ _ hj,one_mul]

theorem ff_o6_age_prefix_residual_orthogonal (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p)
    (hy : C p g k y) :
    B p y (D p x (ffO6AgePrefix p g k x)) = 𝟘 := by
    apply ff_o6_core_pair_zero p g k _ _ hy
    intro j hj
    unfold ffO6AgePrefix
    rw [omegaHaarCompletion_pair_difference_right,ff_o6_diagonal_read_inside p g _ _ _ hj,
        one_mul,add_neg_cancel]

private theorem ff_o6_diagonal_constant_scale (p : N) (g : FFLateralSite) (k : TreeN) (r : F) (x : H p) :
    J p g (fun _ => r) false k x = S p r (ffO6AgePrefix p g k x) := by
    unfold ffO6AgePrefix
    induction k with
    | nil =>
        change Z p = S p r (Z p)
        rw [omegaHaarCompletion_scale_zeroVector]
    | cons h k ih =>
        cases h
        rw [ff_o6_diagonal_step,ff_o6_diagonal_step,ih,omegaHaarCompletion_scale_add,
            omegaHaarCompletion_scale_mul,one_mul]

theorem ff_o6_window_bracket_projection_formula (p : N) (g : FFLateralSite)
    (r : F) (hr : 𝟘 ≤ r) (k : TreeN) (x : H p) :
    K p g (weight r) (s k) x =
      D p (S p r (ffO6AgePrefix p g (s (s k)) x))
        (S p (count (s (s k))*r) (ffO6AgeLine p g (s k) x)) := by
    rw [ff_o6_window_global_bracket p g r hr k x,ff_o6_diagonal_constant_scale]
    unfold ffO6AgePrefix ffO6AgeLine
    change A p (S p r (J p g (fun _ => 𝟙) false (s k) x)) _ =
        D p (S p r (J p g (fun _ => 𝟙) false (UnitChild.only :: s k) x)) _
    rw [ff_o6_diagonal_step,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,one_mul,
        omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right]
    have hcount : count (s (s k)) = 𝟙+count (s k) := by
        change ofQ ((𝟙 : QStar)+natCast (s k)) = _
        rw [ofQ_add,ofQ_one]
        rfl
    rw [hcount,right_distrib,one_mul,right_distrib,right_distrib,neg_add,
        add_assoc (r * B p z (J p g (fun _ => 𝟙) false (s k) x)),← add_assoc (r * B p (X p g (s k)) x * B p z (X p g (s k))),add_neg_cancel,zero_add,neg_mul,neg_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_window_bracket_symmetric
#print axioms LocalStar.Rootless.ff_o6_window_read_interior
#print axioms LocalStar.Rootless.ff_o6_window_read_edge
#print axioms LocalStar.Rootless.ff_o6_window_read_exterior
#print axioms LocalStar.Rootless.ff_o6_core_ext
#print axioms LocalStar.Rootless.ff_o6_weighted_window_range
#print axioms LocalStar.Rootless.ff_o6_diagonal_read_outside
#print axioms LocalStar.Rootless.ff_o6_diagonal_read_inside
#print axioms LocalStar.Rootless.ff_o6_window_global_bracket

#print axioms LocalStar.Rootless.ff_o6_age_prefix_idempotent
#print axioms LocalStar.Rootless.ff_o6_age_prefix_residual_orthogonal
#print axioms LocalStar.Rootless.ff_o6_window_bracket_projection_formula
