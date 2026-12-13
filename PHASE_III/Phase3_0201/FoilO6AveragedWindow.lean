import Phase3_0201.FoilO6WindowReadout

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
local notation "X" => ffLateralOut
local notation "K" => ffO6WeightedWindowBracket
local notation "J" => ffO6WindowDiagonal
local notation "C" => FFO6WindowCore
local notation "count" => ffO6LadderCount
local notation "weight" => ffO6LadderWeight

def ffO6WindowSum (p : N) (g : FFLateralSite) (r : F) (x : H p) : TreeN → H p
  | [] => Z p
  | _ :: m => A p (ffO6WindowSum p g r x m) (K p g (weight r) (s m) x)

def ffO6WindowSumGain (r : F) (m j : TreeN) : F :=
    (count m + -(count j+count j))*r

private theorem ff_o6_window_sum_step (p : N) (g : FFLateralSite) (r : F) (x : H p) (m : TreeN) :
    ffO6WindowSum p g r x (UnitChild.only :: m) =
        A p (ffO6WindowSum p g r x m) (K p g (weight r) (s m) x) := rfl

private theorem ff_o6_avg_count_succ (m : TreeN) : count (s m) = 𝟙+count m := by
    change ofQ ((𝟙 : QStar)+natCast m) = _
    rw [ofQ_add,ofQ_one]
    rfl

private theorem ff_o6_avg_count_zero : count o = 𝟘 := by
    change ofQ (𝟘 : QStar) = 𝟘
    rw [ofQ_zero]

private theorem ff_o6_avg_gain_edge (r : F) (m : TreeN) :
    ffO6WindowSumGain r m m = -(count m*r) := by
    unfold ffO6WindowSumGain
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add,neg_mul]

private theorem ff_o6_avg_gain_step (r : F) (m j : TreeN) :
    ffO6WindowSumGain r (s m) j = ffO6WindowSumGain r m j+r := by
    unfold ffO6WindowSumGain
    rw [ff_o6_avg_count_succ,add_assoc,right_distrib,one_mul,add_comm r]

theorem ff_o6_window_sum_read_exterior (p : N) (g : FFLateralSite) (r : F)
    (m j : TreeN) (hj : TreeN.PathLT m j) (x : H p) :
    B p (X p g j) (ffO6WindowSum p g r x m) = 𝟘 := by
    induction m with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h m ih =>
        cases h
        have h' : TreeN.PathLT (s m) j := hj
        have hh := TreeN.lt_trans (TreeN.lt_succ_self m) h'
        rw [ff_o6_window_sum_step,omegaHaarCompletion_pair_add_right,ih hh,
            ff_o6_window_read_exterior p g (weight r) _ _ h',add_zero]

theorem ff_o6_window_sum_read_edge (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (x : H p) :
    B p (X p g m) (ffO6WindowSum p g r x m) = -(count m*r)*B p (X p g m) x := by
    cases m with
    | nil =>
        change B p (X p g o) (Z p) = -(count o*r)*B p (X p g o) x
        rw [omegaHaarCompletion_pair_zero_right,ff_o6_avg_count_zero,zero_mul,neg_zero,zero_mul]
    | cons h m =>
        cases h
        change B p (X p g (s m)) (ffO6WindowSum p g r x (UnitChild.only :: m)) =
            -(count (s m)*r)*B p (X p g (s m)) x
        rw [ff_o6_window_sum_step,omegaHaarCompletion_pair_add_right,
            ff_o6_window_sum_read_exterior p g r m (s m) (TreeN.lt_succ_self m),
            ff_o6_window_read_edge p g r hr m,zero_add]

theorem ff_o6_window_sum_read_inside (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hj : TreeN.PathLE j m) (x : H p) :
    B p (X p g j) (ffO6WindowSum p g r x m) = ffO6WindowSumGain r m j*B p (X p g j) x := by
    induction m with
    | nil =>
        have he : j = o := TreeN.le_antisymm hj (TreeN.zero_le j)
        subst j
        change B p (X p g o) (ffO6WindowSum p g r x o) = ffO6WindowSumGain r o o*B p (X p g o) x
        rw [ff_o6_avg_gain_edge]
        exact ff_o6_window_sum_read_edge p g r hr o x
    | cons h m ih =>
        cases h
        have h' : TreeN.PathLE j (s m) := hj
        change B p (X p g j) (ffO6WindowSum p g r x (UnitChild.only :: m)) =
            ffO6WindowSumGain r (s m) j * B p (X p g j) x
        rcases TreeN.lt_or_eq_or_gt j (s m) with hlt | he | hgt
        · rw [ff_o6_window_sum_step,omegaHaarCompletion_pair_add_right,ih (TreeN.le_of_lt_succ hlt),
              ff_o6_window_read_interior p g r hr _ _ hlt,ff_o6_avg_gain_step,right_distrib]
        · subst j
          rw [ff_o6_avg_gain_edge]
          exact ff_o6_window_sum_read_edge p g r hr (s m) x
        · exact False.elim (TreeN.not_lt_of_le h' hgt)

private theorem ff_o6_avg_core_mono (p : N) (g : FFLateralSite) (k l : TreeN) (h : TreeN.PathLE k l)
    (x : H p) (hx : C p g k x) : C p g l x := by
    induction hx with
    | zero => exact FFO6WindowCore.zero
    | mode j hj => exact FFO6WindowCore.mode j (TreeN.lt_of_lt_of_le hj h)
    | scale c hx ih => exact FFO6WindowCore.scale c ih
    | add hx hy ix iy => exact FFO6WindowCore.add ix iy

private theorem ff_o6_avg_difference_as_add (p : N) (x y : H p) :
    omegaHaarCompletion_difference p x y = A p x (S p (-𝟙) y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

private theorem ff_o6_avg_bracket_range (p : N) (g : FFLateralSite) (w : TreeN → F) (m : TreeN) (x : H p) :
    C p g (s m) (K p g w m x) := by
    unfold ffO6WeightedWindowBracket
    rw [ff_o6_avg_difference_as_add]
    exact FFO6WindowCore.add (ff_o6_weighted_window_range p g w true m _)
        (FFO6WindowCore.scale _ (ff_o6_weighted_window_range p g w false m _))

theorem ff_o6_window_sum_range (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : H p) :
    C p g (s m) (ffO6WindowSum p g r x m) := by
    induction m with
    | nil => exact FFO6WindowCore.zero
    | cons h m ih =>
        cases h
        change C p g (s (s m)) (A p (ffO6WindowSum p g r x m) (K p g (weight r) (s m) x))
        exact FFO6WindowCore.add
          (ff_o6_avg_core_mono p g (s m) (s (s m)) (TreeN.le_of_lt (TreeN.lt_succ_self _)) _ ih)
          (ff_o6_avg_bracket_range p g _ (s m) x)

private theorem ff_o6_avg_diagonal_range (p : N) (g : FFLateralSite) (w : TreeN → F) (k : TreeN) (x : H p) :
    C p g k (J p g w false k x) := by
    induction k with
    | nil => exact FFO6WindowCore.zero
    | cons h k ih =>
        cases h
        change C p g (s k) (A p (J p g w false k x) (S p (w k*B p (X p g k) x) (X p g k)))
        exact FFO6WindowCore.add (ff_o6_avg_core_mono p g k (s k)
             (TreeN.le_of_lt (TreeN.lt_succ_self _)) _ ih)
            (FFO6WindowCore.scale _ (FFO6WindowCore.mode k (TreeN.lt_succ_self _)))

theorem ff_o6_window_sum_exact_mask (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (x : H p) :
    ffO6WindowSum p g r x m = J p g (ffO6WindowSumGain r m) false (s m) x := by
    apply ff_o6_core_ext p g (s m)
    · exact ff_o6_window_sum_range p g r m x
    · exact ff_o6_avg_diagonal_range p g _ _ _
    · intro j hj
      rw [ff_o6_window_sum_read_inside p g r hr m j (TreeN.le_of_lt_succ hj),
          ff_o6_diagonal_read_inside p g _ _ _ hj]

def ffO6WindowReciprocal (m : TreeN) : F := ofQ (inv (natCast m : QStar))

def ffO6WindowMean (p : N) (g : FFLateralSite) (r : F) (m : TreeN) (x : H p) : H p :=
    S p (ffO6WindowReciprocal m) (ffO6WindowSum p g r x m)

theorem ff_o6_window_reciprocal_count (m : TreeN) (hm : TreeN.PathLT o m) :
    ffO6WindowReciprocal m * count m = 𝟙 := by
    unfold ffO6WindowReciprocal ffO6LadderCount
    rw [← ofQ_mul, inv_mul_cancel' (natCast_ne_zero_of_pos hm),ofQ_one]

theorem ff_o6_window_mean_read_inside (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m j : TreeN) (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) (x : H p) :
    B p (X p g j) (ffO6WindowMean p g r m x) =
        (r + -(ffO6WindowReciprocal m*(count j+count j)*r))*B p (X p g j) x := by
    unfold ffO6WindowMean
    rw [omegaHaarCompletion_pair_scale_right,ff_o6_window_sum_read_inside p g r hr m j hj]
    unfold ffO6WindowSumGain
    rw [← mul_assoc,← mul_assoc,left_distrib,mul_neg,ff_o6_window_reciprocal_count m hm,
        right_distrib,one_mul,neg_mul]

theorem ff_o6_window_mean_read_edge (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 ≤ r)
    (m : TreeN) (hm : TreeN.PathLT o m) (x : H p) :
    B p (X p g m) (ffO6WindowMean p g r m x) = -r * B p (X p g m) x := by
    unfold ffO6WindowMean
    rw [omegaHaarCompletion_pair_scale_right,ff_o6_window_sum_read_edge p g r hr m,
        ← mul_assoc,mul_neg,← mul_assoc,ff_o6_window_reciprocal_count m hm,one_mul]

theorem ff_o6_window_mean_read_exterior (p : N) (g : FFLateralSite) (r : F)
    (m j : TreeN) (hj : TreeN.PathLT m j) (x : H p) :
    B p (X p g j) (ffO6WindowMean p g r m x) = 𝟘 := by
    unfold ffO6WindowMean
    rw [omegaHaarCompletion_pair_scale_right,ff_o6_window_sum_read_exterior p g r m j hj,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o6_window_sum_read_exterior
#print axioms LocalStar.Rootless.ff_o6_window_sum_read_edge
#print axioms LocalStar.Rootless.ff_o6_window_sum_read_inside
#print axioms LocalStar.Rootless.ff_o6_window_sum_range
#print axioms LocalStar.Rootless.ff_o6_window_sum_exact_mask

#print axioms LocalStar.Rootless.ff_o6_window_reciprocal_count
#print axioms LocalStar.Rootless.ff_o6_window_mean_read_inside
#print axioms LocalStar.Rootless.ff_o6_window_mean_read_edge
#print axioms LocalStar.Rootless.ff_o6_window_mean_read_exterior
