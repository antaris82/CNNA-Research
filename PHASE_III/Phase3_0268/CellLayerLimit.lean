import Phase3_0264.OmegaCellTreeN

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
namespace CNNA.CellLayerLimit

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "I" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarNamedEnergyCauchy
local notation "N" => OmegaNode TreeN.zero
local notation "J" => omegaHaarNamedEnergy_class
local notation "D" => r73HaarSqDist
local notation "X" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

variable (p : N) (c : Site)
local notation "g" => c.g.first
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem radius_le_address (j : TreeZ) : rad j ≤ₚ address j := by
    rcases signed_radius j with h|h
    · rw [h,address_nonneg,TreeZ.absN_ofN]
      exact p3g_le_twice _
    · generalize hr : rad j = k at h ⊢
      cases k with
      | nil =>
        exact TreeN.zero_le _
      | cons hd n =>
        cases hd
        rw [h]
        change s n ≤ₚ address (-TreeZ.ofN (s n))
        rw [address_negative]
        exact succ_le_succ (p3g_le_twice _)

def offset (b : Bool) : TreeZ := if b then -𝟙 else 𝟘

theorem radius_offset (b : Bool) (j : TreeZ) : rad j ≤ₚ s (rad (j+offset b)) := by
    cases b
    · change rad j ≤ₚ s (rad (j+𝟘))
      rw [add_zero]
      exact TreeN.le_succ _
    · exact radius_from_prev j

def tail (l : TreeN) (x : H p) : H p :=
    ffWindowTail p c.g.first.node c.g.first.arity c.k c.l l x

theorem tail_right_fixed (l : TreeN) (j : TreeZ) (h : l ≤ₚ address j) :
    tail p c l (right p c j) = right p c j := by
    let a := ffTailArm c.g.first.node c.g.first.arity c.k l
    let e := ffTailArm c.g.first.node c.g.first.arity c.l l
    have ha : P p a (right p c j) = right p c j :=
        ff_window_front_contains p c.g.first.node c.g.first.arity c.k l (address j) h
    have he := omegaHaarCompletion_reminimize_disjoint_zero p e a (right p c j)
        (ff_tail_arms_disjoint c.g.first.node c.g.first.arity c.g.first.arity c.l c.k (Ne.symm c.sep) l l)
    rw [ha] at he
    unfold tail ffWindowTail p3dsLayerSum
    change omegaHaarCompletion_add p (P p a (right p c j))
        (omegaHaarCompletion_add p (P p e (right p c j)) (omegaHaarCompletion_zero p)) = _
    rw [ha,he,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem tail_left_fixed (l : TreeN) (j : TreeZ) (h : l ≤ₚ address j) :
    tail p c l (left p c j) = left p c j := by
    let a := ffTailArm c.g.first.node c.g.first.arity c.k l
    let e := ffTailArm c.g.first.node c.g.first.arity c.l l
    have he : P p e (left p c j) = left p c j :=
        ff_window_front_contains p c.g.first.node c.g.first.arity c.l l (address j) h
    have ha := omegaHaarCompletion_reminimize_disjoint_zero p a e (left p c j)
        (ff_tail_arms_disjoint c.g.first.node c.g.first.arity c.g.first.arity c.k c.l c.sep l l)
    rw [he] at ha
    unfold tail ffWindowTail p3dsLayerSum
    change omegaHaarCompletion_add p (P p a (left p c j))
        (omegaHaarCompletion_add p (P p e (left p c j)) (omegaHaarCompletion_zero p)) = _
    rw [ha,he,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem strip_blank (l : TreeN) (x : H p) (b : Bool) (j : TreeZ) (h : l <ₚ rad j) :
    probe p c (offset b) (X p x (tail p c l x)) j = (𝟘,𝟘) := by
    have hr := tail_right_fixed p c l j
        (TreeN.le_trans (TreeN.le_of_lt h) (radius_le_address j))
    have hl := tail_left_fixed p c l (j+offset b)
        (TreeN.le_trans (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le h (radius_offset b j))) (radius_le_address _))
    have hh : ∀ y, tail p c l y = y →
        B p (X p x (tail p c l x)) y = 𝟘 := by
        intro y hy
        rw [omegaHaarCompletion_pair_difference_left]
        change B p x y + -B p (p3dsLayerSum p _ x) y = _
        rw [p3ds_layer_selfAdjoint]
        change B p x y + -B p x (tail p c l y) = _
        rw [hy,add_neg_cancel]
    exact Prod.ext (hh _ hr) (hh _ hl)

theorem layer_append (d : TreeZ) (z : C) (L M : List TreeZ) (x : H p) :
    layer p c d z (L++M) x = layer p c d z L (layer p c d z M x) := by
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.cons_append,layer,layer,ih]

theorem gate_blank (d : TreeZ) (z : C) (j : TreeZ) (x : H p)
    (h : probe p c d x j = (𝟘,𝟘)) : gate p c d z j x = x :=
    r174AmbientRotation_fixed_of_orthogonal p _ _ _ z (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem window_succ_blank (d : TreeZ) (z : C) (hz : G z) (n : TreeN) (x : H p)
    (h : ∀ j, n <ₚ rad j → probe p c d x j = (𝟘,𝟘)) :
    layer p c d z (window (s n)) x = layer p c d z (window n) x := by
    change gate p c d z (TreeZ.ofN (s n))
        (layer p c d z (window n ++ [-TreeZ.ofN (s n)]) x) = _
    rw [layer_append]
    change gate p c d z (TreeZ.ofN (s n))
        (layer p c d z (window n) (gate p c d z (-TreeZ.ofN (s n)) x)) = _
    rw [gate_blank p c d z _ x (h _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact TreeN.lt_succ_self _))]
    apply gate_blank
    rw [layer_off p c d z hz _ _ _ (by
        intro he; have hh := mem_window.mp he
        rw [TreeZ.absN_ofN] at hh
        exact TreeN.not_lt_of_le hh (TreeN.lt_succ_self _))]
    exact h _ (by rw [TreeZ.absN_ofN]; exact TreeN.lt_succ_self _)

theorem window_agree (d : TreeZ) (z : C) (hz : G z) (l m : TreeN) (hm : l ≤ₚ m) (x : H p)
    (h : ∀ j, l <ₚ rad j → probe p c d x j = (𝟘,𝟘)) :
    layer p c d z (window m) x = layer p c d z (window l) x := by
    induction m with
    | nil =>
      rw [TreeN.le_antisymm hm (TreeN.zero_le l)]
    | cons hd n ih =>
      cases hd
      rcases TreeN.eq_or_lt_of_le hm with e|e
      · rw [e]
      · have hl := TreeN.le_of_lt_succ e
        change layer p c d z (window (s n)) x = _
        rw [window_succ_blank p c d z hz n x (fun j hj => h j (TreeN.lt_of_le_of_lt hl hj))]
        exact ih hl

theorem layer_distance (d : TreeZ) (z : C) (hz : G z) (w : TreeN) (x y : H p) :
    D p (layer p c d z (window w) x) (layer p c d z (window w) y) = D p x y := by
    simp only [r73HaarSqDist,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        layer_pair p c d z hz]

theorem layer_error (b : Bool) (z : C) (hz : G z) (l m : TreeN) (hm : l ≤ₚ m) (x : H p) :
    D p (layer p c (offset b) z (window l) x) (layer p c (offset b) z (window m) x) ≤
        omegaRealTwo * E p (tail p c l x) + omegaRealTwo * E p (tail p c l x) := by
    let y := X p x (tail p c l x)
    have he := window_agree p c (offset b) z hz l m hm y (strip_blank p c l x b)
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (layer p c (offset b) z (window l) y) _)
    rw [layer_distance p c (offset b) z hz l,← he,layer_distance p c (offset b) z hz m,p3g_sqdist_symm p y x]
    have hd : D p x y = E p (tail p c l x) := by
        unfold r73HaarSqDist
        apply congrArg (E p)
        apply omegaHaarCompletion_pair_ext p
        intro v
        unfold y
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
        rw [← add_assoc,add_neg_cancel,zero_add]
    rw [hd]
    exact TreeR.le_refl _

end CNNA.CellLayerLimit
