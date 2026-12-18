import Phase3_0212.SiblingDarkGram
import Phase3_0212.C103Frame
import Phase3_0212.CL107Actual

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord
local notation "V" => ffMCSibV
local notation "C" => ffMCSibCut
local notation "J" k => Child (r248Arity k)
local notation "All" k => Child.enum (r248Arity k)

def ffFullMarkedLift (p : N) (k : TreeN) (L : List (J k)) : H p :=
    p3bFiniteLinearSum p L (fun i => P p (C p k i) (V p k i)) (fun _ => 𝟙)

private theorem full_lift_cons (p : N) (k : TreeN) (i : J k) (L : List (J k)) :
    ffFullMarkedLift p k (i::L) =
        A p (P p (C p k i) (V p k i)) (ffFullMarkedLift p k L) := by
    change A p (S p 𝟙 (P p (C p k i) (V p k i))) (ffFullMarkedLift p k L) = _
    rw [omegaHaarCompletion_scale_one]

theorem ff_full_marked_base_formula (p : N) (k : TreeN) (L : List (J k)) :
    P p (r249Base p k) (ffFullMarkedLift p k L) =
        S p (ofQ (ffGapAdjacent k)) (ffMCSiblingChart p k L (fun _ => 𝟙)) := by
    induction L with
    | nil =>
        change P p (r249Base p k) (Z p) = S p (ofQ (ffGapAdjacent k)) (Z p)
        rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zeroVector]
    | cons i L ih =>
        rw [full_lift_cons,omegaHaarCompletion_reminimize_add,ff_mc_sibling_compressed,
            r249_amp_selected,mul_one,ih]
        change A p (S p (ofQ (ffGapAdjacent k)) (V p k i))
            (S p (ofQ (ffGapAdjacent k)) (ffMCSiblingChart p k L (fun _ => 𝟙))) =
          S p (ofQ (ffGapAdjacent k))
            (A p (S p (ofQ (𝟙 : QStar)) (V p k i)) (ffMCSiblingChart p k L (fun _ => 𝟙)))
        rw [ofQ_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_add]

theorem ff_full_marked_base_dark (p : N) (k : TreeN) :
    P p (r249Base p k) (ffFullMarkedLift p k (All k)) = Z p := by
    rw [ff_full_marked_base_formula,c103_full_collective_zero,omegaHaarCompletion_scale_zeroVector]

private theorem full_lift_absent (p : N) (k : TreeN) (L : List (J k)) (i : J k)
    (hi : ¬ InL i L) : P p (C p k i) (ffFullMarkedLift p k L) = Z p := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons j L ih =>
        have hij : i ≠ j := fun h => hi (Or.inl h)
        rw [full_lift_cons,omegaHaarCompletion_reminimize_add,
            omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
                (ff_ew_sibling_actual_disjoint p k i j hij),
            ih (fun h => hi (Or.inr h)),omegaHaarCompletion_zero_add]

theorem ff_full_marked_child_read (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (i : J k) (hi : InL i L) :
    P p (C p k i) (ffFullMarkedLift p k L) = P p (C p k i) (V p k i) := by
    induction L with
    | nil => exact False.elim hi
    | cons j L ih =>
        change (¬ InL j L) ∧ NodupL L at hL
        rcases hi with h | h
        · subst j
          rw [full_lift_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
              full_lift_absent p k L i hL.1,omegaHaarCompletion_add_zero]
        · have hij : i ≠ j := fun h' => hL.1 (h' ▸ h)
          rw [full_lift_cons,omegaHaarCompletion_reminimize_add,
              omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
                  (ff_ew_sibling_actual_disjoint p k i j hij),
              ih hL.2 h,omegaHaarCompletion_zero_add]

private theorem full_projected_energy (p : N) (k : TreeN) (i : J k) :
    B p (V p k i) (P p (C p k i) (V p k i)) = ofQ (ffGapAdjacent k) := by
    calc
        _ = B p (P p (r249Base p k) (V p k i)) (P p (C p k i) (V p k i)) := by rw [r249_eval_fixed]
        _ = _ := by
            rw [omegaHaarCompletion_reminimize_selfAdjoint,ff_mc_sibling_compressed,r249_amp_selected,
                mul_one,omegaHaarCompletion_pair_scale_right,r249_eval_unit,mul_one]

theorem ff_full_marked_lift_energy (p : N) (k : TreeN) (L : List (J k)) (hL : NodupL L) :
    B p (ffFullMarkedLift p k L) (ffFullMarkedLift p k L) =
        ofQ (natCast (Word.depth L)*ffGapAdjacent k) := by
    change B p (ffFullMarkedLift p k L)
        (p3bFiniteLinearSum p L (fun i => P p (C p k i) (V p k i)) (fun _ => 𝟙)) = _
    rw [p3b_finite_linear_sum_pair]
    calc
        _ = sumRL L (fun _ => ofQ (ffGapAdjacent k)) := by
            apply sumRL_congr
            intro i hi
            rw [one_mul,← omegaHaarCompletion_reminimize_selfAdjoint,ff_full_marked_child_read p k L hL i hi,
                omegaHaarCompletion_pair_comm,full_projected_energy]
        _ = _ := by
            rw [sumRL_ofQ]
            apply congrArg ofQ
            calc
                _ = sumL L (fun _ => ffGapAdjacent k*(𝟙 : QStar)) := sumL_congr (fun _ _ => (mul_one _).symm)
                _ = _ := by rw [sumL_mul_left,c103_list_count_q,mul_comm]

private theorem full_lift_sum_match (p : N) (k : TreeN) (L : List (J k)) (y : H p)
    (hy : ∀ i, InL i L → P p (C p k i) y = P p (C p k i) (V p k i)) :
    ffMCSiblingSum p k L y = ffFullMarkedLift p k L := by
    induction L with
    | nil => rfl
    | cons i L ih =>
        change A p (S p 𝟙 (P p (C p k i) y)) (ffMCSiblingSum p k L y) = _
        rw [omegaHaarCompletion_scale_one,hy i (Or.inl rfl),ih (fun j hj => hy j (Or.inr hj)),full_lift_cons]

theorem ff_full_marked_word_parity (p : N) (k : TreeN) :
    let L := All k
    let x := ffFullMarkedLift p k L
    let cs := L.map (C p k)
    W p (cs ++ [r249Base p k]) x = S p (ewWordParity cs) x := by
    dsimp only
    let L := All k
    let x := ffFullMarkedLift p k L
    let q := r249Base p k
    have hu : ffMCSiblingSum p k L x = x :=
        full_lift_sum_match p k L x (fun i hi => ff_full_marked_child_read p k L (Child.nodup_enum _) i hi)
    have hq : P p q x = Z p := ff_full_marked_base_dark p k
    rw [ff_ew_sibling_actual_word_sign,ff_ew_sibling_list_word p k L (Child.nodup_enum _),hu]
    congr 1
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_scale,hq,omegaHaarCompletion_scale_zeroVector]
    have hz : D p (Z p) (Z p) = Z p := (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    rw [hz,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    rw [omegaRealTwo_mul_eq_add,neg_add,neg_neg]
    change -B p y x + (B p y x + B p y x) = B p y x
    rw [← add_assoc,neg_add_cancel,zero_add]

private theorem full_gap_positive (k : TreeN) : (𝟘 : QStar) < ffGapAdjacent k := by
    have hp : (𝟘 : QStar) < r249P k := omegaNoteArity_positive (s k)
    have hm : (𝟘 : QStar) < r249M k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hi := TOField.inv_pos hp
    rw [ff_foil_adjacent_native_lambda]
    exact TOField.mul_pos (TOField.mul_pos hi hi) (TOField.mul_pos hm hi)

theorem ff_full_marked_dark_nonzero (p : N) (k : TreeN) :
    𝟘 < B p (ffFullMarkedLift p k (All k)) (ffFullMarkedLift p k (All k)) := by
    rw [ff_full_marked_lift_energy p k _ (Child.nodup_enum _),c103_enum_depth]
    change ofQ (𝟘 : QStar) < ofQ (r249P k*ffGapAdjacent k)
    exact TreeR.ofQ_lt_ofQ (TOField.mul_pos (omegaNoteArity_positive (s k)) (full_gap_positive k))

theorem ff_full_marked_lift_single_step_overlap (p : N) (k : TreeN) (i : J k) :
    let x := ffFullMarkedLift p k (All k)
    B p x (R p (C p k i) x) =
        ofQ (((𝟙+𝟙) + -r249P k)*ffGapAdjacent k) := by
    dsimp only
    let x := ffFullMarkedLift p k (All k)
    rw [omegaHaarCompletion_pair_reflection_right,ff_full_marked_child_read p k _ (Child.nodup_enum _) i
        (Child.mem_enum _ i),ff_full_marked_lift_energy p k _ (Child.nodup_enum _),c103_enum_depth]
    have he : B p x (P p (C p k i) (V p k i)) = ofQ (ffGapAdjacent k) := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,ff_full_marked_child_read p k _ (Child.nodup_enum _) i
            (Child.mem_enum _ i),omegaHaarCompletion_pair_comm,full_projected_energy]
    change omegaRealTwo * B p x (P p (C p k i) (V p k i)) + -ofQ (r249P k*ffGapAdjacent k) = _
    rw [he,show omegaRealTwo = ofQ (𝟙+𝟙 : QStar) from by rw [omegaRealTwo,ofQ_add,ofQ_one],
        ← ofQ_mul,← ofQ_neg,← ofQ_add]
    apply congrArg ofQ
    rw [← neg_mul,← right_distrib]

private theorem full_child_baseline (p : N) (k : TreeN) (i : J k) :
    B p (P p (C p k i) (V p k i)) (ffFullMarkedLift p k (All k)) = ofQ (ffGapAdjacent k) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,ff_full_marked_child_read p k _ (Child.nodup_enum _) i
        (Child.mem_enum _ i),full_projected_energy]

theorem ff_full_marked_single_step_signs (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let x := ffFullMarkedLift p k (All k)
    let u := P p (C p k i) (V p k i)
    let v := P p (C p k j) (V p k j)
    B p u (R p (C p k i) x) = ofQ (ffGapAdjacent k) ∧
        B p v (R p (C p k i) x) = -ofQ (ffGapAdjacent k) := by
    dsimp only
    let x := ffFullMarkedLift p k (All k)
    let u := P p (C p k i) (V p k i)
    let v := P p (C p k j) (V p k j)
    have hu : B p u u = ofQ (ffGapAdjacent k) := by
        change B p (P p (C p k i) (V p k i)) (P p (C p k i) (V p k i)) = _
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,full_projected_energy]
    have hv : B p v u = 𝟘 :=
        omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _
            (ff_ew_sibling_actual_disjoint p k j i h.symm)
    have hproj : P p (C p k i) x = u :=
        ff_full_marked_child_read p k _ (Child.nodup_enum _) i (Child.mem_enum _ i)
    change B p u (R p (C p k i) x) = _ ∧ B p v (R p (C p k i) x) = _
    constructor
    · rw [omegaHaarCompletion_pair_reflection_right,hproj,hu,full_child_baseline,
          omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
    · rw [omegaHaarCompletion_pair_reflection_right,hproj,hv,full_child_baseline,mul_zero,zero_add]

theorem ff_full_marked_not_single_step_ray (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (t : F) :
    let x := ffFullMarkedLift p k (All k)
    R p (C p k i) x ≠ S p t x := by
    dsimp only
    intro he
    have hs := ff_full_marked_single_step_signs p k i j h
    dsimp only at hs
    rw [he,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        full_child_baseline,full_child_baseline] at hs
    have hneg : ofQ (ffGapAdjacent k) = -ofQ (ffGapAdjacent k) := hs.1.symm.trans hs.2
    have hp : (𝟘 : F) < ofQ (ffGapAdjacent k) := TreeR.ofQ_lt_ofQ (full_gap_positive k)
    have hk := TreeR.add_lt_add_right (-ofQ (ffGapAdjacent k)) hp
    rw [zero_add,add_neg_cancel,← hneg] at hk
    exact (TreeR.not_lt_of_le (TreeR.le_of_lt hp)) hk

theorem ff_full_marked_total_energy_exact (p : N) (k : TreeN) :
    B p (ffFullMarkedLift p k (All k)) (ffFullMarkedLift p k (All k)) =
        ofQ ((inv (r249P k)*inv (r249P k))*r249M k) := by
    rw [ff_full_marked_lift_energy p k _ (Child.nodup_enum _),c103_enum_depth]
    change ofQ (r249P k*ffGapAdjacent k) = _
    rw [ff_foil_adjacent_native_lambda]
    apply congrArg ofQ
    let a := inv (r249P k)
    change r249P k * ((a*a)*(r249M k*a)) = (a*a)*r249M k
    rw [mul_comm (r249P k),mul_assoc (a*a),mul_assoc (r249M k),
        inv_mul_cancel' (show r249P k ≠ 𝟘 from omegaNoteArity_ne_zero (s k)),mul_one]

private theorem full_word_pair (p : N) (L : List OmegaHaarAnchorIndex) (x y : H p) :
    B p (W p L x) (W p L y) = B p x y := by
    induction L generalizing x y with
    | nil => rfl
    | cons a L ih =>
        change B p (W p L (R p a x)) (W p L (R p a y)) = B p x y
        rw [ih,omegaHaarCompletion_reflection_pair]

theorem ff_full_marked_coherent_read_no_forcing (p : N) (k : TreeN) (y : H p) :
    let cs := (All k).map (C p k)
    let g := ffFullMarkedLift p k (All k)
    B p g (W p (cs ++ [r249Base p k]) y) = ewWordParity cs * B p g y := by
    dsimp only
    let cs := (All k).map (C p k)
    let g := ffFullMarkedLift p k (All k)
    let e := ewWordParity cs
    have h := full_word_pair p (cs ++ [r249Base p k]) g y
    rw [ff_full_marked_word_parity,omegaHaarCompletion_pair_scale_left] at h
    change e*B p g (W p (cs ++ [r249Base p k]) y) = B p g y at h
    have h' := congrArg (fun u : F => e*u) h
    change e*(e*B p g (W p (cs ++ [r249Base p k]) y)) = e*B p g y at h'
    rw [← mul_assoc,c107_parity_unit,one_mul] at h'
    exact h'

theorem ff_full_marked_child_energy_exact (p : N) (k : TreeN) (i : J k) :
    let x := ffFullMarkedLift p k (All k)
    let u := P p (C p k i) x
    B p u u = ofQ (ffGapAdjacent k) := by
    dsimp only
    rw [ff_full_marked_child_read p k _ (Child.nodup_enum _) i (Child.mem_enum _ i),
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,full_projected_energy]

theorem ff_full_marked_equal_child_share (p : N) (k : TreeN) (i : J k) :
    let x := ffFullMarkedLift p k (All k)
    let u := P p (C p k i) x
    B p u u = ofQ (inv (r249P k)) * B p x x := by
    dsimp only
    rw [ff_full_marked_child_energy_exact,ff_full_marked_lift_energy p k _ (Child.nodup_enum _),
        c103_enum_depth,← ofQ_mul]
    change ofQ (ffGapAdjacent k) = ofQ (inv (r249P k) * (r249P k*ffGapAdjacent k))
    rw [← mul_assoc,inv_mul_cancel' (show r249P k ≠ 𝟘 from omegaNoteArity_ne_zero (s k)),one_mul]

end LocalStar.Rootless
