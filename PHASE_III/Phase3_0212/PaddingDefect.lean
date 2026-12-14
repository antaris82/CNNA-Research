import DimensionFoundation.ProjectionLaws
import DimensionFoundation.OmegaFiniteSupport
import Foundation.Algebra
-- CL-60 (claim a614c5af2f57498dac117e47eb107e53): accepted candidate PaddingDefect.lean, body verbatim.

open CSR CRing TField FinSum ChildModule OmegaModule
open TreeN (PathLT PathLE succ)
namespace ChildModule.PaddingDefect

variable {K : Type} [TField K] {b m : TreeN}

def padTo (_h : PathLE b m) (x : F K b) : F K m := fun i => pad x i.idx

theorem padTo_succ (x : F K b) :
    padTo (TreeN.le_of_lt (TreeN.lt_succ_self b)) x = padSucc x := rfl

theorem pad_padTo (h : PathLE b m) (x : F K b) : pad (padTo h x) = pad x := by
    funext j
    cases TreeN.decLT j m with
    | isTrue hj => exact pad_lt _ hj
    | isFalse hj =>
        rw [pad_ge _ hj, pad_ge x (fun hjb => hj (TreeN.lt_of_lt_of_le hjb h))]

theorem sum_padTo (h : PathLE b m) (x : F K b) : coordSum (padTo h x) = coordSum x := by
    rw [← sumUpTo_pad, pad_padTo, ← sumUpTo_pad]
    have hm : BoundedSupp (pad x) m := by
        rw [← pad_padTo h x]
        exact pad_bounded _
    exact sumUpTo_indep hm (pad_bounded x)

theorem dot_padTo (h : PathLE b m) (x y : F K b) :
    dot (padTo h x) (padTo h y) = dot x y := by
    change coordSum (fun i => pad x i.idx * pad y i.idx) = coordSum (fun i => x i * y i)
    rw [← sum_padTo h (fun i => x i * y i)]
    apply sumC_congr
    intro i
    change pad x i.idx * pad y i.idx = pad (fun j => x j * y j) i.idx
    cases TreeN.decLT i.idx b with
    | isTrue hi => rw [pad_lt x hi, pad_lt y hi, pad_lt _ hi]
    | isFalse hi => rw [pad_ge x hi, pad_ge y hi, pad_ge _ hi, zero_mul]

theorem sum_projL (hb : PathLT TreeN.zero b) (x : F K b) :
    coordSum (projL x) = coordSum x := by
    have hs := projS_inS hb x
    change coordSum (projS x) = 𝟘 at hs
    have h := congrArg coordSum (decomposition x)
    rw [coordSum_addV, hs, add_zero] at h
    exact h.symm

theorem projL_pad_projL (hb : PathLT TreeN.zero b) (h : PathLE b m) (x : F K b) :
    projL (padTo h (projL x)) = projL (padTo h x) := by
    change smul (inv (natCast m) * coordSum (padTo h (projL x))) (u K m) =
        smul (inv (natCast m) * coordSum (padTo h x)) (u K m)
    rw [sum_padTo, sum_padTo, sum_projL hb]

def defect (h : PathLE b m) (x : F K b) : F K m :=
    addV (projL (padTo h x)) (negV (padTo h (projL x)))

theorem defect_eq_neg_projS (hb : PathLT TreeN.zero b) (h : PathLE b m) (x : F K b) :
    defect h x = negV (projS (padTo h (projL x))) := by
    rw [defect, ← projL_pad_projL hb h x]
    funext i
    change projL (padTo h (projL x)) i + -(padTo h (projL x) i) =
        -(padTo h (projL x) i + -projL (padTo h (projL x)) i)
    rw [neg_add, neg_neg, add_comm]

theorem projL_square (hb : PathLT TreeN.zero b) (x : F K b) :
    dot (projL x) (projL x) = (coordSum x * coordSum x) * inv (natCast b) := by
    have hu : dot (u K b) (projL x) = coordSum (projL x) :=
        sumC_congr (fun i => one_mul (projL x i))
    calc
        _ = (inv (natCast b) * coordSum x) * dot (u K b) (projL x) := dot_smul_left _ _ _
        _ = _ := by rw [hu, sum_projL hb, mul_assoc, mul_comm (inv (natCast b))]

theorem defect_square (hb : PathLT TreeN.zero b) (h : PathLE b m) (x : F K b) :
    dot (defect h x) (defect h x) =
        (coordSum x * coordSum x) * (inv (natCast b) + -inv (natCast m)) := by
    have hm := TreeN.lt_of_lt_of_le hb h
    let y := padTo h (projL x)
    have hd := dot_split hm y y
    have hy : coordSum y = coordSum x := (sum_padTo h _).trans (sum_projL hb x)
    have he : dot y y = (coordSum x * coordSum x) * inv (natCast b) :=
        (dot_padTo h _ _).trans (projL_square hb x)
    rw [he, projL_square hm, hy] at hd
    rw [defect_eq_neg_projS hb, dot_negV_left, dot_negV_right, neg_neg, left_distrib, mul_neg]
    change dot (projS y) (projS y) = _
    rw [hd, add_assoc, add_comm (dot (projS y) (projS y)),
        ← add_assoc, add_neg_cancel, zero_add]

theorem commutes_iff_sum_zero (hb : PathLT TreeN.zero b) (h : PathLT b m) (x : F K b) :
    projL (padTo (TreeN.le_of_lt h) x) = padTo (TreeN.le_of_lt h) (projL x) ↔ InS x := by
    constructor
    · intro he
      let i : Child m := ⟨b,h⟩
      have hi := congrFun he i
      change (inv (natCast m) * coordSum (padTo (TreeN.le_of_lt h) x)) * 𝟙 = pad (projL x) b at hi
      rw [mul_one, sum_padTo, pad_ge _ (TreeN.lt_irrefl b)] at hi
      have hn : (natCast m : K) ≠ 𝟘 := natCast_ne_zero_of_pos (TreeN.lt_trans hb h)
      have hh := congrArg (fun z => natCast m * z) hi
      rw [← mul_assoc, mul_inv_cancel' hn, one_mul, mul_zero] at hh
      exact hh
    · intro hx
      rw [projL_of_inS hb hx, projL_of_inS (TreeN.lt_trans hb h) (by
        change coordSum (padTo (TreeN.le_of_lt h) x) = 𝟘
        rwa [sum_padTo])]
      funext i
      change (𝟘 : K) = pad (zeroV : F K b) i.idx
      cases TreeN.decLT i.idx b with
      | isTrue hi => rw [pad_lt _ hi]; rfl
      | isFalse hi => rw [pad_ge _ hi]

theorem finite_sum_kernel (f : FO K) :
    InSO f ↔ ∃ (B : TreeN) (x : F K B), InS x ∧ pad x = f := by
    constructor
    · intro ⟨B,hB,hs⟩
      refine ⟨B,fun i => f i.idx,hs,?_⟩
      funext k
      cases TreeN.decLT k B with
      | isTrue hk => exact pad_lt _ hk
      | isFalse hk =>
          rw [pad_ge _ hk, hB _ (TreeN.le_of_not_lt hk)]
    · intro ⟨_,x,hx,hf⟩
      rw [← hf]
      exact pad_inSO hx

theorem correction (hb : PathLT TreeN.zero m) (h : PathLE b m) (x : F K b) :
    ∃ z : F K m, InSO (pad z) ∧
        dot (addV (padTo h x) (negV z)) (addV (padTo h x) (negV z)) =
          (coordSum x * coordSum x) * inv (natCast m) := by
    let y := padTo h x
    refine ⟨projS y, pad_inSO (projS_inS hb y), ?_⟩
    have hz : addV y (negV (projS y)) = projL y := by
      have hzero : addV (projS y) (negV (projS y)) = zeroV :=
        (addV_comm _ _).trans (negV_addV _)
      calc
        _ = addV (addV (projL y) (projS y)) (negV (projS y)) :=
            congrArg (fun z => addV z (negV (projS y))) (decomposition y)
        _ = _ := by rw [addV_assoc, hzero, addV_zeroV]
    change dot (addV y (negV (projS y))) (addV y (negV (projS y))) = _
    rw [hz, projL_square hb, sum_padTo]

private theorem dot_e_right (x : F K b) (j : Child b) : dot x (e j) = x j :=
    (sumC_congr (mul_delta x j)).trans (sumC_delta b j (x j))

theorem finite_annihilator (f : FO K) (hf : FinSupp f)
    (horth : ∀ (B : TreeN) (x : F K B), InS x → dot (fun i => f i.idx) x = 𝟘) :
    f = fun _ => 𝟘 := by
    have hc (j : TreeN) : f j = f TreeN.zero := by
      let i : Child (succ j) := ⟨j, TreeN.lt_succ_self j⟩
      let o : Child (succ j) := ⟨TreeN.zero, TreeN.zero_lt_succ j⟩
      let x : F K (succ j) := addV (e i) (negV (e o))
      have hs : InS x := by
        change coordSum x = 𝟘
        rw [show x = addV (e i) (negV (e o)) from rfl, coordSum_addV,
          coordSum_negV, coordSum_e, coordSum_e, add_neg_cancel]
      have h := horth (succ j) x hs
      rw [show x = addV (e i) (negV (e o)) from rfl,
        dot_addV_right, dot_negV_right, dot_e_right, dot_e_right] at h
      change f j + -f TreeN.zero = 𝟘 at h
      have hh := congrArg (fun z => z + f TreeN.zero) h
      rwa [add_assoc, neg_add_cancel, add_zero, zero_add] at hh
    obtain ⟨B,hB⟩ := hf
    have hz : f TreeN.zero = 𝟘 := (hc B).symm.trans (hB B (TreeN.le_refl B))
    exact funext fun j => (hc j).trans hz

theorem defect_square_factor (hb : PathLT TreeN.zero b) (h : PathLE b m) (x : F K b) :
    dot (defect h x) (defect h x) =
        (𝟙 + -(natCast b * inv (natCast m))) * dot (projL x) (projL x) := by
    have hn : (natCast b : K) ≠ 𝟘 := natCast_ne_zero_of_pos hb
    have hi : ((𝟙 : K) + -(natCast b * inv (natCast m))) * inv (natCast b) =
        inv (natCast b) + -inv (natCast m) := by
      rw [right_distrib, one_mul, neg_mul, mul_assoc (natCast b), mul_comm (inv (natCast m)),
        ← mul_assoc, mul_inv_cancel' hn, one_mul]
    let S := coordSum x * coordSum x
    let A : K := 𝟙 + -(natCast b * inv (natCast m))
    let J : K := inv (natCast b)
    rw [defect_square hb h, projL_square hb, ← hi]
    change S * (A * J) = A * (S * J)
    rw [← mul_assoc S A J, mul_comm S A, mul_assoc A S J]

theorem uniform_square : dot (u K b) (u K b) = natCast b :=
    (sumC_congr (fun _ => mul_one (𝟙 : K))).trans (sumC_one b)

theorem defect_square_uniform (hb : PathLT TreeN.zero b) (h : PathLE b m) :
    dot (defect h (u K b)) (defect h (u K b)) =
        (𝟙 + -(natCast b * inv (natCast m))) * dot (u K b) (u K b) := by
    rw [defect_square_factor hb h, projL_of_inL hb inL_u]

theorem defect_square_adjacent (hb : PathLT TreeN.zero b) (x : F K b) :
    dot (defect (TreeN.le_of_lt (TreeN.lt_succ_self b)) x)
        (defect (TreeN.le_of_lt (TreeN.lt_succ_self b)) x) =
        inv (natCast (succ b)) * dot (projL x) (projL x) := by
    have hc : (𝟙 : K) + -(natCast b * inv (natCast (succ b))) = inv (natCast (succ b)) := by
      calc
        _ = ((natCast (succ b) : K) + -natCast b) * inv (natCast (succ b)) := by
          rw [right_distrib, mul_inv_cancel' (natCast_succ_ne_zero b), neg_mul]
        _ = _ := by
          have hs : (natCast (succ b) : K) + -natCast b = 𝟙 := by
            change (𝟙 + natCast b) + -natCast b = (𝟙 : K)
            rw [add_assoc, add_neg_cancel, add_zero]
          rw [hs, one_mul]
    rw [defect_square_factor hb, hc]

section Ordered

variable {L : Type} [TOField L]

theorem defect_square_bound (hb : PathLT TreeN.zero b) (h : PathLE b m) (x : F L b) :
    dot (defect h x) (defect h x) ≤
        (𝟙 + -(natCast b * inv (natCast m))) * dot x x := by
    have hm := TreeN.lt_of_lt_of_le hb h
    have hp : (𝟘 : L) < natCast m := TOField.natCast_pos hm
    have hk : (𝟘 : L) ≤ 𝟙 + -(natCast b * inv (natCast m)) := by
      apply TOField.sub_nonneg_of_le
      have hh := TOField.mul_le_mul_of_nonneg_right
        (TOField.le_of_lt (TOField.inv_pos hp)) (TOField.natCast_le (K := L) h)
      rwa [mul_inv_cancel' (natCast_ne_zero_of_pos hm)] at hh
    have hs : (𝟘 : L) ≤ dot (projS x) (projS x) :=
      LocalStar.sumC_nonneg b _ (fun i => LocalStar.mul_self_nonneg (projS x i))
    have hx : dot (projL x) (projL x) ≤ dot x x := by
      rw [dot_split hb x x]
      have hy := TOField.add_le_add_left (dot (projL x) (projL x)) hs
      rwa [add_zero] at hy
    rw [defect_square_factor hb h]
    exact TOField.mul_le_mul_of_nonneg_left hk hx

end Ordered

#print axioms padTo_succ
#print axioms pad_padTo
#print axioms sum_padTo
#print axioms dot_padTo
#print axioms sum_projL
#print axioms projL_pad_projL
#print axioms defect_eq_neg_projS
#print axioms projL_square
#print axioms defect_square
#print axioms commutes_iff_sum_zero
#print axioms finite_sum_kernel
#print axioms correction
#print axioms finite_annihilator
#print axioms defect_square_factor
#print axioms uniform_square
#print axioms defect_square_uniform
#print axioms defect_square_adjacent
#print axioms defect_square_bound

end ChildModule.PaddingDefect
