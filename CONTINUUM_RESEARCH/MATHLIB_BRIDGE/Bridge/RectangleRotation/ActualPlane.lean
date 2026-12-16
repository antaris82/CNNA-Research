import Rootless_Global.G656HaarMarkedHolonomyFrame
import Bridge.RealEvaluation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic
-- CL-37 (claim 5d823bc9f35d4b77b282f6793216e9d1): accepted candidate ActualPlane.lean, body verbatim; integrated as comparison module Bridge.RectangleRotation.ActualPlane.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless Energy

namespace CNNAComparison.CL37
noncomputable section

abbrev Node := OmegaNode TreeN.zero
abbrev Vec (p : Node) := OmegaHaarNamedEnergyCompletion p
abbrev Mark (c : TreeN) := r173Marking c

private def raw (l : List TreeN) : TreeRStar := 𝟙 + -r164MarkedShellReciprocal l

def weight (l : List TreeN) : ℝ := realValue (raw l)

private theorem countLength (l : List TreeN) : count (countL l) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        change count (countL l) + 1 = l.length + 1
        rw [ih]

private theorem evalCast (n : TreeN) : rationalValue (natCast (K := QStar) n) = (count n : ℝ) := by
    induction n with
    | nil => rw [natCast_nil,rational_zero,show count ([] : TreeN) = 0 from rfl,Nat.cast_zero]
    | cons h n ih =>
        cases h
        rw [natCast_cons,rational_add,rational_one,ih]
        change 1 + (count n : ℝ) = ((count n+1 : ℕ) : ℝ)
        rw [Nat.cast_add,Nat.cast_one,_root_.add_comm]

theorem weight_length (l : List TreeN) : weight l = 1 - 1/((l.length : ℝ)+1) := by
    have h := congrArg rationalValue (r168WeightQ_mul_count (countL l))
    rw [rational_mul,evalCast,evalCast] at h
    change rationalValue (r168WeightQ (countL l)) * ((count (countL l)+1 : ℕ) : ℝ) =
        (count (countL l) : ℝ) at h
    rw [countLength,Nat.cast_succ] at h
    unfold weight raw
    rw [r168MarkedWeight_real,real_ofQ]
    apply (eq_div_iff (by positivity : ((l.length:ℝ)+1) ≠ 0)).2 at h
    rw [h]
    field_simp
    ring

theorem raw_pos (l : List TreeN) (hl : TreeN.PathLT TreeN.zero (countL l)) :
    0 < weight l := by
    unfold weight raw
    rw [r168MarkedWeight_real,real_ofQ,← rational_zero]
    exact (rational_lt _ _).1 (r168WeightQ_pos _ hl)

theorem raw_lt (l : List TreeN) : weight l < 1 := by
    unfold weight raw
    rw [r168MarkedWeight_real,real_ofQ,← rational_one]
    exact (rational_lt _ _).1 (r168WeightQ_lt_one _)

local notation "B" => omegaHaarCompletion_pair

private def residual (p v : Node) (c : TreeN) (M : Mark c) :=
    r168Residual p (r173MarkingB p v c M) (r173MarkingA p v c M) (raw M.right)

def rad (M : Mark c) : ℝ := weight M.right * (1-weight M.left * weight M.right)

private theorem rad_pos (M : Mark c) : 0 < rad M := by
    have hA := raw_pos M.left M.left_pos
    have hB := raw_pos M.right M.right_pos
    have hh := raw_lt M.left
    have hh' := raw_lt M.right
    have hp : weight M.left * weight M.right < 1 := by
        nlinarith [mul_pos hA (sub_pos.2 hh')]
    exact mul_pos hB (sub_pos.2 hp)

def chart (p v : Node) (c : TreeN) (M : Mark c) (U : Vec p) : ℂ :=
    ⟨realValue (B p U (r173MarkingA p v c M)) / Real.sqrt (weight M.left),
        realValue (B p U (residual p v c M)) / Real.sqrt (rad M)⟩

private theorem gram (p v : Node) (c : TreeN) (M : Mark c) :
    B p (r173MarkingA p v c M) (r173MarkingA p v c M) = raw M.left ∧
    B p (r173MarkingA p v c M) (r173MarkingB p v c M) = raw M.left * raw M.right ∧
    B p (r173MarkingB p v c M) (r173MarkingB p v c M) = raw M.right ∧
    B p (residual p v c M) (r173MarkingA p v c M) = 𝟘 ∧
    B p (residual p v c M) (residual p v c M) =
        raw M.right * (𝟙 + -(raw M.left * raw M.right)) := by
    have h1 := r168Marked_diagonal_target p v c M.left M.right M.left_nodup M.right_nodup M.marked
    have h2 := r168Marked_diagonal_source p v c M.left M.right M.left_nodup M.right_nodup M.marked
    exact ⟨h1.1,r168Marked_mode_pair_adjacent p v c _ _ M.left_nodup M.right_nodup M.marked,
        h2.1,h1.2.1,h1.2.2⟩

theorem chart_frame (p v : Node) (c : TreeN) (M : Mark c) (x y : TreeRStar) :
    chart p v c M (r173MarkingFrame p v c M x y) =
      ⟨Real.sqrt (weight M.left) * (realValue x + weight M.right * realValue y),
        Real.sqrt (rad M) * realValue y⟩ := by
    let A := r173MarkingA p v c M
    let D := r173MarkingB p v c M
    let X := residual p v c M
    obtain ⟨ha,had,hd,hxa,hxx⟩ := gram p v c M
    have hda := (omegaHaarCompletion_pair_comm p D A).trans had
    have hax := (omegaHaarCompletion_pair_comm p A X).trans hxa
    have hxd : B p D X = raw M.right * (𝟙 + -(raw M.left * raw M.right)) := by
        calc
            B p D X = B p D D + -(raw M.right * B p D A) := r168Residual_right_pair p D A D _
            _ = _ := by
                rw [hd,hda,CSR.left_distrib,CSR.mul_one,CRing.mul_neg]
    have hA := raw_pos M.left M.left_pos
    have hR := rad_pos M
    apply Complex.ext
    · change realValue (B p (r169Frame p A D x y) A) / Real.sqrt (weight M.left) = _
      rw [r169Frame_pair_left,ha,hda,real_add,real_mul,real_mul,real_mul]
      change (realValue x * weight M.left + realValue y * (weight M.left * weight M.right)) /
        Real.sqrt (weight M.left) = _
      field_simp [Real.sqrt_ne_zero'.2 hA]
      linear_combination -(realValue x + realValue y * weight M.right) * (Real.sq_sqrt hA.le)
    · change realValue (B p (r169Frame p A D x y) X) / Real.sqrt (rad M) = _
      rw [r169Frame_pair_left,hax,hxd,CSR.mul_zero,CSR.zero_add,real_mul,real_mul,real_add,real_one,real_neg,real_mul]
      change realValue y * rad M / Real.sqrt (rad M) = _
      field_simp [Real.sqrt_ne_zero'.2 hR]
      linear_combination -(realValue y) * (Real.sq_sqrt hR.le)

def dot (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im

def wedge (u v : ℂ) : ℝ := u.re*v.im - u.im*v.re

theorem chart_pair (p v : Node) (c : TreeN) (M : Mark c) (U V : Vec p)
    (hu : r173MarkingMember p v c M U) (hv : r173MarkingMember p v c M V) :
    dot (chart p v c M U) (chart p v c M V) = realValue (B p U V) := by
    obtain ⟨x,y,rfl⟩ := hu
    obtain ⟨s,t,rfl⟩ := hv
    let A := r173MarkingA p v c M
    let D := r173MarkingB p v c M
    obtain ⟨ha,had,hd,_,_⟩ := gram p v c M
    have hda := (omegaHaarCompletion_pair_comm p D A).trans had
    change dot (chart p v c M (r173MarkingFrame p v c M x y))
        (chart p v c M (r173MarkingFrame p v c M s t)) =
        realValue (B p (r169Frame p A D x y) (r169Frame p A D s t))
    rw [chart_frame,chart_frame,r169Frame_pair_left,r169Frame_pair_right,r169Frame_pair_right,ha,had,hda,hd]
    simp only [dot,real_mul,real_add]
    change _ = realValue x * (realValue s * weight M.left + realValue t * (weight M.left * weight M.right)) +
       realValue y * (realValue s * (weight M.left * weight M.right) + realValue t * weight M.right)
    have hA := Real.sq_sqrt (raw_pos M.left M.left_pos).le
    have hR := Real.sq_sqrt (rad_pos M).le
    have hr : rad M = weight M.right * (1-weight M.left * weight M.right) := rfl
    linear_combination
        ((realValue x + weight M.right * realValue y)*(realValue s + weight M.right * realValue t)) * hA +
        (realValue y * realValue t) * hR + (realValue y * realValue t) * hr

theorem chart_orientation (p v : Node) (c : TreeN) (M : Mark c) (U V : Vec p)
    (hu : r173MarkingMember p v c M U) (hv : r173MarkingMember p v c M V) :
    r173PositiveArea p v c M U V ↔ 0 < wedge (chart p v c M U) (chart p v c M V) := by
    obtain ⟨x,y,rfl⟩ := hu
    obtain ⟨s,t,rfl⟩ := hv
    change r173PositiveArea p v c M (r173MarkingFrame p v c M x y) (r173MarkingFrame p v c M s t) ↔
        0 < wedge (chart p v c M (r173MarkingFrame p v c M x y)) (chart p v c M (r173MarkingFrame p v c M s t))
    rw [r173MarkedArea_coordinates,chart_frame,chart_frame]
    have he : wedge
        ⟨Real.sqrt (weight M.left) * (realValue x + weight M.right * realValue y),
            Real.sqrt (rad M) * realValue y⟩
        ⟨Real.sqrt (weight M.left) * (realValue s + weight M.right * realValue t),
            Real.sqrt (rad M) * realValue t⟩ =
        (Real.sqrt (weight M.left)*Real.sqrt (rad M)) *
            (realValue x*realValue t - realValue y*realValue s) := by
        unfold wedge
        dsimp
        ring
    rw [he,mul_pos_iff_of_pos_left (mul_pos (Real.sqrt_pos.2 (raw_pos M.left M.left_pos))
        (Real.sqrt_pos.2 (rad_pos M)))]
    have hh : (𝟘 : TreeRStar) < r173OrientedArea x y s t ↔
        realValue (𝟘 : TreeRStar) < realValue (r173OrientedArea x y s t) := by
        rw [← not_le,← real_le]
        constructor
        · intro h hle; exact TreeR.not_lt_of_le hle h
        · intro h; by_contra hn; exact h (TreeR.le_of_not_lt hn)
    unfold r173OrientedArea at hh
    rw [real_zero,real_add,real_neg,real_mul,real_mul,← sub_eq_add_neg] at hh
    exact hh

theorem chart_surj (p v : Node) (c : TreeN) (M : Mark c) (z : ℂ) :
    ∃ U, r173MarkingMember p v c M U ∧ chart p v c M U = z := by
    let b := z.im / Real.sqrt (rad M)
    let a := z.re / Real.sqrt (weight M.left) - weight M.right * b
    refine ⟨r173MarkingFrame p v c M (realInput a) (realInput b),⟨_,_,rfl⟩,?_⟩
    rw [chart_frame,realInput_spec,realInput_spec]
    have ha := Real.sqrt_ne_zero'.2 (raw_pos M.left M.left_pos)
    have hb := Real.sqrt_ne_zero'.2 (rad_pos M)
    apply Complex.ext
    · change Real.sqrt (weight M.left)*(a+weight M.right*b) = _
      dsimp [a]
      field_simp
      ring
    · change Real.sqrt (rad M)*b = _
      dsimp [b]
      field_simp

def showsPhase (p v : Node) (c : TreeN) (M N : Mark c)
    (I : r173MarkingIso p v c M N) (r : Circle) : Prop :=
    ∀ U, r173MarkingMember p v c M U →
        chart p v c N (I.forward U) = (r : ℂ) * chart p v c M U

private theorem perp_of_pos (u w : ℂ) (hu : dot u u = 1) (hw : dot w w = 1)
    (hd : dot u w = 0) (ho : 0 < wedge u w) : w = u*Complex.I := by
    have h : dot u w ^ 2 + wedge u w ^ 2 = dot u u * dot w w := by unfold dot wedge; ring
    rw [hu,hw,hd] at h
    have h1 : wedge u w = 1 := by nlinarith
    apply Complex.ext
    · rw [Complex.mul_re,Complex.I_re,Complex.I_im,MulZeroClass.mul_zero,_root_.mul_one,zero_sub]
      unfold dot at hu hd
      unfold wedge at h1
      linear_combination -w.re * hu + u.re * hd - u.im * h1
    · rw [Complex.mul_im,Complex.I_re,Complex.I_im,MulZeroClass.mul_zero,_root_.mul_one,_root_.add_zero]
      unfold dot at hu hd
      unfold wedge at h1
      linear_combination -w.im * hu + u.im * hd + u.re * h1

private theorem recover_rotation (u w z : ℂ) (hu : dot u u = 1)
    (h1 : dot u w = z.re) (h2 : dot (u*Complex.I) w = z.im) : w = u*z := by
    apply Complex.ext
    · rw [Complex.mul_re]
      unfold dot at hu h1 h2
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,_root_.mul_one,
        MulZeroClass.mul_zero,_root_.add_zero,zero_sub] at h2
      linear_combination -w.re * hu + u.re * h1 - u.im * h2
    · rw [Complex.mul_im]
      unfold dot at hu h1 h2
      simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,_root_.mul_one,
        MulZeroClass.mul_zero,_root_.add_zero,zero_sub] at h2
      linear_combination -w.im * hu + u.im * h1 + u.re * h2

theorem path_phase (p v : Node) (c : TreeN) (M N : Mark c) (I : r173MarkingIso p v c M N)
    (hI : r173MarkingPath p v c M N I) :
    ∃ r : Circle, showsPhase p v c M N I r := by
    obtain ⟨A,hA,hA1⟩ := chart_surj p v c M 1
    obtain ⟨D,hD,hD1⟩ := chart_surj p v c M Complex.I
    let u := chart p v c N (I.forward A)
    let w := chart p v c N (I.forward D)
    have hdot U V (hU : r173MarkingMember p v c M U) (hV : r173MarkingMember p v c M V) :
        dot (chart p v c N (I.forward U)) (chart p v c N (I.forward V)) =
        dot (chart p v c M U) (chart p v c M V) := by
        rw [chart_pair _ _ _ _ _ _ (I.forward_mem _ hU) (I.forward_mem _ hV),
            I.forward_pair _ _ hU hV,chart_pair _ _ _ _ _ _ hU hV]
    have hu : dot u u = 1 := by
        change dot (chart p v c N (I.forward A)) (chart p v c N (I.forward A)) = 1
        rw [hdot A A hA hA,hA1]
        norm_num [dot]
    have hw : dot w w = 1 := by
        change dot (chart p v c N (I.forward D)) (chart p v c N (I.forward D)) = 1
        rw [hdot D D hD hD,hD1]
        norm_num [dot]
    have hid : dot u w = 0 := by
        change dot (chart p v c N (I.forward A)) (chart p v c N (I.forward D)) = 0
        rw [hdot A D hA hD,hA1,hD1]
        norm_num [dot]
    have hs : 0 < wedge (chart p v c M A) (chart p v c M D) := by
        rw [hA1,hD1]
        norm_num [wedge]
    have ht := (chart_orientation p v c M A D hA hD).2 hs
    have ht' := (r173MarkingPath_orientation p v c M N I hI A D hA hD).1 ht
    have hwedge : 0 < wedge u w :=
        (chart_orientation p v c N _ _ (I.forward_mem _ hA) (I.forward_mem _ hD)).1 ht'
    have hwI := perp_of_pos u w hu hw hid hwedge
    have hun : ‖u‖ = 1 := by
        have hh : ‖u‖^2 = dot u u := by rw [Complex.sq_norm,Complex.normSq_apply]; rfl
        rw [hu] at hh
        nlinarith [norm_nonneg u]
    let r : Circle := ⟨u,mem_sphere_zero_iff_norm.2 hun⟩
    refine ⟨r,?_⟩
    intro U hU
    have h1 := hdot A U hA hU
    have h2 := hdot D U hD hU
    change dot u (chart p v c N (I.forward U)) = _ at h1
    change dot w (chart p v c N (I.forward U)) = _ at h2
    rw [hA1] at h1
    rw [hwI,hD1] at h2
    have h1' : dot u (chart p v c N (I.forward U)) = (chart p v c M U).re := by
        simpa only [dot,Complex.one_re,Complex.one_im,_root_.one_mul,MulZeroClass.zero_mul,_root_.add_zero] using h1
    have h2' : dot (u*Complex.I) (chart p v c N (I.forward U)) = (chart p v c M U).im := by
        simpa only [dot,Complex.I_re,Complex.I_im,_root_.one_mul,MulZeroClass.zero_mul,_root_.zero_add] using h2
    exact recover_rotation u _ _ hu h1' h2'

end
end CNNAComparison.CL37

#print axioms CNNAComparison.CL37.weight_length
#print axioms CNNAComparison.CL37.chart_pair
#print axioms CNNAComparison.CL37.chart_orientation
#print axioms CNNAComparison.CL37.chart_surj

#print axioms CNNAComparison.CL37.path_phase
