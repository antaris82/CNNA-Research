import Bridge.RectangleRotation.NativeExtensions
import Bridge.RectangleRotation.RectangleAngle
import Bridge.RectangleRotation.ActualPlane
-- CL-37 (claim 5d823bc9f35d4b77b282f6793216e9d1): accepted candidate FixedBaseDensity.lean, body verbatim; integrated as comparison module Bridge.RectangleRotation.FixedBaseDensity.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless Energy
open Filter Topology

namespace CNNAComparison.CL37
noncomputable section

private theorem A_mem (p v : Node) (c : TreeN) (M : Mark c) :
    r173MarkingMember p v c M (r173MarkingA p v c M) := r173MarkingA_mem p v c M

private theorem B_mem (p v : Node) (c : TreeN) (M : Mark c) :
    r173MarkingMember p v c M (r173MarkingB p v c M) :=
    ⟨𝟘,𝟙,(r169Frame_second p _ _).symm⟩

private theorem A_chart (p v : Node) (c : TreeN) (M : Mark c) :
    chart p v c M (r173MarkingA p v c M) = (Real.sqrt (weight M.left) : ℂ) := by
    have hh : r173MarkingFrame p v c M 𝟙 𝟘 = r173MarkingA p v c M := r169Frame_first p _ _
    rw [← hh,chart_frame,real_one,real_zero]
    apply Complex.ext <;> norm_num

private theorem B_chart (p v : Node) (c : TreeN) (M : Mark c) :
    chart p v c M (r173MarkingB p v c M) =
        (Real.sqrt (weight M.right) : ℂ) * (Circle.exp (corner (weight M.left) (weight M.right)) : ℂ) := by
    have hh : r173MarkingFrame p v c M 𝟘 𝟙 = r173MarkingB p v c M := r169Frame_second p _ _
    rw [← hh,chart_frame,real_one,real_zero,Circle.coe_exp]
    have ha := raw_pos M.left M.left_pos
    have hm := raw_pos M.right M.right_pos
    have hp := mul_pos ha hm
    have hz : weight M.left * weight M.right < 1 := by
        nlinarith [raw_lt M.left,mul_pos ha (sub_pos.2 (raw_lt M.right))]
    have hs : Real.sqrt (weight M.left * weight M.right) ≤ 1 := Real.sqrt_le_one.mpr hz.le
    have hs' : -1 ≤ Real.sqrt (weight M.left * weight M.right) := by linarith [Real.sqrt_nonneg (weight M.left * weight M.right)]
    apply Complex.ext
    · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
      unfold corner
      rw [Real.cos_arccos hs' hs,Real.sqrt_mul ha.le]
      dsimp
      linear_combination -Real.sqrt (weight M.left) * (Real.sq_sqrt hm.le)
    · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im]
      unfold corner
      rw [Real.sin_arccos,Real.sq_sqrt hp.le,← Real.sqrt_mul hm.le]
      dsimp [rad]
      ring

private theorem left_phase (p v : Node) (c : TreeN) (M N : Mark c)
    (I : r173MarkingIso p v c M N) (r : Circle) (h : showsPhase p v c M N I r)
    (hs : M.right = N.right)
    (hL : r172LeftOriented p v c M.left M.right N.left I.forward) :
    r * Circle.exp (corner (weight M.left) (weight M.right)) =
        Circle.exp (corner (weight N.left) (weight M.right)) := by
    have hfix := (r172LeftOriented_fixed p v c M.left M.right N.left I.forward hL).2.1
    change I.forward (r173MarkingB p v c M) = r173MarkingB p v c M at hfix
    have hEq : r173MarkingB p v c M = r173MarkingB p v c N :=
        congrArg (fun ds => r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) hs
    have hh := h _ (B_mem p v c M)
    rw [B_chart,hfix,hEq,B_chart,← hs] at hh
    apply Subtype.ext
    change (r : ℂ) * (Circle.exp (corner (weight M.left) (weight M.right)) : ℂ) =
        (Circle.exp (corner (weight N.left) (weight M.right)) : ℂ)
    have hne : (Real.sqrt (weight M.right) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (raw_pos M.right M.right_pos))
    apply mul_left_cancel₀ hne
    rw [hh]
    ring

private theorem right_phase (p v : Node) (c : TreeN) (M N : Mark c)
    (I : r173MarkingIso p v c M N) (r : Circle) (h : showsPhase p v c M N I r)
    (hs : M.left = N.left)
    (hR : r172RightOriented p v c M.left M.right N.right I.forward) : r = 1 := by
    have hfix := (r172RightOriented_fixed p v c M.left M.right N.right I.forward hR).2.1
    change I.forward (r173MarkingA p v c M) = r173MarkingA p v c M at hfix
    have hEq : r173MarkingA p v c M = r173MarkingA p v c N :=
        congrArg (fun ls => r165ShellMode p v c ls) hs
    have hh := h _ (A_mem p v c M)
    rw [A_chart,hfix,hEq,A_chart,← hs] at hh
    apply Subtype.ext
    change (r : ℂ) = 1
    have hne : (Real.sqrt (weight M.left) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (raw_pos M.left M.left_pos))
    exact mul_right_cancel₀ hne (hh.symm.trans (_root_.one_mul _).symm)

private theorem phase_join (p v : Node) (c : TreeN) (M N O : Mark c)
    (I : r173MarkingIso p v c M N) (J : r173MarkingIso p v c N O) (r s : Circle)
    (hI : showsPhase p v c M N I r) (hJ : showsPhase p v c N O J s) :
    showsPhase p v c M O (r173PlaneIso_comp p _ _ _ _ _ _ I J) (s*r) := by
    intro U hU
    change chart p v c O (J.forward (I.forward U)) = ((s : ℂ)*(r : ℂ))*_
    rw [hJ _ (I.forward_mem _ hU),hI _ hU,_root_.mul_assoc]

private theorem phase_reverse (p v : Node) (c : TreeN) (M N : Mark c)
    (I : r173MarkingIso p v c M N) (r : Circle) (h : showsPhase p v c M N I r) :
    showsPhase p v c N M (r173PlaneIso_reverse p _ _ _ _ I) r⁻¹ := by
    intro U hU
    have hh := h (I.backward U) (I.backward_mem U hU)
    rw [I.right_inverse U hU] at hh
    change chart p v c M (I.backward U) = ((r⁻¹ : Circle) : ℂ) * chart p v c N U
    rw [hh,← _root_.mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,_root_.one_mul]

def basedPhases (p v : Node) (c : TreeN) (M : Mark c) : Subgroup Circle where
    carrier := {r | ∃ I : r173MarkingIso p v c M M, r173MarkingPath p v c M M I ∧
        showsPhase p v c M M I r}
    one_mem' := by
        refine ⟨_,.stay M,?_⟩
        intro U _
        change chart p v c M U = 1 * chart p v c M U
        rw [_root_.one_mul]
    mul_mem' := by
        rintro r s ⟨I,hI,hr⟩ ⟨J,hJ,hs⟩
        exact ⟨_,.join hJ hI,phase_join p v c M M M J I s r hs hr⟩
    inv_mem' := by
        rintro r ⟨I,hI,hr⟩
        exact ⟨_,.reverse hI,phase_reverse p v c M M I r hr⟩

theorem transfer_based (p v : Node) (c : TreeN) (M N : Mark c)
    (I : r173MarkingIso p v c M N) (hI : r173MarkingPath p v c M N I) (r : Circle)
    (hr : r ∈ basedPhases p v c N) : r ∈ basedPhases p v c M := by
    obtain ⟨q,hq⟩ := path_phase p v c M N I hI
    obtain ⟨J,hJ,hr⟩ := hr
    refine ⟨_,.join (.join hI hJ) (.reverse hI),?_⟩
    have h := phase_join p v c M N M _ _ (r*q) q⁻¹
        (phase_join p v c M N N _ _ q r hq hr) (phase_reverse p v c M N I q hq)
    rwa [_root_.mul_comm r q,← _root_.mul_assoc,inv_mul_cancel,_root_.one_mul] at h

theorem actual_rectangle (p v : Node) (c : TreeN) (M : Mark c) (es fs : List TreeN)
    (he : NodupL es) (hf : NodupL fs)
    (hl : ∀ j, InL j M.left → InL j es) (hr : ∀ j, InL j M.right → InL j fs)
    (hleft : countL M.left ≠ countL es) (hright : countL M.right ≠ countL fs)
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hn : TreeN.PathLT TreeN.zero (countL fs)) :
    Circle.exp (turn (weight M.left) (weight es) (weight M.right) (weight fs)) ∈
        basedPhases p v c M := by
    let N : Mark c := ⟨es,M.right,he,M.right_nodup,hl c M.marked,hb,M.right_pos⟩
    let O : Mark c := ⟨M.left,fs,M.left_nodup,hf,M.marked,M.left_pos,hn⟩
    let S : Mark c := ⟨es,fs,he,hf,hl c M.marked,hb,hn⟩
    obtain ⟨L,hL⟩ := r173MarkedLeft_reversible p v c M.left M.right es M.left_nodup M.right_nodup he
        M.marked hl hleft M.left_pos M.right_pos hb
    obtain ⟨R,hR⟩ := r173MarkedRight_reversible p v c M.left M.right fs M.left_nodup M.right_nodup hf
        M.marked hr hright M.left_pos M.right_pos hn
    obtain ⟨R',hR'⟩ := r173MarkedRight_reversible p v c es M.right fs he M.right_nodup hf
        (hl c M.marked) hr hright hb M.right_pos hn
    obtain ⟨L',hL'⟩ := r173MarkedLeft_reversible p v c M.left fs es M.left_nodup hf he
        M.marked hl hleft M.left_pos hn hb
    have hPL : r173MarkingPath p v c M N L := .left M N L rfl hl hleft hL
    have hPR : r173MarkingPath p v c M O R := .right M O R rfl hr hright hR
    have hPR' : r173MarkingPath p v c N S R' := .right N S R' rfl hr hright hR'
    have hPL' : r173MarkingPath p v c O S L' := .left O S L' rfl hl hleft hL'
    obtain ⟨l,hlp⟩ := path_phase p v c M N L hPL
    obtain ⟨r,hrp⟩ := path_phase p v c M O R hPR
    obtain ⟨r',hrp'⟩ := path_phase p v c N S R' hPR'
    obtain ⟨l',hlp'⟩ := path_phase p v c O S L' hPL'
    have H := rectangle_phase (weight M.left) (weight es) (weight M.right) (weight fs) l r r' l'
        (left_phase p v c M N L l hlp rfl hL)
        (right_phase p v c M O R r hrp rfl hR)
        (right_phase p v c N S R' r' hrp' rfl hR')
        (left_phase p v c O S L' l' hlp' rfl hL')
    refine ⟨_,.join (.join hPL hPR') (.reverse (.join hPR hPL')),?_⟩
    have h := phase_join p v c M S M _ _ (r'*l) (l'*r)⁻¹
        (phase_join p v c M N S L R' l r' hlp hrp')
        (phase_reverse p v c M S _ _ (phase_join p v c M O S R L' r l' hrp hlp'))
    rwa [_root_.mul_comm (l'*r)⁻¹,← div_eq_mul_inv,H] at h

private def sizeWeight (n : ℕ) : ℝ := 1 - 1/((n:ℝ)+1)

private theorem sizeWeight_pos (n : ℕ) (hn : 0 < n) : 0 < sizeWeight n := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    unfold sizeWeight
    have hh : 1/((n:ℝ)+1) < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith

private theorem sizeWeight_lt (n : ℕ) : sizeWeight n < 1 := by
    have h : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
    unfold sizeWeight
    linarith

private theorem sizeWeight_step (n : ℕ) : sizeWeight n < sizeWeight (n+1) := by
    rw [sizeWeight,sizeWeight,Nat.cast_succ]
    have h : (1:ℝ)/((n:ℝ)+1+1) < 1/((n:ℝ)+1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith

private theorem sizeWeight_limit : Tendsto sizeWeight atTop (𝓝 1) := by
    have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hR : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hN
    have hC : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    unfold sizeWeight
    simp only [one_div]
    simpa only [_root_.sub_zero] using hC.sub hR

private theorem turn_limit : Tendsto
    (fun n => turn (sizeWeight n) (sizeWeight (n+1)) (sizeWeight n) (sizeWeight (n+1)))
    atTop (𝓝 0) := by
    have h0 := sizeWeight_limit
    have h1 := h0.comp (tendsto_add_atTop_nat 1)
    have hc : Continuous (fun x : ℝ => Real.arccos (Real.sqrt x)) :=
        Real.continuous_arccos.comp Real.continuous_sqrt
    have hC (u v : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 1)) :
        Tendsto (fun n => corner (u n) (v n)) atTop (𝓝 0) := by
        have h := hc.continuousAt.tendsto.comp (hu.mul hv)
        simpa only [corner,Function.comp_def,_root_.mul_one,Real.sqrt_one,Real.arccos_one] using h
    have h := ((hC _ _ h1 h0).sub (hC _ _ h0 h0)).sub ((hC _ _ h1 h1).sub (hC _ _ h0 h1))
    simpa only [turn,_root_.sub_self,Function.comp_def] using h

theorem fixed_base_density (p v : Node) (c : TreeN) (M : Mark c) :
    closure (basedPhases p v c M : Set Circle) = Set.univ := by
    apply circle_closure_of_small_turns
    intro ε hε
    have hh := (tendsto_order.1 turn_limit).2 ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.1 hh
    let n := max k (max M.left.length M.right.length + 1)
    have hl : M.left.length < n := (Nat.lt_succ_of_le (Nat.le_max_left _ _)).trans_le (Nat.le_max_right _ _)
    have hr : M.right.length < n := (Nat.lt_succ_of_le (Nat.le_max_right _ _)).trans_le (Nat.le_max_right _ _)
    have hn : 0 < n := (Nat.zero_le _).trans_lt hl
    obtain ⟨N,hNl,hNr,I,hI⟩ := marking_extension p v c M n hl hr
    obtain ⟨es,he,hE,hEl,hne,hb⟩ := fresh_extension N.left N.left_nodup
    obtain ⟨fs,hf,hF,hFl,hnf,hd⟩ := fresh_extension N.right N.right_nodup
    have hR := actual_rectangle p v c N es fs he hf hE hF hne hnf hb hd
    rw [weight_length,weight_length,weight_length,weight_length,hEl,hFl,hNl,hNr] at hR
    have hp := turn_positive (sizeWeight n) (sizeWeight (n+1)) (sizeWeight n) (sizeWeight (n+1))
        (sizeWeight_pos n hn) (sizeWeight_step n) (sizeWeight_lt _) (sizeWeight_pos n hn)
        (sizeWeight_step n) (sizeWeight_lt _)
    exact ⟨_,hp,hk n (Nat.le_max_left _ _),transfer_based p v c M N I hI _ hR⟩

private theorem weight_mono (l k : List TreeN) (h : l.length < k.length) :
    weight l < weight k := by
    have hh : (l.length : ℝ) < k.length := by exact_mod_cast h
    have ht : (1:ℝ)/((k.length:ℝ)+1) < 1/((l.length:ℝ)+1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [weight_length,weight_length]
    linarith

theorem actual_rectangle_quantitative (p v : Node) (c : TreeN) (M : Mark c) (es fs : List TreeN)
    (he : NodupL es) (hf : NodupL fs)
    (hl : ∀ j, InL j M.left → InL j es) (hr : ∀ j, InL j M.right → InL j fs)
    (hleft : countL M.left ≠ countL es) (hright : countL M.right ≠ countL fs)
    (hb : TreeN.PathLT TreeN.zero (countL es)) (hn : TreeN.PathLT TreeN.zero (countL fs))
    (hsl : M.left.length < es.length) (hsr : M.right.length < fs.length) :
    let a := weight M.left
    let z := weight es
    let m := weight M.right
    let n := weight fs
    Circle.exp (turn a z m n) ∈ basedPhases p v c M ∧ (z-a)*(n-m)/4 ≤ turn a z m n := by
    exact ⟨actual_rectangle p v c M es fs he hf hl hr hleft hright hb hn,
        turn_lower _ _ _ _ (raw_pos M.left M.left_pos) (weight_mono _ _ hsl) (raw_lt es)
            (raw_pos M.right M.right_pos) (weight_mono _ _ hsr) (raw_lt fs)⟩

theorem phase_operator_distance (r s : Circle) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖(r : ℂ)*z - (s : ℂ)*z‖ ≤ ‖(r : ℂ)-(s : ℂ)‖) ∧
    ‖(r : ℂ)*1 - (s : ℂ)*1‖ = ‖(r : ℂ)-(s : ℂ)‖ := by
    constructor
    · intro z hz
      rw [← _root_.sub_mul,Complex.norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    · rw [_root_.mul_one,_root_.mul_one]

end
end CNNAComparison.CL37

#print axioms CNNAComparison.CL37.actual_rectangle
#print axioms CNNAComparison.CL37.fixed_base_density
#print axioms CNNAComparison.CL37.phase_operator_distance

#print axioms CNNAComparison.CL37.actual_rectangle_quantitative
