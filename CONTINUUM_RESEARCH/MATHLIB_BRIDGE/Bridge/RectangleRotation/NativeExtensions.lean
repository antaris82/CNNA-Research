import Rootless_Global.G656HaarMarkedHolonomyFrame
import Bridge.RealEvaluation
-- CL-37 (claim 5d823bc9f35d4b77b282f6793216e9d1): accepted candidate NativeExtensions.lean, body verbatim; integrated as comparison module Bridge.RectangleRotation.NativeExtensions.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless

namespace CNNAComparison.CL37
noncomputable section

private def limitOfLabels : List TreeN → ℕ
    | [] => 0
    | x :: xs => max (count x + 1) (limitOfLabels xs)

private theorem label_lt_limit (l : List TreeN) (x : TreeN) (h : InL x l) :
    count x < limitOfLabels l := by
    induction l with
    | nil => exact False.elim h
    | cons a l ih =>
        change x = a ∨ InL x l at h
        rcases h with rfl | h
        · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
        · exact (ih h).trans_le (Nat.le_max_right _ _)

private def extend : ℕ → List TreeN → List TreeN
    | 0, l => l
    | k+1, l => path (limitOfLabels (extend k l)) :: extend k l

private theorem extend_nodup (l : List TreeN) (h : NodupL l) (k : ℕ) :
    NodupL (extend k l) := by
    induction k with
    | zero => exact h
    | succ k ih =>
        refine ⟨?_,ih⟩
        intro he
        have hbad := label_lt_limit _ _ he
        rw [count_path] at hbad
        exact (Nat.lt_irrefl _) hbad

private theorem extend_contains (l : List TreeN) (k : ℕ) (x : TreeN) (h : InL x l) :
    InL x (extend k l) := by
    induction k with
    | zero => exact h
    | succ k ih => exact Or.inr ih

private theorem extend_length (l : List TreeN) (k : ℕ) :
    (extend k l).length = l.length + k := by
    induction k with
    | zero => rfl
    | succ k ih => change (extend k l).length + 1 = _; omega

private theorem count_length (l : List TreeN) : count (countL l) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        change count (countL l) + 1 = l.length + 1
        rw [ih]

private theorem count_positive (l : List TreeN) (h : 0 < l.length) :
    TreeN.PathLT TreeN.zero (countL l) := by
    cases l with
    | nil => exact False.elim ((Nat.lt_irrefl 0) h)
    | cons a l => exact TreeN.zero_lt_succ (countL l)

theorem marking_extension (p v : OmegaNode TreeN.zero) (c : TreeN)
    (M : r173Marking c) (n : ℕ) (hl : M.left.length < n) (hr : M.right.length < n) :
    ∃ (N : r173Marking c), N.left.length = n ∧ N.right.length = n ∧
        ∃ I : r173MarkingIso p v c M N, r173MarkingPath p v c M N I := by
    let es := extend (n-M.left.length) M.left
    let fs := extend (n-M.right.length) M.right
    have he : NodupL es := extend_nodup _ M.left_nodup _
    have hf : NodupL fs := extend_nodup _ M.right_nodup _
    have hle : ∀ j, InL j M.left → InL j es := extend_contains _ _
    have hrf : ∀ j, InL j M.right → InL j fs := extend_contains _ _
    have hn0 : 0 < n := Nat.zero_le _ |>.trans_lt hl
    have hlenE : es.length = n := (extend_length _ _).trans (Nat.add_sub_of_le hl.le)
    have hlenF : fs.length = n := (extend_length _ _).trans (Nat.add_sub_of_le hr.le)
    have hpE := count_positive es (hlenE ▸ hn0)
    have hpF := count_positive fs (hlenF ▸ hn0)
    have hneL : countL M.left ≠ countL es := by
        intro h
        have hh := congrArg count h
        rw [count_length,count_length,hlenE] at hh
        exact hl.ne hh
    have hneR : countL M.right ≠ countL fs := by
        intro h
        have hh := congrArg count h
        rw [count_length,count_length,hlenF] at hh
        exact hr.ne hh
    let O : r173Marking c := ⟨es,M.right,he,M.right_nodup,hle c M.marked,hpE,M.right_pos⟩
    let N : r173Marking c := ⟨es,fs,he,hf,hle c M.marked,hpE,hpF⟩
    obtain ⟨L,hL⟩ := r173MarkedLeft_reversible p v c M.left M.right es M.left_nodup M.right_nodup he
        M.marked hle hneL M.left_pos M.right_pos hpE
    obtain ⟨R,hR⟩ := r173MarkedRight_reversible p v c es M.right fs he M.right_nodup hf
        (hle c M.marked) hrf hneR hpE M.right_pos hpF
    have hLP : r173MarkingPath p v c M O L := .left M O L rfl hle hneL hL
    have hRP : r173MarkingPath p v c O N R := .right O N R rfl hrf hneR hR
    exact ⟨N,hlenE,hlenF,_,.join hLP hRP⟩

theorem fresh_extension (l : List TreeN) (hl : NodupL l) :
    ∃ e : List TreeN, NodupL e ∧ (∀ j, InL j l → InL j e) ∧ e.length = l.length+1 ∧
        countL l ≠ countL e ∧ TreeN.PathLT TreeN.zero (countL e) := by
    let e := extend 1 l
    have hh : e.length = l.length+1 := extend_length l 1
    refine ⟨e,extend_nodup l hl 1,extend_contains l 1,hh,?_,count_positive e (by omega)⟩
    intro he
    have ht := congrArg count he
    rw [count_length,count_length] at ht
    omega

end
end CNNAComparison.CL37

#print axioms CNNAComparison.CL37.marking_extension

#print axioms CNNAComparison.CL37.fresh_extension
