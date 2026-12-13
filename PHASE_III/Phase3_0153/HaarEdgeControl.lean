import Phase3_0104.MixedWitness
import Phase3_0152.StrongPrimitiveSeed
import Phase3_0152.PrimitiveWordEval
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "b" => TreeN.zero
local notation "f" => TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))
local notation "c" => p3daBinaryChild
local notation "a" => r249Base
local notation "Qₙ" => r249Deep
local notation "e" => fun o => p3daBinaryMode o []
local notation "ip" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Neg" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize

theorem p3hr_quarter (j : Child (r248Arity b)) :
    r249CL b f [c,j] = r247L4 := cnnaMixedBinarySixAngle

theorem p3hr_normalizer (j : Child (r248Arity b)) :
    r249CN b f [c,j] = r247N4 := by
    have h : r249Lambda b f (Word.depth [c,j]) = r240LambdaQ6 :=
        TreeR.ofQ_injective (p3hr_quarter j)
    unfold r249CN r247N4
    rw [h]

theorem p3hr_commutes (o : N) (j : Child (r248Arity b)) (X : H o) :
    omegaHaarCompletion_reminimize o (a o b)
      (r247I o (a o b) (Qₙ o b (f) [c,j]) r247Three X) =
    r247I o (a o b) (Qₙ o b (f) [c,j]) r247Three
      (omegaHaarCompletion_reminimize o (a o b) X) := by
    apply r247_three_commutes_P
    intro V
    have hh := r249C_path_poly o b (f)
        (TreeN.zero_le _) c [j] V
    rw [p3hr_quarter j] at hh
    exact hh

theorem p3hr_spectral (o : N) (j : Child (r248Arity b)) (X : H o)
    (hx : omegaHaarCompletion_reminimize o (a o b) X = X) :
    let a₀ := a o b
    let d := Qₙ o b (f) [c,j]
    r247I o a₀ d r247Three X = omegaHaarCompletion_add o
      (omegaHaarCompletion_neg o (r247E0 o a₀ d r247L4 r247N4 X))
      (omegaHaarCompletion_add o (r247Emid o a₀ d r247L4 r247N4 X) (r247E1 o a₀ d r247L4 r247N4 X)) := by
    intro a₀ d
    have hp : ∀ X : R174Vector o, r228AnglePoly o a₀ d r247L4 X = omegaHaarCompletion_zero o := by
        intro V
        have hh := r249C_path_poly o b (f)
            (TreeN.zero_le _) c [j] V
        rw [p3hr_quarter j] at hh
        exact hh
    let zz := r247E0 o a₀ d r247L4 r247N4 X
    let M₀ := r247Emid o a₀ d r247L4 r247N4 X
    let O := r247E1 o a₀ d r247L4 r247N4 X
    have hz : OmegaHaarAngleMode o a₀ d 𝟘 zz := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_zero_eigen o _ _ _ _ hp r247_normalizes_four X⟩
    have hm : OmegaHaarAngleMode o a₀ d r247L4 M₀ := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_middle_eigen o _ _ _ _ hp X⟩
    have ho : OmegaHaarAngleMode o a₀ d 𝟙 O := ⟨r247_quad_fixed o _ _ _ _ _ X hx,
      r247_E_one_eigen o _ _ _ _ hp X⟩
    have hs : omegaHaarCompletion_add o zz (omegaHaarCompletion_add o M₀ O) = X :=
        r247_E_sum o _ _ _ _ X
    have he := congrArg (r247I o a₀ d r247Three) hs
    change r247I o a₀ d r247Three (omegaHaarCompletion_add o zz (omegaHaarCompletion_add o M₀ O)) = _ at he
    rw [r247_iter_add_vec,r247_iter_add_vec,r247_three_zero_mode o a₀ d zz hz,
        r247_three_quarter_mode o a₀ d M₀ hm,r247_three_one_mode o a₀ d O ho] at he
    exact he.symm

def p3hrFive (o : N) (j : Child (r248Arity b)) (x : H o) : H o :=
    let F := omegaHaarCompletion_reflection o
    let q := Qₙ o b f [c,j]
    let p := a o b
    F q (F p (F q (F p (F q x))))

theorem p3hr_five_eval (o : N) (j : Child (r248Arity b)) (x : H o)
    (hx : P o (a o b) x = x) :
    p3hrFive o j x = r247I o (a o b) (Qₙ o b f [c,j]) r247Three x := by
    let a₀ := a o b
    let q := Qₙ o b f [c,j]
    have h := p3hr_commutes o j x
    rw [hx] at h
    have hh := r234_reflection_fixed o a₀ (r247I o a₀ q r247Three x) h
    change omegaHaarCompletion_reflection o a₀ (omegaHaarCompletion_reflection o a₀ (p3hrFive o j x)) =
        r247I o a₀ q r247Three x at hh
    rw [omegaHaarCompletion_reflection_involution] at hh
    exact hh

theorem p3hr_five_root (o : N) (j : Child (r248Arity b)) :
    p3hrFive o j (e o) =
       D o (S o (omegaRealTwo * (r249CK b [c,j] * ip o (e o) (r249Eta o b [c,j])))
           (r249Eta o b [c,j])) (e o) := by
    let a₀ := a o b
    let q := Qₙ o b f [c,j]
    let η := r249Eta o b [c,j]
    let u := e o
    let z := r247E0 o a₀ q r247L4 r247N4 u
    let m := r247Emid o a₀ q r247L4 r247N4 u
    let v := r247E1 o a₀ q r247L4 r247N4 u
    have hf := r249C_block_ancestor o b f (TreeN.zero_le _) [c] j [] _ (r249_amp_balanced b c)
    have hη := r249_eta_eigen o b f (TreeN.zero_le _) [c,j]
    change omegaHaarAngle o (a o b) (Qₙ o b f [c,j]) η = S o (r249CL b f [c,j]) η at hη
    rw [p3hr_quarter] at hη
    have hv : v = Z o := r247C_E1_on_feed o a₀ q r247L4 r247N4 _ u η hf.1 hη
    have hu := r247_E_sum o a₀ q r247L4 r247N4 u
    change A o z (A o m v) = u at hu
    rw [hv,omegaHaarCompletion_add_zero] at hu
    have hroot := p3hr_five_eval o j u (p3da_binary_mode_fixed o [])
    rw [p3hr_spectral o j u (p3da_binary_mode_fixed o [])] at hroot
    change p3hrFive o j u = A o (Neg o z) (A o m v) at hroot
    rw [hv,omegaHaarCompletion_add_zero] at hroot
    have hm := r249C_path_rank_one o b f (TreeN.zero_lt_succ _) c [j] u
    rw [p3hr_quarter j,p3hr_normalizer j] at hm
    change m = _ at hm
    rw [← omegaHaarCompletion_scale_mul, ← hm]
    rw [hroot]
    change A o (Neg o z) m = D o (S o omegaRealTwo m) u
    rw [← hu]
    apply omegaHaarCompletion_pair_ext o
    intro w
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaRealTwo_mul_eq_add,neg_add]
    rw [add_assoc, ← add_assoc (ip o w m) (-(ip o w z)), add_comm (ip o w m) (-(ip o w z)),
        add_assoc,add_neg_cancel,add_zero,add_comm]

theorem p3hr_five_involution (o : N) (j : Child (r248Arity b)) (x : H o) :
    p3hrFive o j (p3hrFive o j x) = x := by
    unfold p3hrFive
    dsimp only
    rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution,
        omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution,
        omegaHaarCompletion_reflection_involution]

theorem p3hr_five_pair (o : N) (j : Child (r248Arity b)) (x y : H o) :
    ip o (p3hrFive o j x) (p3hrFive o j y) = ip o x y := by
    unfold p3hrFive
    dsimp only
    rw [omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
        omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair,
        omegaHaarCompletion_reflection_pair]

theorem p3hr_five_selfAdjoint (o : N) (j : Child (r248Arity b)) (x y : H o) :
    ip o (p3hrFive o j x) y = ip o x (p3hrFive o j y) := by
    have h := p3hr_five_pair o j x (p3hrFive o j y)
    rw [p3hr_five_involution] at h
    exact h

theorem p3hr_five_difference (o : N) (j : Child (r248Arity b)) (x y : H o) :
    p3hrFive o j (D o x y) = D o (p3hrFive o j x) (p3hrFive o j y) := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_comm o w, p3hr_five_selfAdjoint,
        omegaHaarCompletion_pair_difference_left, ← p3hr_five_selfAdjoint,
        ← p3hr_five_selfAdjoint, omegaHaarCompletion_pair_comm o (p3hrFive o j x) w,
        omegaHaarCompletion_pair_comm o (p3hrFive o j y) w, omegaHaarCompletion_pair_difference_right]

theorem p3hr_five_zero (o : N) (j : Child (r248Arity b)) :
    p3hrFive o j (Z o) = Z o := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_comm o w, p3hr_five_selfAdjoint,
        omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_right]

def p3hrEdge (o : N) (j : Child (r248Arity b)) (x : H o) : H o :=
    p3hrFive o j (p3ssMirror o (p3hrFive o j (p3ssMirror o x)))

theorem p3hr_edge_fixed (o : N) (j : Child (r248Arity b)) (x : H o)
    (hx : ip o x (e o) = 𝟘) (hy : ip o x (p3hrFive o j (e o)) = 𝟘) :
    p3hrEdge o j x = x := by
    have h : ip o (D o (Z o) (p3hrFive o j x)) (e o) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_zero_left,
            p3hr_five_selfAdjoint,hy,neg_zero,add_zero]
    unfold p3hrEdge
    rw [p3ss_root_mirror o x,hx,mul_zero,omegaHaarCompletion_scale_zero,
        p3hr_five_difference,p3hr_five_zero,p3ss_root_mirror,h,mul_zero,
        omegaHaarCompletion_scale_zero,p3hr_five_difference,p3hr_five_zero,
        p3hr_five_difference,p3hr_five_zero,p3hr_five_involution]
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,zero_add,zero_add,neg_neg]

theorem p3hr_eta_plane (o : N) (j : Child (r248Arity b)) :
    r249Eta o b [c,j] =
        A o (S o (TreeR.ofQ (inv (r249P b)) * TreeR.ofQ (r249Amplitude b j b)) (e o))
            (p3daBinaryMode o [j]) := by
    rw [r249_eta_cons,r249_eta_cons]
    change A o (S o (TreeR.ofQ (inv (r249P b))) (A o (S o (TreeR.ofQ (inv (r249P b))) (Z o))
        (r249Eval o b [] j))) (p3daBinaryMode o [j]) = _
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    change A o (S o (TreeR.ofQ (inv (r249P b))) (r249Block o b [] (r249Amplitude b j))) _ = _
    rw [p3da_binary_block_line o [] _ (r249_amp_balanced b j),omegaHaarCompletion_scale_mul]

theorem p3hr_edge_fixes_haar_complement (o : N) (j : Child (r248Arity b)) (x : H o)
    (hx : ip o x (e o) = 𝟘) (hy : ip o x (p3daBinaryMode o [j]) = 𝟘) :
    p3hrEdge o j x = x := by
    apply p3hr_edge_fixed o j x hx
    have ht : ip o x (r249Eta o b [c,j]) = 𝟘 := by
        rw [p3hr_eta_plane,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            hx,hy,mul_zero,add_zero]
    rw [p3hr_five_root,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        hx,ht,mul_zero,neg_zero,add_zero]

def p3hrEdgeLetters (o : N) (j : Child (r248Arity b)) : List OmegaHaarAnchorIndex :=
    let m := [Qₙ o b b [cnnaBinaryOne], Qₙ o b b [c], a o b]
    let q := Qₙ o b f [c,j]
    let w := [q,a o b,q,a o b,q]
    m ++ w ++ m ++ w

theorem p3hr_edge_count (o : N) (j : Child (r248Arity b)) :
    (p3hrEdgeLetters o j).length = 16 := rfl

theorem p3hr_edge_eval (o : N) (j : Child (r248Arity b)) (x : H o) :
    p3psWord o (p3hrEdgeLetters o j) x = p3hrEdge o j x := rfl

theorem p3hr_word_rebase (p t : N) (xs : List OmegaHaarAnchorIndex) (x : H p) :
    omegaHaarCompletion_rebase p t (p3psWord p xs x) =
        p3psWord t xs (omegaHaarCompletion_rebase p t x) := by
    induction xs generalizing x with
    | nil => rfl
    | cons h xs ih =>
        change omegaHaarCompletion_rebase p t (p3psWord p xs (omegaHaarCompletion_reflection p h x)) =
            p3psWord t xs (omegaHaarCompletion_reflection t h (omegaHaarCompletion_rebase p t x))
        rw [ih,omegaHaarCompletion_reflection_rebase]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3hr_quarter
#print axioms LocalStar.Rootless.p3hr_commutes
#print axioms LocalStar.Rootless.p3hr_spectral
#print axioms LocalStar.Rootless.p3hr_five_eval
#print axioms LocalStar.Rootless.p3hr_five_root

#print axioms LocalStar.Rootless.p3hr_five_involution
#print axioms LocalStar.Rootless.p3hr_five_pair
#print axioms LocalStar.Rootless.p3hr_five_selfAdjoint
#print axioms LocalStar.Rootless.p3hr_five_difference
#print axioms LocalStar.Rootless.p3hr_five_zero
#print axioms LocalStar.Rootless.p3hr_edge_fixed

#print axioms LocalStar.Rootless.p3hr_normalizer
#print axioms LocalStar.Rootless.p3hr_edge_count
#print axioms LocalStar.Rootless.p3hr_edge_eval
#print axioms LocalStar.Rootless.p3hr_word_rebase

#print axioms LocalStar.Rootless.p3hr_eta_plane
#print axioms LocalStar.Rootless.p3hr_edge_fixes_haar_complement
