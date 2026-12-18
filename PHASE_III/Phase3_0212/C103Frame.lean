import Phase3_0212.C103Gram
-- CL-103 (claim f9f551556c074550971b4c2fa14e514d): accepted candidate file candidates/CL-103/f9f551556c074550971b4c2fa14e514d/C103Frame.lean, body verbatim; integrated as native module Phase3_0212.C103Frame; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale

theorem c103_enum_depth : (b : TreeN) → Word.depth (Child.enum b) = b
    | [] => rfl
    | c :: b => by
        change Word.depth (appL (mapL (Child.incl c) (Child.enum b)) [Child.last c b]) = c :: b
        rw [LocalStar.WordAlg.depth_appL,LocalStar.WordAlg.depth_mapL,c103_enum_depth b]
        cases c
        exact TreeN.add_one b

theorem c103_full_collective_zero (o : N) (k : TreeN) :
    ffMCSiblingChart o k (Child.enum (r248Arity k)) (fun _ => 𝟙) = Z o := by
    let L := Child.enum (r248Arity k)
    apply (omegaHaarCompletion_pair_definite _ _).mp
    rw [omegaHaarCompletion_pair_self,ff_mc_sibling_chart_energy o k L (Child.nodup_enum _),
        c103_list_count_q,c103_enum_depth]
    change ofQ (sumL L (fun _ => (𝟙 : QStar)*(inv (r249M k)*(r249P k*𝟙 + -r249P k)))) = 𝟘
    rw [mul_one,add_neg_cancel,mul_zero,mul_zero]
    have h : sumL L (fun _ => (𝟘 : QStar)) = 𝟘 := by
        rw [sumL_eq_sumList,← FinSum.sumC_eq_fold]
        exact LocalStar.sumC_eq_zero (fun _ => rfl)
    rw [h,ofQ_zero]

theorem c103_chart_translate (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) (c : QStar) :
    ffMCSiblingChart o k L (fun i => f i + c) =
      A o (ffMCSiblingChart o k L f) (S o (ofQ c) (ffMCSiblingChart o k L (fun _ => 𝟙))) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
        ← sumRL_mul_left,← sumRL_add]
    apply sumRL_congr
    intro i _
    simp only [ofQ_add,ofQ_one,one_mul,right_distrib]

theorem c103_full_resolution (o : N) (k : TreeN) (f : Child (r248Arity k) → QStar) :
    let L := Child.enum (r248Arity k)
    let x := ffMCSiblingChart o k L f
    S o (ofQ (r249P k*r249P k)) (P o (r249Base o k) (ffMCSiblingSum o k L x)) = x := by
    let L := Child.enum (r248Arity k)
    let c := -(inv (r249P k)*sumL L f)
    let g : Child (r248Arity k) → QStar := fun i => f i + c
    have hsame : ffMCSiblingChart o k L g = ffMCSiblingChart o k L f := by
        rw [c103_chart_translate,c103_full_collective_zero,
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    have hz : sumL L g = 𝟘 := by
        change sumL L (fun i => f i + c) = 𝟘
        rw [sumL_add]
        have h : sumL L (fun _ => c) = r249P k*c := by
            calc
                _ = sumL L (fun _ => (𝟙 : QStar)*c) := by
                    apply sumL_congr
                    intro i _
                    rw [one_mul]
                _ = _ := by rw [sumL_mul_right,c103_list_count_q,c103_enum_depth]
        rw [h]
        change sumL L f + r249P k * -(inv (r249P k)*sumL L f) = 𝟘
        rw [mul_neg,← mul_assoc,mul_inv_cancel' hp,one_mul,add_neg_cancel]
    change S o (ofQ (r249P k*r249P k))
      (P o (r249Base o k) (ffMCSiblingSum o k L (ffMCSiblingChart o k L f))) = _
    rw [← hsame]
    exact c103_scaled_sibling_contrast o k L (Child.nodup_enum _) g hz

def c103ScaledCuts (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (x : H o) : H o :=
    S o (ofQ (r249P k*r249P k)) (P o (r249Base o k) (ffMCSiblingSum o k L x))

def c103Effects (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (x : H o) : H o :=
    p3bFiniteLinearSum o L (ffMCSibV o k)
        (fun i => ofQ (r249M k*inv (r249P k)) * B o x (ffMCSibV o k i))

private theorem c103_scale_sum (o : N) {ι : Type} (L : List ι)
    (v : ι → H o) (f : ι → TreeR QStar) (c : TreeR QStar) :
    S o c (p3bFiniteLinearSum o L v f) = p3bFiniteLinearSum o L v (fun i => c*f i) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← sumRL_mul_left]
    apply sumRL_congr
    intro i _
    rw [mul_assoc]

private theorem c103_project_sum (o : N) {ι : Type} (L : List ι) (a : OmegaHaarAnchorIndex)
    (v : ι → H o) (f : ι → TreeR QStar) :
    P o a (p3bFiniteLinearSum o L v f) = p3bFiniteLinearSum o L (fun i => P o a (v i)) f := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero o a
    | cons i l ih =>
        change P o a (A o (S o (f i) (v i)) (p3bFiniteLinearSum o l v f)) =
            A o (S o (f i) (P o a (v i))) (p3bFiniteLinearSum o l (fun j => P o a (v j)) f)
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ih]

private theorem c103_one_cut (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) (i : Child (r248Arity k)) :
    let x := ffMCSiblingChart o k L f
    S o (ofQ (r249P k*r249P k)) (P o (r249Base o k) (P o (ffMCSibCut o k i) x)) =
        S o (ofQ (r249M k*inv (r249P k))*B o x (ffMCSibV o k i)) (ffMCSibV o k i) := by
    apply omegaHaarCompletion_pair_ext o
    intro z
    unfold ffMCSiblingChart
    rw [c103_project_sum,c103_project_sum,c103_scale_sum,p3b_finite_linear_sum_pair,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm o
            (p3bFiniteLinearSum o L (ffMCSibV o k) (fun j => ofQ (f j))),
        p3b_finite_linear_sum_pair,mul_assoc,
        mul_comm (sumRL L (fun j => ofQ (f j)*B o (ffMCSibV o k i) (ffMCSibV o k j))),
        ← mul_assoc,← sumRL_mul_left]
    apply sumRL_congr
    intro j _
    rw [mul_comm (ofQ (r249P k*r249P k)) (ofQ (f j)),mul_assoc,
        ← omegaHaarCompletion_pair_scale_right o z, c103_omitted_scaled_cut_on_sibling,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm o (ffMCSibV o k i)]
    change _ = _ * (ofQ (f j) *
        B o (r249Block o k [] (r249Amplitude k j)) (r249Eval o k [] i))
    rw [r249_eval_pair o k [] i _ (r249_amp_balanced k j),ofQ_mul]
    let a := PE.var TreeN.zero
    let b := PE.var TreeN.one
    let c := PE.var (TreeN.succ TreeN.one)
    let d := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    have h : polyCheck (a*((b*c)*d)) ((b*d)*(a*c)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (f j),ofQ (r249M k*inv (r249P k)),
        ofQ (r249Amplitude k j i.idx),B o z (ffMCSibV o k i)]) h

theorem c103_actual_cut_effects (o : N) (k : TreeN)
    (K L : List (Child (r248Arity k))) (f : Child (r248Arity k) → QStar) :
    let x := ffMCSiblingChart o k L f
    c103ScaledCuts o k K x = c103Effects o k K x := by
    dsimp only
    unfold c103ScaledCuts c103Effects ffMCSiblingSum
    apply omegaHaarCompletion_pair_ext o
    intro z
    rw [c103_project_sum,c103_scale_sum,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    apply sumRL_congr
    intro i _
    rw [mul_one,← omegaHaarCompletion_pair_scale_right,← omegaHaarCompletion_pair_scale_right,
        c103_one_cut]

theorem c103_deficit (o : N) (k : TreeN)
    (L K : List (Child (r248Arity k))) (h : NodupL (appL L K))
    (hall : ∀ i, InL i (appL L K)) (f : Child (r248Arity k) → QStar) :
    let x := ffMCSiblingChart o k (Child.enum (r248Arity k)) f
    omegaHaarCompletion_difference o x (c103ScaledCuts o k L x) = c103Effects o k K x := by
    let x := ffMCSiblingChart o k (Child.enum (r248Arity k)) f
    have hsum : x = A o (c103Effects o k L x) (c103Effects o k K x) := by
        apply omegaHaarCompletion_pair_ext o
        intro z
        have hfull : c103Effects o k (Child.enum (r248Arity k)) x = x :=
            (c103_actual_cut_effects o k _ _ f).symm.trans (c103_full_resolution o k f)
        calc
            B o z x = B o z (c103Effects o k (Child.enum (r248Arity k)) x) :=
                congrArg (B o z) hfull.symm
            _ = _ := by
                rw [omegaHaarCompletion_pair_add_right]
                unfold c103Effects
                rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← sumRL_appL]
                exact sumRL_perm (Child.nodup_enum _) h (fun i => ⟨fun _ => hall i,fun _ => Child.mem_enum _ i⟩) _
    apply omegaHaarCompletion_pair_ext o
    intro z
    change B o z (omegaHaarCompletion_difference o x (c103ScaledCuts o k L x)) = _
    rw [omegaHaarCompletion_pair_difference_right,c103_actual_cut_effects]
    calc
        _ = B o z (A o (c103Effects o k L x) (c103Effects o k K x)) + -B o z (c103Effects o k L x) :=
            congrArg (fun y => B o z y + -B o z (c103Effects o k L x)) hsum
        _ = _ := by
            rw [omegaHaarCompletion_pair_add_right,
                add_comm (B o z (c103Effects o k L x)) (B o z (c103Effects o k K x)),
                CRing.add_sub_cancel_right]

end LocalStar.Rootless
