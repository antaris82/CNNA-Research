import Phase3_0202.FoilMultiChannelList
import Phase3_0201.FoilR249SiblingRotations

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

abbrev ffMCSibV (p : N) (k : TreeN) (i : Child (r248Arity k)) := r249Eval p k [] i
abbrev ffMCSibCut (p : N) (k : TreeN) (i : Child (r248Arity k)) := r249Deep p k (TreeN.succ k) [i]

private theorem ff_mc_sibling_eta (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    r249Eta p k [i] = ffMCSibV p k i := by
    rw [r249_eta_cons]
    change A p (S p _ (Z p)) (ffMCSibV p k i) = ffMCSibV p k i
    rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_mc_sibling_compressed (p : N) (k : TreeN) (i j : Child (r248Arity k)) :
    P p (r249Base p k) (P p (ffMCSibCut p k i) (ffMCSibV p k j)) =
        S p (ofQ (ffGapAdjacent k * r249Amplitude k j i.idx)) (ffMCSibV p k i) := by
    have h := r249_ancestor_action p k (TreeN.succ k)
        (TreeN.le_of_lt (TreeN.lt_succ_self _)) [] i [] (r249Amplitude k j) (r249_amp_balanced k j)
    change omegaHaarAngle p (r249Base p k) (ffMCSibCut p k i) (ffMCSibV p k j) =
        S p (ofQ (r249Coeff k (r249Amplitude k j) i []) * ofQ (r248CEnergy k (TreeN.succ k)))
            (r249Eta p k [i]) at h
    unfold omegaHaarAngle r249Coeff at h
    rw [r249_eval_fixed p k [] j,ff_mc_sibling_eta,← ofQ_mul] at h
    change P p (r249Base p k) (P p (ffMCSibCut p k i) (ffMCSibV p k j)) =
        S p (ofQ ((r249Amplitude k j i.idx * (𝟙 : QStar)) * r248CEnergy k (TreeN.succ k)))
            (ffMCSibV p k i) at h
    rw [mul_one,mul_comm (r249Amplitude k j i.idx)] at h
    have hl : ffGapAdjacent k = r248CEnergy k (TreeN.succ k) := by
        unfold ffGapAdjacent r249Lambda
        have hn : r249NormSq k TreeN.one = 𝟙 := by
            change (inv (r249P k)*inv (r249P k))*𝟘+𝟙 = 𝟙
            rw [mul_zero,zero_add]
        rw [hn,one_mul]
    rw [hl]
    exact h

def ffMCSiblingSum (p : N) (k : TreeN) (L : List (Child (r248Arity k))) (x : H p) : H p :=
    p3bFiniteLinearSum p L (fun i => P p (ffMCSibCut p k i) x) (fun _ => 𝟙)

theorem ff_mc_sibling_column (p : N) (k : TreeN) (L : List (Child (r248Arity k))) (j : Child (r248Arity k)) :
    P p (r249Base p k) (ffMCSiblingSum p k L (ffMCSibV p k j)) =
        p3bFiniteLinearSum p L (ffMCSibV p k) (fun i => ofQ (ffGapAdjacent k*r249Amplitude k j i.idx)) := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
        change P p (r249Base p k) (A p (S p 𝟙 (P p (ffMCSibCut p k i) (ffMCSibV p k j)))
            (ffMCSiblingSum p k L (ffMCSibV p k j))) =
            A p (S p (ofQ (ffGapAdjacent k*r249Amplitude k j i.idx)) (ffMCSibV p k i))
                (p3bFiniteLinearSum p L (ffMCSibV p k) (fun i => ofQ (ffGapAdjacent k*r249Amplitude k j i.idx)))
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_reminimize_add,
            ff_mc_sibling_compressed,ih]

theorem ff_mc_sibling_gram_row (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (j : Child (r248Arity k)) (hj : InL j L) (f : Child (r248Arity k) → QStar) :
    sumL L (fun i => r249Amplitude k i j.idx * f i) =
        inv (r249M k) * (r249P k*f j + -sumL L f) := by
    have ha (i : Child (r248Arity k)) : r249Amplitude k i j.idx =
        inv (r249M k)*(r249P k*pt j i + -𝟙) := by
        by_cases he : i = j
        · subst i
          rw [r249_amp_selected,pt_self,mul_one,r249_p_minus_one,
              inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) k)]
        · rw [r249_amp_other k i j (Ne.symm he),pt_ne he,mul_zero,zero_add,mul_neg,mul_one]
    calc
        _ = sumL L (fun i => inv (r249M k)*(r249P k*(pt j i*f i) + -f i)) := by
            apply sumL_congr
            intro i _
            rw [ha i,mul_assoc,right_distrib,mul_assoc (r249P k),neg_mul,one_mul]
        _ = _ := by
            rw [sumL_mul_left,sumL_add,sumL_mul_left,sumL_pt_mem hL hj,sumL_neg]

private theorem ff_mc_sibling_gain (k : TreeN) :
    ffGapAdjacent k * inv (r249M k) = (inv (r249P k)*inv (r249P k))*inv (r249P k) := by
    rw [ff_foil_adjacent_native_lambda]
    calc
        _ = (inv (r249P k)*inv (r249P k))*(inv (r249P k)*(inv (r249M k)*r249M k)) := by
            let a := PE.var o
            let b := PE.var TreeN.one
            let d := PE.var (TreeN.succ TreeN.one)
            have h : polyCheck (((a*a)*(b*a))*d) ((a*a)*(a*(d*b))) = true := by decide +kernel
            exact polyCheck_sound (ρ := lookup [inv (r249P k),r249M k,inv (r249M k)]) h
        _ = _ := by rw [inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) k),mul_one]

theorem ff_mc_sibling_compression_row (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (j : Child (r248Arity k)) (hj : InL j L) (f : Child (r248Arity k) → QStar) :
    sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)*f i) =
        ((inv (r249P k)*inv (r249P k))*inv (r249P k))*(r249P k*f j + -sumL L f) := by
    calc
        _ = sumL L (fun i => ffGapAdjacent k*(r249Amplitude k i j.idx*f i)) := by
            apply sumL_congr
            intro i _
            exact mul_assoc _ _ _
        _ = _ := by rw [sumL_mul_left,ff_mc_sibling_gram_row k L hL j hj f,← mul_assoc,ff_mc_sibling_gain]

private theorem ff_mc_list_count {ι : Type} (L : List ι) :
    sumL L (fun _ => 𝟙) = natCast (K := QStar) (Word.depth L) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
        change 𝟙 + sumL L (fun _ => 𝟙) = 𝟙 + natCast (K := QStar) (Word.depth L)
        rw [ih]

theorem ff_mc_sibling_collective_row (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (j : Child (r248Arity k)) (hj : InL j L) :
    sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)) =
        ((inv (r249P k)*inv (r249P k))*inv (r249P k))*(r249P k + -natCast (K := QStar) (Word.depth L)) := by
    have h := ff_mc_sibling_compression_row k L hL j hj (fun _ => 𝟙)
    simp only [mul_one,ff_mc_list_count] at h
    exact h

theorem ff_mc_sibling_contrast_row (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L)
    (j : Child (r248Arity k)) (hj : InL j L) (f : Child (r248Arity k) → QStar) (hz : sumL L f = 𝟘) :
    sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)*f i) =
        (inv (r249P k)*inv (r249P k))*f j := by
    rw [ff_mc_sibling_compression_row k L hL j hj f,hz,neg_zero,add_zero]
    calc
        _ = (inv (r249P k)*inv (r249P k))*((inv (r249P k)*r249P k)*f j) := by
            let a := PE.var o
            let b := PE.var TreeN.one
            let x := PE.var (TreeN.succ TreeN.one)
            have h : polyCheck (((a*a)*a)*(b*x)) ((a*a)*((a*b)*x)) = true := by decide +kernel
            exact polyCheck_sound (ρ := lookup [inv (r249P k),r249P k,f j]) h
        _ = _ := by
            have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
            rw [inv_mul_cancel' hp,one_mul]

private theorem ff_mc_projection_sum (p : N) {ι : Type} (a : OmegaHaarAnchorIndex)
    (L : List ι) (V : ι → H p) (f : ι → F) :
    P p a (p3bFiniteLinearSum p L V f) = p3bFiniteLinearSum p L (fun i => P p a (V i)) f := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p a
    | cons i L ih =>
        change P p a (A p (S p (f i) (V i)) (p3bFiniteLinearSum p L V f)) =
            A p (S p (f i) (P p a (V i))) (p3bFiniteLinearSum p L (fun j => P p a (V j)) f)
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ih]

def ffMCSiblingChart (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) : H p :=
    p3bFiniteLinearSum p L (ffMCSibV p k) (fun i => ofQ (f i))

theorem ff_mc_sibling_chart_compression (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) :
    P p (r249Base p k) (ffMCSiblingSum p k L (ffMCSiblingChart p k L f)) =
        ffMCSiblingChart p k L (fun j => sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)*f i)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold ffMCSiblingSum ffMCSiblingChart
    rw [ff_mc_projection_sum,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_congr
    intro j _
    rw [one_mul,ff_mc_projection_sum p (ffMCSibCut p k j),ff_mc_projection_sum p (r249Base p k),
        p3b_finite_linear_sum_pair]
    calc
        _ = SComplex.sumRL L (fun i => B p z (ffMCSibV p k j) *
            ofQ ((ffGapAdjacent k*r249Amplitude k i j.idx)*f i)) := by
            apply SComplex.sumRL_congr
            intro i _
            rw [ff_mc_sibling_compressed,omegaHaarCompletion_pair_scale_right]
            simp only [ofQ_mul]
            let a := PE.var o
            let b := PE.var TreeN.one
            let c := PE.var (TreeN.succ TreeN.one)
            let d := PE.var (TreeN.succ (TreeN.succ TreeN.one))
            have hc : polyCheck (a*((b*c)*d)) (d*((b*c)*a)) = true := by decide +kernel
            exact polyCheck_sound (ρ := lookup [ofQ (f i),ofQ (ffGapAdjacent k),
                ofQ (r249Amplitude k i j.idx),B p z (ffMCSibV p k j)]) hc
        _ = _ := by rw [SComplex.sumRL_mul_left,SComplex.sumRL_ofQ,mul_comm]

private theorem ff_mc_sibling_eigen_from_row (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (f : Child (r248Arity k) → QStar) (r : QStar)
    (h : ∀ j, InL j L → sumL L (fun i => (ffGapAdjacent k*r249Amplitude k i j.idx)*f i) = r*f j) :
    P p (r249Base p k) (ffMCSiblingSum p k L (ffMCSiblingChart p k L f)) =
        S p (ofQ r) (ffMCSiblingChart p k L f) := by
    rw [ff_mc_sibling_chart_compression]
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold ffMCSiblingChart
    rw [omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
        ← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr
    intro j hj
    dsimp only
    rw [h j hj,ofQ_mul,mul_assoc]

theorem ff_mc_sibling_collective_eigen (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) :
    P p (r249Base p k) (ffMCSiblingSum p k L (ffMCSiblingChart p k L (fun _ => 𝟙))) =
        S p (ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
            (r249P k + -natCast (K := QStar) (Word.depth L)))) (ffMCSiblingChart p k L (fun _ => 𝟙)) := by
    apply ff_mc_sibling_eigen_from_row
    intro j hj
    simp only [mul_one]
    exact ff_mc_sibling_collective_row k L hL j hj

theorem ff_mc_sibling_contrast_eigen (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) (hz : sumL L f = 𝟘) :
    P p (r249Base p k) (ffMCSiblingSum p k L (ffMCSiblingChart p k L f)) =
        S p (ofQ (inv (r249P k)*inv (r249P k))) (ffMCSiblingChart p k L f) := by
    apply ff_mc_sibling_eigen_from_row
    intro j hj
    exact ff_mc_sibling_contrast_row k L hL j hj f hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_sibling_compressed
#print axioms LocalStar.Rootless.ff_mc_sibling_column
#print axioms LocalStar.Rootless.ff_mc_sibling_gram_row
#print axioms LocalStar.Rootless.ff_mc_sibling_compression_row
#print axioms LocalStar.Rootless.ff_mc_sibling_collective_row
#print axioms LocalStar.Rootless.ff_mc_sibling_contrast_row
#print axioms LocalStar.Rootless.ff_mc_sibling_chart_compression
#print axioms LocalStar.Rootless.ff_mc_sibling_collective_eigen
#print axioms LocalStar.Rootless.ff_mc_sibling_contrast_eigen
