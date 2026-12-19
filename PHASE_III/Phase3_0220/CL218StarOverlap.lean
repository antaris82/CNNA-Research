import Phase3_0050.EdgeProfiles
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source candidates/CL-218/38478761abf844c7b46ccdbe631ab090/StarOverlapDraft.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218StarOverlap.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.StarOverlap
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "C" => r164EdgeCoord

theorem block_root (v : N) (d : TreeN) (i : Child (r248Arity d))
    (a : TreeN → QStar) (ha : FinSum.sumC (r248Arity d) (fun j => a j.idx) = 𝟘) :
    C v (r249Block v d [] a) (v,i.idx) = -ofQ (a i.idx * (𝟙 + -inv (r249P d))) := by
    rw [r164EdgeCoord_drop]
    unfold omegaRealEdgeDrop
    have hh := fun z => r248_root_pinned d v z a ha
    change (omegaHaarNamedEnergyCompletion_pinned v
        (r228Block v ⟨v,d⟩ [] a)).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned v
        (r228Block v ⟨v,d⟩ [] a)).potential (omegaStep TreeN.zero v i.idx) = _
    rw [hh,hh]
    have hz : r248Mode d v a v = 𝟘 := omegaShiftedHaarMode_root _ _ _
    have ht := r248_mode_path d v a i [] []
    change r248Mode d v a (omegaStep TreeN.zero v i.idx) =
        a i.idx * (𝟙 + -(inv (natCast (r248Arity d)) * 𝟙)) at ht
    rw [ht,hz,mul_one,ofQ_zero,zero_add]

theorem block_off (v : N) (d : TreeN) (i : Child (r248Arity d))
    (w : R248Word d) (hw : [] ≠ w)
    (a : TreeN → QStar) (ha : FinSum.sumC (r248Arity d) (fun j => a j.idx) = 𝟘) :
    C v (r249Block v d w a) (v,i.idx) = 𝟘 := by
    have hf : P v (r249Deep v d d w) (r249Block v d w a) = r249Block v d w a :=
      r249_block_below_fixed v d d (TreeN.le_refl _) w [] a ha
    rw [← hf,r164EdgeCoord_drop]
    apply omegaHaarCompletion_reminimize_omittedEdge_zero
    intro n hn
    have hx := r227_cut_parent_in_cone _ _ n _ hn
    obtain ⟨s,hs⟩ := (omegaSelectedCone_iff_suffix TreeN.zero v w []).mp hx
    cases s with
    | nil => exact hw hs
    | cons h t => cases hs

theorem edge_projection (v : N) (d : TreeN) (i : Child (r248Arity d)) :
    P v (r249Base v d) (r163EdgeUnit v (v,i.idx)) =
      S v (-ofQ (𝟙 + -inv (r249P d))) (r249Eval v d [] i) := by
    apply (omegaHaarCompletion_difference_zero_iff v _ _).mp
    apply r249_zero_of_block_orth v d
    · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_reminimize_scale,r249_eval_fixed]
    · intro w a ha
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_reminimize_selfAdjoint, r228_block_fixed v (r249Base v d) w a,
        omegaHaarCompletion_pair_comm v (r163EdgeUnit v (v,i.idx))]
      change C v (r249Block v d w a) (v,i.idx) +
          -(-ofQ (𝟙 + -inv (r249P d)) * B v (r249Eval v d [] i) (r249Block v d w a)) = 𝟘
      cases w with
      | nil =>
        rw [block_root v d i a ha,omegaHaarCompletion_pair_comm,r249_eval_pair v d [] i a ha,
           ofQ_mul,mul_comm (ofQ (a i.idx)),neg_mul,add_neg_cancel]
      | cons j u =>
        have hw : [] ≠ j::u := by intro hf; cases hf
        rw [block_off v d i (j::u) hw a ha, r249_eval_block_off v d [] (j::u) i a ha hw,
          mul_zero,neg_zero,add_zero]

theorem edge_read (o v : N) (d : TreeN) (i : Child (r248Arity d)) (x : H o) :
    C o (P o (r249Base v d) x) (v,i.idx) =
      -ofQ (𝟙 + -inv (r249P d)) * B o x (R v o (r249Eval v d [] i)) := by
    have he : R v o (r163EdgeUnit v (v,i.idx)) = r163EdgeUnit o (v,i.idx) := by
      apply omegaHaarCompletion_pair_ext o
      intro z
      have hh := r252_rebase_pair v o (R o v z) (r163EdgeUnit v (v,i.idx))
      rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
        r163EdgeUnit_pair,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_edgeDrop] at hh
      rw [hh,r163EdgeUnit_pair]
    rw [r164EdgeCoord,omegaHaarCompletion_reminimize_selfAdjoint,← he,
      ← omegaHaarCompletion_reminimize_rebase,edge_projection,omegaHaarCompletion_rebase_scale,
      omegaHaarCompletion_pair_scale_right]

def childMode (o : N) (b d : TreeN) (c : Child (r248Arity b)) (i : Child (r248Arity d)) : H o :=
    let v := omegaStep TreeN.zero o c.idx
    R v o (r249Eval v d [] i)

def cross (o : N) (b d : TreeN) (c : Child (r248Arity b)) (i : Child (r248Arity d)) : TreeR QStar :=
    B o (r249Eta o b [c]) (childMode o b d c i)

theorem cross_of_edge (o : N) (b d : TreeN) (c : Child (r248Arity b))
    (i : Child (r248Arity d)) (k : QStar)
    (he : C o (p3bPathProjection o b d [c]) (omegaStep TreeN.zero o c.idx,i.idx) =
        ofQ (-(𝟙 + -inv (r249P d)) * k)) :
    cross o b d c i = ofQ k := by
    have hn : ofQ (-(𝟙 + -inv (r249P d))) ≠ 𝟘 := by
      intro h
      rw [← ofQ_zero] at h
      have hh := congrArg (fun z : QStar => -z) (TreeR.ofQ_injective h)
      change -(-(𝟙 + -inv (r249P d))) = -𝟘 at hh
      rw [neg_neg,neg_zero] at hh
      exact omegaNoteArity_branching_den_ne_zero d hh
    apply TreeR.mul_left_cancel_of_ne hn
    rw [← ofQ_mul, ← he, ofQ_neg]
    exact (edge_read o (omegaStep TreeN.zero o c.idx) d i (r249Eta o b [c])).symm

theorem fresh_factor (b d : TreeN) :
    -(𝟙 + -inv (r249P d)) * -r248Constant b d =
      r249M b * inv (r249P b) * inv (r249P d) := by
    rw [neg_mul_neg,mul_comm,left_distrib,mul_one,mul_neg]
    exact p3az_profile_factor b d

theorem gap_factor (b d : TreeN) :
    r248CEnergy b d = r248Constant b d * ((r249P d + -r249P b) * inv (r249P b)) := by
    change inv (r249P b) * inv (r249P b) * (r249M b * ((r249P d + -r249P b) * inv (r249M d))) =
      (r249M b * inv (r249P b) * inv (r249M d)) * ((r249P d + -r249P b) * inv (r249P b))
    rw [mul_left_comm _ (r249M b),mul_assoc (r249M b * inv (r249P b)),mul_assoc (r249M b),
      mul_assoc (inv (r249P b)),mul_comm (inv (r249M d)),mul_comm (r249P d + -r249P b) (inv (r249P b)),
      mul_assoc (inv (r249P b))]

theorem old_factor (b d : TreeN) :
    -(𝟙 + -inv (r249P d)) * r248CEnergy b d =
      r249M b * inv (r249P b) * (inv (r249P d) + -inv (r249P b)) := by
    have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
    have hq : r249P d ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ d)
    have hh := fresh_factor b d
    rw [mul_neg] at hh
    have hn := congrArg (fun z : QStar => -z) hh
    change -(-(_ * _)) = -_ at hn
    rw [neg_neg] at hn
    rw [gap_factor,← mul_assoc,hn,neg_mul,mul_assoc,← mul_neg]
    rw [right_distrib,neg_mul,TField.mul_inv_cancel' hp,left_distrib,mul_neg (inv (r249P d)),mul_one,← mul_assoc (inv (r249P d)),
        TField.inv_mul_cancel' hq,one_mul,neg_add,neg_neg,add_comm]

theorem one_norm (b : TreeN) (c : Child (r248Arity b)) :
    r249NormSq b (Word.depth [c]) = 𝟙 := by
    change (inv (r249P b)*inv (r249P b))*𝟘+𝟙 = 𝟙
    rw [mul_zero,zero_add]

theorem cross_fresh (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (i : Child (r248Arity d)) (hi : ¬ TreeN.PathLT i.idx (r248Arity b)) :
    cross o b d c i = ofQ (-r248Constant b d) := by
    apply cross_of_edge
    rw [fresh_factor]
    have he := p3az_root_extra_edge o b d hd [c] i hi
    rw [one_norm,one_mul] at he
    exact he

theorem cross_old (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (i : Child (r248Arity d)) (hi : TreeN.PathLT i.idx (r248Arity b)) :
    cross o b d c i = ofQ (r248CEnergy b d) := by
    apply cross_of_edge
    rw [old_factor]
    have he := p3az_pure_edge_closed o b d hd [c] [] ⟨i.idx,hi⟩
    rw [one_norm,one_mul] at he
    change _ = ofQ (r249M b * inv (r249P b) *
      (inv (r249P d) * 𝟙 + -(inv (r249P b) * 𝟙))) at he
    rw [mul_one,mul_one] at he
    exact he

theorem square_ratio (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (i j : Child (r248Arity d))
    (hi : TreeN.PathLT i.idx (r248Arity b)) (hj : ¬ TreeN.PathLT j.idx (r248Arity b)) :
    ofQ (r249P b * r249P b) * (cross o b d c i * cross o b d c i) =
      ofQ ((r249P d + -r249P b) * (r249P d + -r249P b)) *
        (cross o b d c j * cross o b d c j) := by
    have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
    have h : r249P b * r248CEnergy b d = (r249P d + -r249P b) * r248Constant b d := by
      rw [gap_factor,mul_left_comm,mul_comm (r249P d + -r249P b) (inv (r249P b)),
        ← mul_assoc (r249P b),TField.mul_inv_cancel' hp,one_mul,mul_comm]
    rw [cross_old o b d hd c i hi,cross_fresh o b d hd c j hj,
        ← ofQ_mul,← ofQ_mul,← ofQ_mul,← ofQ_mul,neg_mul_neg,mul_mul_mul_comm,h,
        mul_mul_mul_comm (r249P d + -r249P b)]

theorem sum_const (z : QStar) : (k : TreeN) →
    sumL (Child.enum k) (fun _ => z) = natCast k * z
    | [] => by change 𝟘 = 𝟘 * z; rw [zero_mul]
    | a :: k => by
      change sumL (appL (mapL (Child.incl a) (Child.enum k)) [Child.last a k]) (fun _ => z) =
        (𝟙 + natCast k) * z
      rw [sumL_appL,FTree.sumL_mapL,sum_const z k,right_distrib,one_mul,add_comm]
      change (z + 𝟘) + _ = _
      rw [add_zero]

theorem pair_sum (o : N) (b : TreeN) (x : H o) (u : Child (r248Arity b) → H o)
    (f : Child (r248Arity b) → QStar) (hf : ∀ i, B o x (u i) = ofQ (f i))
    (l : List (Child (r248Arity b))) :
    B o x (p3bFiniteLinearSum o l u (fun _ => 𝟙)) = ofQ (sumL l f) := by
    induction l with
    | nil =>
      change B o x (omegaHaarCompletion_zero o) = ofQ 𝟘
      rw [omegaHaarCompletion_pair_zero_right,ofQ_zero]
    | cons i l ih =>
      change B o x (omegaHaarCompletion_add o (S o 𝟙 (u i))
        (p3bFiniteLinearSum o l u (fun _ => 𝟙))) = ofQ (f i + sumL l f)
      rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_pair_add_right,hf,ih,ofQ_add]

def liftChild (b d : TreeN) (hd : TreeN.PathLE b d) (i : Child (r248Arity b)) : Child (r248Arity d) :=
    ⟨i.idx,TreeN.lt_of_lt_of_le i.lt (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hd))⟩

def oldSum (o : N) (b d : TreeN) (hd : TreeN.PathLE b d) (c : Child (r248Arity b)) : H o :=
    p3bFiniteLinearSum o (Child.enum (r248Arity b))
      (fun i => childMode o b d c (liftChild b d hd i)) (fun _ => 𝟙)

theorem gram (o : N) (b d : TreeN) (c : Child (r248Arity b)) (i j : Child (r248Arity d)) :
    B o (childMode o b d c i) (childMode o b d c j) = ofQ (r249Amplitude d i j.idx) := by
    unfold childMode
    rw [r252_rebase_pair]
    exact r249_eval_pair _ d [] j (r249Amplitude d i) (r249_amp_balanced d i)

theorem old_row (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (j : Child (r248Arity d)) (hj : TreeN.PathLT j.idx (r248Arity b)) :
    B o (childMode o b d c j) (oldSum o b d hd c) =
      ofQ (inv (r249M d) * (r249P d + -r249P b)) := by
    let a : Child (r248Arity b) := ⟨j.idx,hj⟩
    have hh (i : Child (r248Arity b)) :
        B o (childMode o b d c j) (childMode o b d c (liftChild b d hd i)) =
          ofQ (inv (r249M d) * (r249P d * (pt a i * 𝟙) + -𝟙)) := by
      rw [gram,mul_one]
      by_cases he : i = a
      · subst i
        have heq : liftChild b d hd a = j := Child.ext rfl
        rw [heq,r249_amp_selected,pt_self,mul_one,r249_p_minus_one,
          TField.inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) d)]
      · have hne : liftChild b d hd i ≠ j := fun h => he (Child.ext (congrArg (@Child.idx (r248Arity d)) h))
        rw [r249_amp_other d j _ hne,pt_ne he,mul_zero,zero_add,mul_neg,mul_one]
    rw [oldSum,pair_sum o b _ _ (fun i => inv (r249M d) * (r249P d * (pt a i * 𝟙) + -𝟙)) hh,
      sumL_mul_left,sumL_sub,sumL_mul_left,sumL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ a),
      sum_const,mul_one,mul_one]

theorem fresh_row (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (j : Child (r248Arity d)) (hj : ¬ TreeN.PathLT j.idx (r248Arity b)) :
    B o (childMode o b d c j) (oldSum o b d hd c) =
      ofQ (r249P b * -inv (r249M d)) := by
    have hh (i : Child (r248Arity b)) :
        B o (childMode o b d c j) (childMode o b d c (liftChild b d hd i)) =
          ofQ (-inv (r249M d)) := by
      have hne : liftChild b d hd i ≠ j := by
        intro he
        apply hj
        rw [← he]
        exact i.lt
      rw [gram,r249_amp_other d j _ hne]
    rw [oldSum,pair_sum o b _ _ (fun _ => -inv (r249M d)) hh,sum_const]

theorem sum_norm (o : N) (b d : TreeN) (hd : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    B o (oldSum o b d hd c) (oldSum o b d hd c) =
      ofQ (r249P b * (inv (r249M d) * (r249P d + -r249P b))) := by
    have hh (i : Child (r248Arity b)) :
        B o (oldSum o b d hd c) (childMode o b d c (liftChild b d hd i)) =
          ofQ (inv (r249M d) * (r249P d + -r249P b)) := by
      rw [omegaHaarCompletion_pair_comm,old_row o b d hd c _ i.lt]
    exact (pair_sum o b (oldSum o b d hd c) (fun i => childMode o b d c (liftChild b d hd i))
      (fun _ => inv (r249M d) * (r249P d + -r249P b)) hh (Child.enum (r248Arity b))).trans
      (congrArg ofQ (sum_const _ _))

def visible (o : N) (b d : TreeN) (hd : TreeN.PathLE b d) (c : Child (r248Arity b)) : H o :=
    S o (ofQ (r249M b * inv (r249P b) * inv (r249P b))) (oldSum o b d hd c)

theorem visible_cross (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (j : Child (r248Arity d)) :
    B o (visible o b d hd c) (childMode o b d c j) = cross o b d c j := by
    rw [visible,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm]
    by_cases hj : TreeN.PathLT j.idx (r248Arity b)
    · rw [old_row o b d hd c j hj,cross_old o b d hd c j hj,← ofQ_mul,gap_factor]
      change ofQ _ = ofQ (((r249M b * inv (r249P b)) * inv (r249M d)) *
        ((r249P d + -r249P b) * inv (r249P b)))
      rw [mul_mul_mul_comm,mul_comm (inv (r249P b)) (r249P d + -r249P b)]
    · have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
      rw [fresh_row o b d hd c j hj,cross_fresh o b d hd c j hj,← ofQ_mul,← mul_assoc,
        mul_assoc (r249M b * inv (r249P b)),TField.inv_mul_cancel' hp,mul_one,mul_neg]
      rfl

theorem projected_cross (o : N) (b d : TreeN) (c : Child (r248Arity b)) (j : Child (r248Arity d)) :
    B o (p3bPathProjection o b d [c]) (childMode o b d c j) = cross o b d c j := by
    have hf : P o (r249Deep o b d [c]) (childMode o b d c j) = childMode o b d c j := by
      let v := omegaStep TreeN.zero o c.idx
      change P o (r249Base v d) (R v o (r249Eval v d [] j)) = _
      rw [← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]
      rfl
    rw [p3bPathProjection,omegaHaarCompletion_reminimize_selfAdjoint,hf]
    rfl

theorem residual_orthogonal (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) (j : Child (r248Arity d)) :
    B o (omegaHaarCompletion_difference o (p3bPathProjection o b d [c]) (visible o b d hd c))
      (childMode o b d c j) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_left,projected_cross,visible_cross,add_neg_cancel]

theorem visible_fraction (o : N) (b d : TreeN) (hd : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    B o (visible o b d hd c) (visible o b d hd c) =
      ofQ (r249M b * inv (r249P b)) *
        B o (p3bPathProjection o b d [c]) (p3bPathProjection o b d [c]) := by
    have hh (i : Child (r248Arity b)) :
        B o (visible o b d hd c) (childMode o b d c (liftChild b d hd i)) =
          ofQ (r248CEnergy b d) :=
      (visible_cross o b d hd c _).trans (cross_old o b d hd c _ i.lt)
    have hsum : B o (visible o b d hd c) (oldSum o b d hd c) =
        ofQ (r249P b * r248CEnergy b d) :=
      (pair_sum o b (visible o b d hd c) (fun i => childMode o b d c (liftChild b d hd i))
        (fun _ => r248CEnergy b d) hh (Child.enum (r248Arity b))).trans
        (congrArg ofQ (sum_const _ _))
    have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
    change B o (visible o b d hd c) (S o _ (oldSum o b d hd c)) = _
    rw [omegaHaarCompletion_pair_scale_right,hsum,p3d_actual_projection_profile o b d hd,
      one_norm,ofQ_one,omegaHaarCompletion_scale_one,r249_profile_self,← ofQ_mul,← ofQ_mul,
      ← mul_assoc,mul_assoc (r249M b * inv (r249P b)),TField.inv_mul_cancel' hp,mul_one]

end LocalStar.Rootless.StarOverlap
