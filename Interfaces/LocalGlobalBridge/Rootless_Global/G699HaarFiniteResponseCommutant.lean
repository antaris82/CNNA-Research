import Rootless_Global.G697HaarResponseCovariantAlgebra
import Rootless_Global.G667HaarFiniteRationalSectorTwist
import Rootless_Global.G560HaarRootModeStage

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def r182CompressionRoot : OmegaNode TreeN.zero := OmegaNode.spine TreeZ.zeroZ

def r182CompressionEdge0 : OmegaOrientedEdge TreeN.zero := (r182CompressionRoot,TreeN.zero)

def r182CompressionEdge2 : OmegaOrientedEdge TreeN.zero := (r182CompressionRoot,TreeN.succ TreeN.one)

def r182CompressionEdges : List (OmegaOrientedEdge TreeN.zero) := [r182CompressionEdge0,r182CompressionEdge2]

theorem r182CompressionEdges_nodup : NodupL r182CompressionEdges := by
  change (¬ (r182CompressionEdge0 = r182CompressionEdge2 ∨ False)) ∧ ((¬ False) ∧ True)
  refine ⟨?_,⟨fun h => h,trivial⟩⟩
  intro h
  cases h with
  | inl h => exact TreeN.succ_ne_zero _ (congrArg Prod.snd h).symm
  | inr h => exact h

def r182CompressionPotential (e : OmegaOrientedEdge TreeN.zero) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 [(e,-𝟙)]

theorem r182CompressionPotential_support (e : OmegaOrientedEdge TreeN.zero) (he : InL e r182CompressionEdges) :
    ∀ f, ¬ InL f r182CompressionEdges → omegaEdgeDrop TreeN.zero (r182CompressionPotential e) f = 𝟘 := by
  intro f hf
  unfold r182CompressionPotential
  apply omegaFiniteCutSum_noExterior
  intro h
  change InL f [e] at h
  cases h with
  | inl h => exact hf (h.symm ▸ he)
  | inr h => exact h.elim

def r182CompressionUnit (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) (he : InL e r182CompressionEdges) :=
  r163FiniteRationalCompletion p r182CompressionEdges r182CompressionEdges_nodup (r182CompressionPotential e) (r182CompressionPotential_support e he)

theorem r182CompressionUnit_eq (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) (he : InL e r182CompressionEdges) :
    r182CompressionUnit p e he = r163EdgeUnit p e := by
  apply r164EdgeCoord_ext p
  intro f
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop]
  unfold r182CompressionUnit r163EdgeUnit r163CutCompletion
  rw [r163FiniteRationalCompletion_drop,r163FiniteRationalCompletion_drop] <;> rfl

def r182CompressionEntry (b : TreeN) (e f : OmegaOrientedEdge TreeN.zero) : QStar :=
  omegaHalfQ * r178SectorPolarQ ⟨r182CompressionRoot,b⟩ r182CompressionEdges (r182CompressionPotential e) (r182CompressionPotential f)

theorem r182CompressionEntry_correct (p : OmegaNode TreeN.zero) (b : TreeN) (e f : OmegaOrientedEdge TreeN.zero)
    (he : InL e r182CompressionEdges) (hf : InL f r182CompressionEdges) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (omegaHaarCompletion_reminimize p ⟨r182CompressionRoot,b⟩ (r163EdgeUnit p f)) = TreeR.ofQ (r182CompressionEntry b e f) := by
  rw [← r182CompressionUnit_eq p e he,← r182CompressionUnit_eq p f hf]
  exact r178FiniteSector_pair p _ _ r182CompressionEdges_nodup _ _ (r182CompressionPotential_support e he) (r182CompressionPotential_support f hf)

def r183RootTraceCode (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    OmegaFiniteCylinderCode (TreeN.succ (TreeN.succ b)) :=
  omegaHaarBlockCode [] (fun k => -pt j.idx k)

def r183RootAmplitude (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) : OmegaFiniteSectorAmplitude b :=
  fun c => inv (natCast (TreeN.succ (TreeN.succ b))) + -pt j.idx c.idx

theorem r183RootIndicator_sum (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => pt j.idx c.idx) = 𝟙 := by
  let q := TreeN.succ (TreeN.succ b)
  calc
    _ = FinSum.sumC q (fun c => pt c j * 𝟙) := by
      apply FinSum.sumC_congr
      intro c
      calc
        pt j.idx c.idx = pt c j := by
          by_cases he : c = j
          · subst c
            exact (pt_self j.idx).trans (pt_self j).symm
          · have hi : c.idx ≠ j.idx := fun h => he (Child.ext h)
            exact (pt_ne hi).trans (pt_ne (fun h : j = c => he h.symm)).symm
        _ = _ := (mul_one _).symm
    _ = _ := FTree.sumC_pt_child j (fun _ => (𝟙 : QStar))

theorem r183RootAmplitude_balanced (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    FinSum.sumC (TreeN.succ (TreeN.succ b)) (r183RootAmplitude b j) = 𝟘 := by
  unfold r183RootAmplitude
  rw [LocalStar.sumC_sub,LocalStar.sumC_const,r183RootIndicator_sum,TField.mul_inv_cancel' (natCast_succ_ne_zero _),add_neg_cancel]

theorem r183RootTrace_mean (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    omegaCylinderMean (TreeN.succ (TreeN.succ b))
      (omegaHaarBlockValue [] (fun k => -pt j.idx k)) [] = -inv (natCast (TreeN.succ (TreeN.succ b))) := by
  unfold omegaCylinderMean
  rw [FinSum.sumC_congr (fun c => omegaHaarBlockValue_child [] (fun k => -pt j.idx k) c),
    FinSum.sumC_neg,r183RootIndicator_sum,mul_neg,mul_one]

theorem r183RootTrace_pot (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    FinPot.Eqv (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (r183RootTraceCode b j))
      (omegaHaarRootModePot b (r183RootAmplitude b j) (-inv (natCast (TreeN.succ (TreeN.succ b))))) := by
  let q := TreeN.succ (TreeN.succ b)
  let f : Word (Child q) → QStar := omegaHaarBlockValue [] (fun k => -pt j.idx k)
  let hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let m : QStar := -inv (natCast q)
  let A := r183RootAmplitude b j
  let g := omegaFiniteSectorAmplitudeExtend b A
  have hA := r183RootAmplitude_balanced b j
  have hg : FinSum.sumC q (fun d => g d.idx) = 𝟘 :=
    (FinSum.sumC_congr (fun d => congrFun (omegaFiniteSectorAmplitudeTable_extend b A) d)).trans hA
  intro w
  change omegaCylinderLevelExtend q TreeN.zero (omegaCylinderLevelMean q TreeN.zero (omegaCylinderLevelRestrict q TreeN.one f)) w +
    omegaCylinderLevelExtend q TreeN.one (omegaCylinderLevelDetail q TreeN.zero (omegaCylinderLevelRestrict q TreeN.one f)) w =
    (omegaCylinderCodePot hq (omegaHaarBlockCode [] g)).fn w + (omegaCylinderCodePot hq (omegaHaarConstantCode q m)).fn w
  erw [omegaCylinderLevelMean_restrict q TreeN.zero f,omegaCylinderLevelDetail_restrict q TreeN.zero f]
  change omegaCylinderLevelExtend q TreeN.zero (omegaCylinderLevelRestrict q TreeN.zero (omegaCylinderMean q f)) w +
    omegaCylinderLevelExtend q TreeN.one (omegaCylinderLevelRestrict q TreeN.one (omegaCylinderDetail q f)) w = _
  rw [omegaHaarBlockCodePot_values hq [] g hg w]
  cases w with
  | nil =>
    rw [omegaCylinderLevelExtend_restrict_at q TreeN.zero _ [] rfl,omegaHaarConstantCodePot_nil]
    rw [show omegaCylinderLevelExtend q TreeN.one (omegaCylinderLevelRestrict q TreeN.one (omegaCylinderDetail q f)) [] = 𝟘 by
      unfold omegaCylinderLevelExtend; exact dite_eq_right (fun h => TreeN.succ_ne_zero TreeN.zero h.symm)]
    change omegaCylinderMean q f [] + 𝟘 = 𝟘 + m
    rw [r183RootTrace_mean b j,add_zero,zero_add]
  | cons c w =>
    rw [omegaHaarConstantCodePot_cons]
    have h0 : omegaCylinderLevelExtend q TreeN.zero (omegaCylinderLevelRestrict q TreeN.zero (omegaCylinderMean q f)) (c::w) = 𝟘 := by
      unfold omegaCylinderLevelExtend
      exact dite_eq_right (TreeN.succ_ne_zero _)
    rw [h0,zero_add,add_zero]
    cases w with
    | nil =>
      rw [omegaCylinderLevelExtend_restrict_at q TreeN.one _ [c] rfl,omegaHaarBlockValue_child]
      change f [c] + -omegaCylinderMean q f [] = g c.idx
      rw [show f [c] = -pt j.idx c.idx from omegaHaarBlockValue_child [] _ c,r183RootTrace_mean b j,neg_neg,
        show g c.idx = A c from congrFun (omegaFiniteSectorAmplitudeTable_extend b A) c]
      exact add_comm _ _
    | cons d t =>
      have h1 : Word.depth (c::d::t) ≠ TreeN.one := by
        intro h
        exact TreeN.succ_ne_zero _ (congrArg (fun n : TreeN => match n with | [] => [] | _::v => v) h)
      unfold omegaCylinderLevelExtend
      rw [dite_eq_right h1,omegaHaarBlockValue_wrong_depth [] g (c::d::t) h1]

theorem r183RootCut_value (o : OmegaNode TreeN.zero) (q : TreeN) (j c : Child q) (s : Word (Child q)) :
    omegaFiniteCutSum 𝟘 [((o,j.idx),-𝟙)] (omegaSelectedWordNode TreeN.zero o (appL s [c])) = -pt j.idx c.idx := by
  change (𝟘 : QStar) + (omegaPrimitiveCutPotential o j.idx 𝟘 (-𝟙) (omegaSelectedWordNode TreeN.zero o (appL s [c])) + 𝟘) = _
  rw [add_zero,zero_add]
  by_cases h : c = j
  · subst c
    rw [pt_self]
    apply omegaPrimitiveCutPotential_inside
    change OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [j]) (omegaSelectedWordNode TreeN.zero o (appL s [j]))
    exact (omegaSelectedCone_iff_suffix TreeN.zero o [j] (appL s [j])).mpr ⟨s,rfl⟩
  · rw [pt_ne (fun he => h (Child.ext he)),neg_zero]
    apply omegaPrimitiveCutPotential_outside
    intro hc
    change OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [j]) (omegaSelectedWordNode TreeN.zero o (appL s [c])) at hc
    obtain ⟨t,ht⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o [j] (appL s [c])).mp hc
    have he : ([c] : Word (Child q)) = [j] := by
      cases omegaHaarAppL_split s t [c] [j] ht with
      | inl h' => exact omegaHaarSuffix_same_depth [c] [j] rfl h'
      | inr h' => exact (omegaHaarSuffix_same_depth [j] [c] rfl h').symm
    exact h (List.cons.inj he).1

theorem r183RootCut_center (o : OmegaNode TreeN.zero) (j : TreeN) :
    omegaFiniteCutSum 𝟘 [((o,j),-𝟙)] o = 𝟘 := by
  change (𝟘 : QStar) + (omegaPrimitiveCutPotential o j 𝟘 (-𝟙) o + 𝟘) = 𝟘
  rw [omegaPrimitiveCutPotential_trace_parent,add_zero,zero_add]

theorem r183RootCut_stage (p o : OmegaNode TreeN.zero) (b : TreeN) (j : Child (TreeN.succ (TreeN.succ b))) :
    omegaHaarCompletion_sectorStage p ⟨o,b⟩ (r163EdgeUnit p (o,j.idx)) =
      omegaHaarRootModeStage ⟨o,b⟩ (r183RootAmplitude b j) (-inv (natCast (TreeN.succ (TreeN.succ b)))) := by
  let q := TreeN.succ (TreeN.succ b)
  let a : OmegaHaarAnchorIndex := ⟨o,b⟩
  let F : List (OmegaOrientedEdge TreeN.zero) := [(o,j.idx)]
  let U := omegaFiniteCutSum 𝟘 [((o,j.idx),-𝟙)]
  let hF : NodupL F := ⟨fun h => h.elim,trivial⟩
  let hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘 :=
    fun e he => omegaFiniteCutSum_noExterior 𝟘 [((o,j.idx),-𝟙)] e he
  have hr : r163EdgeUnit p (o,j.idx) = r163FiniteRationalCompletion p F hF U hU := rfl
  have he := r178FiniteRebase_potential p o F hF U hU
  rw [← hr] at he
  have hc : r178ShiftQ U o = U := by
    funext v
    unfold r178ShiftQ
    rw [show U o = 𝟘 from r183RootCut_center o j.idx,neg_zero,add_zero]
  rw [hc] at he
  let hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos b)
  let A := r183RootAmplitude b j
  let m : QStar := -inv (natCast q)
  have ht := omegaHaarCompletion_sectorStage_trace p a (r163EdgeUnit p (o,j.idx))
  change OmegaHaarStageTrace o b (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p (r163EdgeUnit p (o,j.idx))) o).potential _ at ht
  rw [he] at ht
  apply omegaHaarStageTrace_unique a (fun v => TreeR.ofQ (U v)) _ _ ht
  have hs := omegaRealTrace_of_stableCylinderCode hq o (r183RootTraceCode b j) (fun v => TreeR.ofQ (U v)) (by
    intro k w hw
    change Word.depth w = k+TreeN.one at hw
    obtain ⟨s,t,_,ht',hwt,ho⟩ := omegaHaarCylinder_split k TreeN.one w hw
    rw [show omegaFiniteCylinderAt (r183RootTraceCode b j) k w = omegaHaarBlockValue [] (fun x => -pt j.idx x) (omegaCylinderOldWord k w) from
      omegaHaarBlockCode_at_oldWord [] _ k w hw,ho]
    cases t with
    | nil => cases ht'
    | cons c t =>
      cases t with
      | nil =>
        rw [hwt,omegaHaarBlockValue_child]
        exact congrArg TreeR.ofQ (r183RootCut_value o q j c s)
      | cons d t => cases ht')
  unfold OmegaHaarStageTrace
  change OmegaRealCylinderTraceOf hq o (fun v => TreeR.ofQ (U v))
    (Comp.transfer (omegaHaarFormNorm_dom hq hp) (Energy.embed (omegaHaarStageForm b) (omegaHaarRootModePot b A m)))
  erw [transfer_embed]
  have hpot := (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (r183RootTrace_pot b j)
  rw [← hpot]
  exact hs

theorem r183RootProjectorEntry (p o : OmegaNode TreeN.zero) (b : TreeN) (i j : Child (TreeN.succ (TreeN.succ b))) :
    omegaHaarCompletion_pair p (r163EdgeUnit p (o,i.idx))
      (omegaHaarCompletion_reminimize p ⟨o,b⟩ (r163EdgeUnit p (o,j.idx))) =
      TreeR.ofQ ((𝟙 + -inv (natCast (TreeN.succ (TreeN.succ b)))) * (pt j.idx i.idx + -inv (natCast (TreeN.succ (TreeN.succ b))))) := by
  let q := TreeN.succ (TreeN.succ b)
  let A := r183RootAmplitude b j
  let m : QStar := -inv (natCast q)
  let a : OmegaHaarAnchorIndex := ⟨o,b⟩
  rw [omegaHaarCompletion_pair_comm, r163EdgeUnit_pair,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge,r183RootCut_stage]
  change omegaRealEdgeDrop (omegaHaarStagePotential o b (omegaHaarRootModeStage a A m)) (o,i.idx) = _
  rw [omegaHaarRootModeStage_potential a A m (r183RootAmplitude_balanced b j),omegaRealEdgeDrop_ofQ]
  apply congrArg TreeR.ofQ
  change (omegaShiftedHaarMode (TreeN.succ b) o (omegaFiniteSectorAmplitudeExtend b A) o + m) +
    -(omegaShiftedHaarMode (TreeN.succ b) o (omegaFiniteSectorAmplitudeExtend b A) (omegaSelectedWordNode TreeN.zero o [i]) + m) = _
  rw [CRing.add_sub_add_right,omegaShiftedHaarMode_root,omegaShiftedHaarMode_selected,zero_add]
  change -omegaNoteSectorProfile (TreeN.succ b) TreeN.one (omegaFiniteSectorAmplitudeExtend b A i.idx) = _
  rw [show omegaFiniteSectorAmplitudeExtend b A i.idx = A i from congrFun (omegaFiniteSectorAmplitudeTable_extend b A) i]
  unfold omegaNoteSectorProfile
  rw [show TreeN.one = TreeN.succ TreeN.zero from rfl,omegaNoteDecay_succ,omegaNoteDecay_zero]
  unfold omegaNoteChildValue omegaNoteArity
  rw [mul_one,← neg_mul,show -(A i) = pt j.idx i.idx + -inv (natCast q) from LocalStar.neg_sub_eq _ _,mul_comm]

theorem r183RootEdge_omitted (o : OmegaNode TreeN.zero) (b j : TreeN)
    (hj : ¬ TreeN.PathLT j (TreeN.succ (TreeN.succ b))) (n : TreeN) :
    ¬ InL (o,j) (omegaSectorEdgeCut TreeN.zero o (TreeN.succ (TreeN.succ b)) n) := by
  intro h
  obtain ⟨w,c,_,he⟩ := omegaSectorEdgeCut_member TreeN.zero o _ n _ h
  have hs : c.idx = j := (congrArg Prod.snd he).symm
  exact hj (hs ▸ c.lt)

theorem r183ProjectorEntry_omitted (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (e f : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (omegaHaarCompletion_reminimize p a (r163EdgeUnit p f)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm,r163EdgeUnit_pair]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p a _ e he

theorem r183ProjectorEntry_omitted_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (e f : OmegaOrientedEdge TreeN.zero)
    (hf : ∀ n, ¬ InL f (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (omegaHaarCompletion_reminimize p a (r163EdgeUnit p f)) = 𝟘 := by
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a,omegaHaarCompletion_pair_comm]
  exact r183ProjectorEntry_omitted p a f e hf

theorem r183Compression_transfer (b : TreeN) (e f : OmegaOrientedEdge TreeN.zero) (he : InL e r182CompressionEdges)
    (hf : InL f r182CompressionEdges) (x : QStar)
    (h : omegaHaarCompletion_pair r182CompressionRoot (r163EdgeUnit r182CompressionRoot e)
      (omegaHaarCompletion_reminimize r182CompressionRoot ⟨r182CompressionRoot,b⟩ (r163EdgeUnit r182CompressionRoot f)) = TreeR.ofQ x) :
    r182CompressionEntry b e f = x := by
  apply TreeR.ofQ_injective
  exact (r182CompressionEntry_correct r182CompressionRoot b e f he hf).symm.trans h

theorem r183BinaryDiagonal_scalar :
    (𝟙 + -inv (natCast (TreeN.succ TreeN.one)) : QStar) * (𝟙 + -inv (natCast (TreeN.succ TreeN.one))) =
      inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) :=
  of_decide_eq_true (inst := decEqK _ _) rfl

theorem r183TernaryOffdiagonal_scalar :
    (𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one))) : QStar) * (𝟘 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))) ≠ 𝟘 :=
  of_decide_eq_true (inst := @instDecidableNot _ (decEqK _ _)) rfl

theorem r182Compression_binary_entries :
    r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0 = inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) ∧
    r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge2 = 𝟘 ∧
    r182CompressionEntry TreeN.zero r182CompressionEdge2 r182CompressionEdge0 = 𝟘 ∧
    r182CompressionEntry TreeN.zero r182CompressionEdge2 r182CompressionEdge2 = 𝟘 := by
  let o := r182CompressionRoot
  let a : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩
  let i : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
  have h0 : InL r182CompressionEdge0 r182CompressionEdges := Or.inl rfl
  have h2 : InL r182CompressionEdge2 r182CompressionEdges := Or.inr (Or.inl rfl)
  have ho : ∀ n, ¬ InL r182CompressionEdge2 (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n) :=
    r183RootEdge_omitted o TreeN.zero (TreeN.succ TreeN.one) (TreeN.lt_irrefl _)
  refine ⟨r183Compression_transfer _ _ _ h0 h0 _ ?_,r183Compression_transfer _ _ _ h0 h2 _ ?_,
    r183Compression_transfer _ _ _ h2 h0 _ ?_,r183Compression_transfer _ _ _ h2 h2 _ ?_⟩
  · have h := r183RootProjectorEntry o o TreeN.zero i i
    rw [pt_self] at h
    exact h.trans (congrArg TreeR.ofQ r183BinaryDiagonal_scalar)
  · rw [TreeR.ofQ_zero]
    exact r183ProjectorEntry_omitted_right o a _ _ ho
  · rw [TreeR.ofQ_zero]
    exact r183ProjectorEntry_omitted o a _ _ ho
  · rw [TreeR.ofQ_zero]
    exact r183ProjectorEntry_omitted o a _ _ ho

theorem r182Compression_ternary_offdiag :
    r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2 ≠ 𝟘 := by
  let o := r182CompressionRoot
  let q := TreeN.succ (TreeN.succ TreeN.one)
  let i : Child q := Child.first (TreeN.zero_lt_succ _)
  let j : Child q := ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩
  have h := r183RootProjectorEntry o o TreeN.one i j
  have hne : i.idx ≠ j.idx := fun he => TreeN.succ_ne_zero _ he.symm
  rw [pt_ne hne] at h
  have he := r183Compression_transfer TreeN.one r182CompressionEdge0 r182CompressionEdge2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) _ h
  rw [he]
  exact r183TernaryOffdiagonal_scalar

theorem r182DiagonalOffdiagonal_commutant {a b c d u v w z : QStar}
    (ha : a ≠ 𝟘) (hb : b ≠ 𝟘)
    (h1 : a*v = 𝟘) (h2 : w*a = 𝟘)
    (h3 : u*b + v*d = c*v + b*z) : v=𝟘 ∧ w=𝟘 ∧ u=z := by
  have hv : v=𝟘 := TField.mul_left_cancel' ha (h1.trans (mul_zero a).symm)
  have hw : w=𝟘 := TField.mul_left_cancel' ha (by rw [mul_comm a w,h2,mul_zero])
  rw [hv,zero_mul,mul_zero,add_zero,zero_add,mul_comm u b] at h3
  exact ⟨hv,hw,TField.mul_left_cancel' hb h3⟩

theorem r182Compression_commutant (u v w z : QStar)
    (h1 : r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0 * v = 𝟘)
    (h2 : w * r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0 = 𝟘)
    (h3 : u * r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2 +
      v * r182CompressionEntry TreeN.one r182CompressionEdge2 r182CompressionEdge2 =
      r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge0 * v +
      r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2 * z) : v=𝟘 ∧ w=𝟘 ∧ u=z := by
  apply r182DiagonalOffdiagonal_commutant (a := r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0)
    (b := r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2)
  · rw [r182Compression_binary_entries.1]
    exact inv_ne_zero (natCast_succ_ne_zero _)
  · exact r182Compression_ternary_offdiag
  · exact h1
  · exact h2
  · exact h3

theorem r182DiagonalOffdiagonal_real_commutant {a b c d u v w z : TreeR QStar}
    (ha : a ≠ 𝟘) (hb : b ≠ 𝟘)
    (h1 : a*v = 𝟘) (h2 : w*a = 𝟘)
    (h3 : u*b + v*d = c*v + b*z) : v=𝟘 ∧ w=𝟘 ∧ u=z := by
  have hv : v=𝟘 := TreeR.mul_left_cancel_of_ne ha (h1.trans (mul_zero a).symm)
  have hw : w=𝟘 := TreeR.mul_left_cancel_of_ne ha (by rw [mul_comm a w,h2,mul_zero])
  rw [hv,zero_mul,mul_zero,add_zero,zero_add,mul_comm u b] at h3
  exact ⟨hv,hw,TreeR.mul_left_cancel_of_ne hb h3⟩

theorem r182Compression_real_commutant (u v w z : TreeR QStar)
    (h1 : TreeR.ofQ (r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0) * v = 𝟘)
    (h2 : w * TreeR.ofQ (r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0) = 𝟘)
    (h3 : u * TreeR.ofQ (r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2) +
      v * TreeR.ofQ (r182CompressionEntry TreeN.one r182CompressionEdge2 r182CompressionEdge2) =
      TreeR.ofQ (r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge0) * v +
      TreeR.ofQ (r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2) * z) : v=𝟘 ∧ w=𝟘 ∧ u=z := by
  apply r182DiagonalOffdiagonal_real_commutant
    (a := TreeR.ofQ (r182CompressionEntry TreeN.zero r182CompressionEdge0 r182CompressionEdge0))
    (b := TreeR.ofQ (r182CompressionEntry TreeN.one r182CompressionEdge0 r182CompressionEdge2))
  · intro he
    have hq := TreeR.ofQ_injective (he.trans TreeR.ofQ_zero.symm)
    rw [r182Compression_binary_entries.1] at hq
    exact inv_ne_zero (natCast_succ_ne_zero _) hq
  · intro he
    exact r182Compression_ternary_offdiag (TreeR.ofQ_injective (he.trans TreeR.ofQ_zero.symm))
  · exact h1
  · exact h2
  · exact h3

end Rootless
end LocalStar
