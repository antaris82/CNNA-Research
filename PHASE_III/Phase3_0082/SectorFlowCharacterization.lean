import Phase3_0081.SectorTraceKernel
import Rootless_Global.G494RealSectorGlobalDirichlet
import Rootless_Global.G420IntrinsicShiftedHaarMode

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "cut" => (omegaSectorEdgeCut TreeN.zero root q)

private theorem wordDepth (w : Word (Child q)) : Word.depth (ArityEmbedding.wordOmega w) = Word.depth w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change TreeN.succ (Word.depth (ArityEmbedding.wordOmega w)) = TreeN.succ (Word.depth w)
    exact congrArg TreeN.succ ih

theorem p3cf_cut_canonical_bound (e : OmegaOrientedEdge TreeN.zero) (n : TreeN) (he : InL e (cut n)) :
    InL e (cut (TreeN.succ (Word.depth (omegaModeRelativeWord root e.1)))) := by
  obtain ⟨w,c,_,rfl⟩ := omegaSectorEdgeCut_member TreeN.zero root q n e he
  change InL (omegaSelectedPrimitiveEdge TreeN.zero root w c)
    (cut (TreeN.succ (Word.depth (omegaModeRelativeWord root (omegaDescend TreeN.zero root (ArityEmbedding.wordOmega w))))))
  rw [omegaModeRelativeWord_descend,wordDepth b w]
  exact omegaSectorEdgeCut_contains TreeN.zero root q _ w c (TreeN.lt_succ_self _)

theorem p3cf_cut_finite_bound (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ N, ∀ e, InL e F → ∀ n, InL e (cut n) → InL e (cut N) := by
  induction F with
  | nil => exact ⟨TreeN.zero,fun _ h => h.elim⟩
  | cons f F ih =>
    obtain ⟨N,hN⟩ := ih
    let d := TreeN.succ (Word.depth (omegaModeRelativeWord root f.1))
    refine ⟨TreeN.maxN d N,?_⟩
    intro e he n hn
    cases he with
    | inl heq =>
      subst e
      exact omegaSectorEdgeCut_nested TreeN.zero root q d _ (TreeN.le_maxN_left d N) f
        (p3cf_cut_canonical_bound root b f n hn)
    | inr hm =>
      exact omegaSectorEdgeCut_nested TreeN.zero root q N _ (TreeN.le_maxN_right d N) e (hN e hm n hn)

end

section
variable (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p a
local notation "I" => r241SectorInput p a
local notation "q" => (TreeN.succ (TreeN.succ a.b))
local notation "cut" => (omegaSectorEdgeCut TreeN.zero a.root q)
local notation "en" => omegaHaarCompletion_energy p

theorem p3cf_sector_input_energy (X : H) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (I X) F = omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p X).potential F :=
  omegaPinnedRealRebase_energyOn _ a.root F

theorem p3cf_support_cut_converges (X : H)
    (hs : ∀ e, (∀ n, ¬ InL e (cut n)) → omegaRealEdgeDrop (I X) e = 𝟘) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (I X) (cut n)) (en X) := by
  let U := I X
  intro k
  obtain ⟨M,hM⟩ := omegaHaarCompletion_exhaustion_converges p X k
  let F := omegaEdgeExhaustion M
  obtain ⟨N,hN⟩ := p3cf_cut_finite_bound a.root a.b F
  have hle : omegaRealEnergyOn U F ≤ omegaRealEnergyOn U (cut N) := by
    have h := omegaRealEnergyOn_le_core_add_envelope U (omegaRealEdgeCost U) (cut N) F
      (omegaSectorEdgeCut_nodup _ _ _ _) (omegaEdgeExhaustion_nodup M) (fun _ => TreeR.le_refl _)
    have hz : SComplex.sumRL (filterL (fun e => !memB e (cut N)) F) (omegaRealEdgeCost U) = 𝟘 := by
      apply SComplex.sumRL_eq_zero
      intro e he
      obtain ⟨hm,hb⟩ := (inL_filterL_iff (fun e => !memB e (cut N)) e F).mp he
      have hd : omegaRealEdgeDrop U e = 𝟘 := hs e (by
        intro n hn
        have hi := hN e hm n hn
        rw [memB_true hi] at hb
        cases hb)
      unfold omegaRealEdgeCost
      rw [hd,zero_mul]
    rw [hz,add_zero] at h
    exact h
  have hnear := (hM M (TreeN.le_refl M)).2
  dsimp only at hnear; rw [← p3cf_sector_input_energy p a X (omegaEdgeExhaustion M)] at hnear
  refine ⟨N,fun n hn => ⟨?_,?_⟩⟩
  · have h := (omegaHaarCompletion_energy_exact p X).1 _ ⟨cut n,omegaSectorEdgeCut_nodup _ _ _ _,rfl⟩
    dsimp only; rw [p3cf_sector_input_energy p a X]
    have hz : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) := by
      rw [← TreeR.ofQ_zero]
      exact TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    have hh := TreeR.add_le_add_left (en X) hz
    rw [add_zero] at hh
    exact TreeR.le_trans h hh
  · have hmono := omegaRealEnergyOn_cover_le U (cut N) (cut n)
      (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _)
      (omegaSectorEdgeCut_nested TreeN.zero a.root q N n hn)
    exact TreeR.le_trans hnear (TreeR.add_le_add_right _ (TreeR.le_trans hle hmono))

private theorem projectedDrop (X : H) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (I (P X)) e = omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b (omegaHaarCompletion_sectorStage p a X)) e := by
  unfold r241SectorInput
  rw [omegaPinnedRealRebase_edgeDrop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
  rfl

theorem p3cf_reminimize_kirchhoff (X : H) (v : OmegaNode TreeN.zero) :
    omegaRealSelectedNodeKirchhoff (I (P X)) v (omegaSelectedChildIndices (TreeN.succ a.b)) := by
  let x := omegaHaarCompletion_sectorStage p a X
  have h := omegaHaarRealLift_selectedKirchhoff a.b a.root v (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x.val
  change omegaRealSelectedNodeKirchhoff (omegaHaarStagePotential a.root a.b x) v _ at h
  unfold omegaRealSelectedNodeKirchhoff at h ⊢
  rw [projectedDrop p a X]
  rw [h]
  apply Eq.symm
  apply SComplex.sumRL_congr
  intro c _
  exact projectedDrop p a X (v,c)

theorem p3cf_reminimize_of_cut_kirchhoff (X : H)
    (hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn (I X) (cut n)) (en X))
    (hk : ∀ v, omegaRealSelectedNodeKirchhoff (I X) v (omegaSelectedChildIndices (TreeN.succ a.b))) : P X = X := by
  let U := I X
  let x := omegaHaarCompletion_sectorStage p a X
  let W := omegaHaarStagePotential a.root a.b x
  let V := fun v => W v + -U v
  have hU : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ en X := by
    intro F hF
    rw [p3cf_sector_input_energy p a X]
    exact (omegaHaarCompletion_energy_exact p X).1 _ ⟨F,hF,rfl⟩
  have hn := omegaHaarMeanSquareNull_neg a.root (fun v => U v + -W v)
    (omegaHaarStageTrace_residual_null a.root a.b U x (omegaHaarCompletion_sectorStage_trace p a X))
  have hv : (fun v => -(U v + -W v)) = V := by
    funext v
    dsimp only [V]
    rw [neg_add,neg_neg,add_comm]
  rw [hv] at hn
  have hsum : (fun v => U v + V v) = W := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (U v) (W v),add_assoc,add_neg_cancel,add_zero]
  have hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ omegaHaarStageEnergy a.b x := by
    rw [hsum]
    intro F hF
    exact (omegaHaarStageEnergy_exact a.root a.b x).1 _ ⟨F,hF,rfl⟩
  have h := omegaRealSectorDirichlet_lower (TreeN.succ a.b) a.root
    (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) (omegaHaarBranching_sub_one_pos a.b)
    U V (en X) hU hc hk hn (omegaHaarStageEnergy a.b x) hM [] trivial
  change en X + 𝟘 ≤ omegaHaarStageEnergy a.b x at h
  rw [add_zero] at h
  apply (omegaHaarCompletion_reminimize_energy_eq_iff p a X).mp
  apply TreeR.le_antisymm (omegaHaarCompletion_reminimize_energy_le p a X)
  rw [omegaHaarCompletion_reminimize_energy]
  exact h

theorem p3cf_reminimize_fixed_iff_flow (X : H) : P X = X ↔
    (∀ e, (∀ n, ¬ InL e (cut n)) → omegaRealEdgeDrop (I X) e = 𝟘) ∧
    (∀ v, omegaRealSelectedNodeKirchhoff (I X) v (omegaSelectedChildIndices (TreeN.succ a.b))) := by
  constructor
  · intro h
    constructor
    · intro e he
      rw [← h,show omegaRealEdgeDrop (I (P X)) e = omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (P X)).potential e from omegaPinnedRealRebase_edgeDrop _ _ _]
      exact omegaHaarCompletion_reminimize_omittedEdge_zero p a X e he
    · intro v
      rw [← h]
      exact p3cf_reminimize_kirchhoff p a X v
  · intro h
    exact p3cf_reminimize_of_cut_kirchhoff p a X (p3cf_support_cut_converges p a X h.1) h.2

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cf_cut_canonical_bound
#print axioms LocalStar.Rootless.p3cf_cut_finite_bound
#print axioms LocalStar.Rootless.p3cf_sector_input_energy
#print axioms LocalStar.Rootless.p3cf_support_cut_converges
#print axioms LocalStar.Rootless.p3cf_reminimize_kirchhoff
#print axioms LocalStar.Rootless.p3cf_reminimize_of_cut_kirchhoff
#print axioms LocalStar.Rootless.p3cf_reminimize_fixed_iff_flow
