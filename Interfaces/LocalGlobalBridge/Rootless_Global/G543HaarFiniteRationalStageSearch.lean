import Rootless_Global.G542HaarGlobalNamedEnergyLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarFiniteNamedStage (a : OmegaHaarAnchorIndex) (p : FinPot (TreeN.succ (TreeN.succ a.b)))
    (h : OmegaHaarFiniteBalanced p) : OmegaHaarNamedStage where
  index := a
  stage := ⟨Energy.embed (omegaHaarStageForm a.b) p, by
    apply (cls_eq_iff _ _).mpr
    intro k
    refine ⟨TreeN.zero,fun n _ => ?_⟩
    change (omegaHaarStageForm a.b).sq ((omegaHaarBalancePot p).sub p) ≤ epsq k
    have he : FinPot.Eqv ((omegaHaarBalancePot p).sub p) (p.sub p) := by
      intro w
      change (omegaHaarBalancePot p).fn w + -p.fn w = p.fn w + -p.fn w
      rw [omegaHaarBalancePot_fixed p h w]
    rw [(omegaHaarStageForm a.b).sq_congr he,(omegaHaarStageForm a.b).sq_sub_self]
    exact Energy.epsq_nonneg' k⟩
  form := MC.const (omegaHaarStageForm a.b) p
  represents := rfl

def omegaHaarFiniteRationalCode (root : OmegaNode TreeN.zero) (b : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) : FinPot (TreeN.succ (TreeN.succ b)) :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
    (omegaFiniteGradientCylinderCode (TreeN.succ (TreeN.succ b)) root F U)

theorem omegaHaarFiniteRationalCode_balanced (root : OmegaNode TreeN.zero) (b : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) :
    OmegaHaarFiniteBalanced (omegaHaarFiniteRationalCode root b F U) :=
  omegaHaarWordPot_balanced (omegaLevelHaarAnalyze (TreeN.succ (TreeN.succ b)) (natCast_pos (TreeN.zero_lt_succ _))
    (omegaFiniteGradientCylinderCode (TreeN.succ (TreeN.succ b)) root F U).depth
    (omegaFiniteGradientCylinderCode (TreeN.succ (TreeN.succ b)) root F U).data)

def omegaHaarFiniteRationalNamed (root : OmegaNode TreeN.zero) (b : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) : OmegaHaarNamedStage :=
  omegaHaarFiniteNamedStage ⟨root,b⟩ (omegaHaarFiniteRationalCode root b F U) (omegaHaarFiniteRationalCode_balanced root b F U)

theorem omegaHaarFiniteRationalNamed_trace (root : OmegaNode TreeN.zero) (b : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaHaarStageTrace root b (fun v => TreeR.ofQ (U v)) (omegaHaarFiniteRationalNamed root b F U).stage := by
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos b)
  change OmegaRealCylinderTraceOf hq root (fun v => TreeR.ofQ (U v))
    (Comp.transfer (omegaHaarFormNorm_dom hq hp) (Energy.embed (omegaHaarStageForm b) (omegaHaarFiniteRationalCode root b F U)))
  erw [transfer_embed]
  exact omegaFiniteGradientCylinder_trace _ hq root F U hU

theorem omegaHaarFiniteRationalNamed_energy (root : OmegaNode TreeN.zero) (b : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarStageEnergy b (omegaHaarFiniteRationalNamed root b F U).stage =
      TreeR.ofQ (omegaHaarFiniteEnergyPair (omegaHaarFiniteRationalCode root b F U) (omegaHaarFiniteRationalCode root b F U)) := by
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp := le_of_lt (omegaHaarBranching_sub_one_pos b)
  change cnorm2 (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp)
    (Energy.embed (omegaHaarStageForm b) (omegaHaarFiniteRationalCode root b F U))) = _
  erw [transfer_embed]
  unfold cnorm2
  exact cpair_embed _ _

def omegaHaarFiniteRationalRoot (F : List (OmegaOrientedEdge TreeN.zero)) : OmegaNode TreeN.zero :=
  OmegaNode.spine (omegaListMinBase (mapL Prod.fst F))

theorem omegaHaarFiniteRationalRoot_cone (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    OmegaInCone TreeN.zero (omegaHaarFiniteRationalRoot F) e.1 :=
  omega_from_lower_spine _ _ (omegaListMinBase_le _ _ (inL_mapL Prod.fst he))

def omegaHaarFiniteRationalSearchTest (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (k b : TreeN) : Bool :=
  let p := omegaHaarFiniteRationalCode (omegaHaarFiniteRationalRoot F) b F U
  decide (omegaEnergyOn TreeN.zero U F ≤ omegaHaarFiniteEnergyPair p p + eps k)

theorem omegaHaarFiniteRationalSearch_exists (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) (k : TreeN) :
    ∃ b, omegaHaarFiniteRationalSearchTest F U k b = true := by
  let root := omegaHaarFiniteRationalRoot F
  let A := fun v => TreeR.ofQ (U v)
  let M : QStar := omegaEnergyOn TreeN.zero U F
  have hM : 𝟘 ≤ M := omegaEnergyOn_nonneg TreeN.zero U F
  have hA : ∀ e, ¬ InL e F → omegaRealEdgeDrop A e = 𝟘 := by
    intro e he
    dsimp only [A]
    rw [omegaRealEdgeDrop_ofQ,hU e he,TreeR.ofQ_zero]
  have hE : ∀ G, NodupL G → omegaRealEnergyOn A G ≤ TreeR.ofQ M := by
    intro G hG
    have h := omegaRealEnergyOn_le_support A F G hF hG hA
    change omegaRealEnergyOn A G ≤ omegaRealEnergyOn (fun v => TreeR.ofQ (U v)) F at h
    rw [omegaRealEnergyOn_ofQ U F] at h
    exact h
  obtain ⟨d,n,hd⟩ := omegaHaarConeProbe_hasCut root F (omegaHaarFiniteRationalRoot_cone F)
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform M hM k
  obtain ⟨B,hB⟩ := omegaHaarNullProbe_budget_largeArity F M j
  let b := TreeN.maxN d B
  let x := (omegaHaarFiniteRationalNamed root b F U).stage
  let W := omegaHaarStagePotential root b x
  let V := fun v => A v + -W v
  have hx := omegaHaarFiniteRationalNamed_trace root b F U hU
  have hv : ∀ G, NodupL G → omegaRealEnergyOn V G ≤ TreeR.ofQ M := by
    intro G hG
    exact omegaHaarStageTrace_residual_bound root b A x hx (TreeR.ofQ M) hE G hG
  have hc := omegaRealNull_cutProbe_bound (TreeN.succ (TreeN.succ b)) root (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarBranching_sub_one_pos b) V (omegaHaarStageTrace_residual_null root b A x hx) M hM hv F n
    (fun e he => omegaHaarConeEdgeCut_mono root d b n n (TreeN.le_maxN_left d B) (TreeN.le_refl n) e (hd e he))
  have hs : omegaRealEnergyOn V F ≤ TreeR.ofQ (eps j) := TreeR.le_trans hc (TreeR.ofQ_le_ofQ (hB b (TreeN.le_maxN_right d B)))
  have hw := (omegaHaarStageEnergy_exact root b x).1 _ ⟨F,hF,rfl⟩
  have hwM := TreeR.le_trans hw (omegaHaarStageTrace_energy_le root b A x hx (TreeR.ofQ M) hE)
  have h := TreeR.le_trans (hj A W F hwM hs) (TreeR.add_le_add_right (TreeR.ofQ (eps k)) hw)
  change omegaRealEnergyOn (fun v => TreeR.ofQ (U v)) F ≤ omegaHaarStageEnergy b (omegaHaarFiniteRationalNamed root b F U).stage + TreeR.ofQ (eps k) at h
  rw [omegaRealEnergyOn_ofQ,omegaHaarFiniteRationalNamed_energy,← TreeR.ofQ_add] at h
  refine ⟨b,?_⟩
  unfold omegaHaarFiniteRationalSearchTest
  dsimp only
  exact decide_eq_true (TreeR.le_of_ofQ_le h)

def omegaHaarFiniteRationalSearch (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) (k : TreeN) : OmegaHaarNamedStage :=
  omegaHaarFiniteRationalNamed (omegaHaarFiniteRationalRoot F)
    (omegaBooleanSearch_first (omegaHaarFiniteRationalSearchTest F U k) (omegaHaarFiniteRationalSearch_exists F hF U hU k)) F U

theorem omegaHaarFiniteRationalSearch_error (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) (k : TreeN)
    (G : List (OmegaOrientedEdge TreeN.zero)) (hG : NodupL G) :
    omegaRealEnergyOn (fun v => TreeR.ofQ (U v) + -omegaHaarGlobalUnion_potential (omegaHaarNamedStage_union (omegaHaarFiniteRationalSearch F hF U hU k)) v) G ≤ TreeR.ofQ (eps k) := by
  let root := omegaHaarFiniteRationalRoot F
  let b := omegaBooleanSearch_first (omegaHaarFiniteRationalSearchTest F U k) (omegaHaarFiniteRationalSearch_exists F hF U hU k)
  let x := (omegaHaarFiniteRationalNamed root b F U).stage
  let A := fun v => TreeR.ofQ (U v)
  let M := TreeR.ofQ (omegaEnergyOn TreeN.zero U F)
  have hA : ∀ e, ¬ InL e F → omegaRealEdgeDrop A e = 𝟘 := by
    intro e he
    dsimp only [A]
    rw [omegaRealEdgeDrop_ofQ,hU e he,TreeR.ofQ_zero]
  have hM : ∀ H, NodupL H → omegaRealEnergyOn A H ≤ M := by
    intro H hH
    have h := omegaRealEnergyOn_le_support A F H hF hH hA
    change omegaRealEnergyOn A H ≤ omegaRealEnergyOn (fun v => TreeR.ofQ (U v)) F at h
    rw [omegaRealEnergyOn_ofQ U F] at h
    exact h
  have hh : omegaHaarFiniteRationalSearchTest F U k b = true := omegaBooleanSearch_first_true _ _
  have hr : omegaEnergyOn TreeN.zero U F ≤ omegaHaarFiniteEnergyPair (omegaHaarFiniteRationalCode root b F U)
      (omegaHaarFiniteRationalCode root b F U) + eps k := by
    unfold omegaHaarFiniteRationalSearchTest at hh
    dsimp only at hh
    exact of_decide_eq_true hh
  have hnear := TreeR.ofQ_le_ofQ hr
  rw [TreeR.ofQ_add,← omegaHaarFiniteRationalNamed_energy] at hnear
  have h := omegaHaarStageTrace_energy_lower root b A x (omegaHaarFiniteRationalNamed_trace root b F U hU) M hM G hG
  have hc := TreeR.add_le_add_left (-omegaHaarStageEnergy b x) (TreeR.le_trans h hnear)
  have he (t : TreeR QStar) : -omegaHaarStageEnergy b x + (omegaHaarStageEnergy b x + t) = t := by
    rw [← add_assoc,neg_add_cancel,zero_add]
  rw [he (omegaRealEnergyOn (fun v => A v + -omegaHaarStagePotential root b x v) G),he (TreeR.ofQ (eps k))] at hc
  exact hc

end Rootless
end LocalStar
