import Rootless_Global.G0j22IntrinsicSchurRefinement
import LocalStar.ResponseCoherence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaTerminalSubset_trans
    {vs ws zs : List (OmegaNode TreeN.zero)}
    (hST : ∀ v, InL v vs → InL v ws)
    (hTR : ∀ v, InL v ws → InL v zs) :
    ∀ v, InL v vs → InL v zs := by
  intro v hv
  exact hTR v (hST v hv)

theorem omegaTerminalSubset_nonempty
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hST : ∀ v, InL v vs → InL v ws) :
    ∃ v, InL v ws := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, hST v hv⟩

theorem omegaChartResponse_three_stage_any
    (C D E : OmegaFiniteResponseChart b (zeroAxis hb))
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (lCD lDE lCE : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hlCE : FTree.RefSchedule C.terminals E.terminals lCE)
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD) lDE x y =
      FTree.schurSeq (omegaChartResponse C) lCE x y ∧
    FTree.schurSeq (omegaChartResponse C) lCE x y =
      omegaChartResponse E x y := by
  have hEC : FTree.TermIncl E.terminals C.terminals :=
    fun w hw => hDC w (hED w hw)
  change FTree.schurSeq
      (FTree.schurSeq (FTree.freeResp C.terminals) lCD) lDE x y =
        FTree.schurSeq (FTree.freeResp C.terminals) lCE x y ∧
      FTree.schurSeq (FTree.freeResp C.terminals) lCE x y =
        FTree.freeResp E.terminals x y
  refine ⟨?_, FTree.freeResp_refine hEC hlCE x y⟩
  calc
    FTree.schurSeq (FTree.schurSeq (FTree.freeResp C.terminals) lCD)
        lDE x y = FTree.schurSeq (FTree.freeResp D.terminals) lDE x y :=
      FTree.schurSeq_congr lDE
        (fun u v => FTree.freeResp_refine hDC hlCD u v) x y
    _ = FTree.freeResp E.terminals x y :=
      FTree.freeResp_refine hED hlDE x y
    _ = FTree.schurSeq (FTree.freeResp C.terminals) lCE x y :=
      (FTree.freeResp_refine hEC hlCE x y).symm

theorem omegaChartResponse_three_stage_concat
    (C D E : OmegaFiniteResponseChart b (zeroAxis hb))
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (lCD lDE lCE : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hlCE : FTree.RefSchedule C.terminals E.terminals lCE)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaChartResponse C) (lCD ++ lDE) x y =
      FTree.schurSeq (omegaChartResponse C) lCE x y := by
  calc
    FTree.schurSeq (omegaChartResponse C) (lCD ++ lDE) x y =
        FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD)
          lDE x y :=
      congrFun (congrFun
        (Coherence.schurSeq_append lCD lDE (omegaChartResponse C)) x) y
    _ = FTree.schurSeq (omegaChartResponse C) lCE x y :=
      (omegaChartResponse_three_stage_any C D E hDC hED
        lCD lDE lCE hlCD hlDE hlCE x y).1

theorem omegaChartResponse_three_stage_order_independent
    (C D E : OmegaFiniteResponseChart b (zeroAxis hb))
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (lCD lDE mCD mDE : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hmCD : FTree.RefSchedule C.terminals D.terminals mCD)
    (hmDE : FTree.RefSchedule D.terminals E.terminals mDE)
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD) lDE x y =
      FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) mCD) mDE x y := by
  let lCE := omegaRefSchedule C.terminals E.terminals
  have h₁ := omegaChartResponse_three_stage_any C D E hDC hED
    lCD lDE lCE hlCD hlDE (omegaRefSchedule_valid C.terminals E.terminals) x y
  have h₂ := omegaChartResponse_three_stage_any C D E hDC hED
    mCD mDE lCE hmCD hmDE (omegaRefSchedule_valid C.terminals E.terminals) x y
  exact h₁.1.trans h₂.1.symm

theorem omegaThreeStageCharts_exists
    (vs ws zs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hST : ∀ v, InL v vs → InL v ws)
    (hTR : ∀ v, InL v ws → InL v zs) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ C D E : OmegaFiniteResponseChart b (zeroAxis hb),
        (∀ v : OmegaNode TreeN.zero,
          InL v zs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) ∧
        (∀ v : OmegaNode TreeN.zero,
          InL v ws ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v) ∧
        (∀ v : OmegaNode TreeN.zero,
          InL v vs ↔ ∃ w, InL w E.terminals.list ∧ omegaChartVertex E w = v) ∧
        FTree.TermIncl D.terminals C.terminals ∧
        FTree.TermIncl E.terminals D.terminals ∧
        D.origin = C.origin ∧ E.origin = D.origin := by
  have hW : ∃ v, InL v ws :=
    omegaTerminalSubset_nonempty vs ws hne hST
  have hZ : ∃ v, InL v zs :=
    omegaTerminalSubset_nonempty vs zs hne (omegaTerminalSubset_trans hST hTR)
  obtain ⟨b, hb, C, hcoverC⟩ := omegaFiniteTerminals_chart_exists zs hZ
  let D := omegaNestedChart ws zs hW hTR C hcoverC
  have hcoverD : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v :=
    omegaNestedChart_cover ws zs hW hTR C hcoverC
  let E := omegaNestedChart vs ws hne hST D hcoverD
  exact ⟨b, hb, C, D, E, hcoverC, hcoverD,
    omegaNestedChart_cover vs ws hne hST D hcoverD,
    omegaNestedChart_incl ws zs hW hTR C hcoverC,
    omegaNestedChart_incl vs ws hne hST D hcoverD, rfl, rfl⟩

theorem omegaFiniteDtNEntry_three_stage_any_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C D E : OmegaFiniteResponseChart b (zeroAxis hb))
    (horiginDC : D.origin = C.origin)
    (horiginED : E.origin = D.origin)
    (hcoverE : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w E.terminals.list ∧ omegaChartVertex E w = v)
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (lCD lDE lCE : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hlCE : FTree.RefSchedule C.terminals E.terminals lCE)
    (u v : Word (Child b)) (hu : InL u E.terminals.list)
    (A : QStar)
    (hA : OmegaFiniteDtNEntry vs (omegaChartVertex C u)
      (omegaChartVertex C v) A) :
    A = FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD)
        lDE u v ∧
    A = FTree.schurSeq (omegaChartResponse C) lCE u v := by
  have hv : ∀ w : Word (Child b),
      omegaChartVertex E w = omegaChartVertex C w := by
    intro w
    unfold omegaChartVertex
    rw [horiginED, horiginDC]
  have hAE : OmegaFiniteDtNEntry vs (omegaChartVertex E u)
      (omegaChartVertex E v) A := by
    rw [hv u, hv v]
    exact hA
  have hEq : A = omegaChartResponse E u v :=
    omegaFiniteDtNEntry_chart vs hne E hcoverE u v hu A hAE
  obtain ⟨hStep, hDirect⟩ :=
    omegaChartResponse_three_stage_any C D E hDC hED
      lCD lDE lCE hlCD hlDE hlCE u v
  exact ⟨hEq.trans (hStep.trans hDirect).symm,
    hEq.trans hDirect.symm⟩

theorem omegaFiniteDtNEntry_three_stage_exists
    (vs ws zs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hST : ∀ v, InL v vs → InL v ws)
    (hTR : ∀ v, InL v ws → InL v zs)
    (x y : OmegaNode TreeN.zero)
    (hx : InL x vs) (hy : InL y vs)
    (A : QStar) (hA : OmegaFiniteDtNEntry vs x y A) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ C D E : OmegaFiniteResponseChart b (zeroAxis hb),
        ∃ u v : Word (Child b),
          (∀ z : OmegaNode TreeN.zero,
            InL z zs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = z) ∧
          (∀ z : OmegaNode TreeN.zero,
            InL z ws ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = z) ∧
          (∀ z : OmegaNode TreeN.zero,
            InL z vs ↔ ∃ w, InL w E.terminals.list ∧ omegaChartVertex E w = z) ∧
          FTree.TermIncl D.terminals C.terminals ∧
          FTree.TermIncl E.terminals D.terminals ∧
          D.origin = C.origin ∧ E.origin = D.origin ∧
          omegaChartVertex C u = x ∧ omegaChartVertex C v = y ∧
          A = FTree.schurSeq
            (FTree.schurSeq (omegaChartResponse C)
              (omegaRefSchedule C.terminals D.terminals))
            (omegaRefSchedule D.terminals E.terminals) u v ∧
          A = FTree.schurSeq (omegaChartResponse C)
            (omegaRefSchedule C.terminals E.terminals) u v := by
  obtain ⟨b, hb, C, D, E, hcoverC, hcoverD, hcoverE,
      hDC, hED, horiginDC, horiginED⟩ :=
    omegaThreeStageCharts_exists vs ws zs hne hST hTR
  obtain ⟨u, hu, heU⟩ := (hcoverE x).mp hx
  obtain ⟨v, hv, heV⟩ := (hcoverE y).mp hy
  have hVertex : ∀ w : Word (Child b),
      omegaChartVertex E w = omegaChartVertex C w := by
    intro w
    unfold omegaChartVertex
    rw [horiginED, horiginDC]
  have heCU : omegaChartVertex C u = x := (hVertex u).symm.trans heU
  have heCV : omegaChartVertex C v = y := (hVertex v).symm.trans heV
  have hA' : OmegaFiniteDtNEntry vs
      (omegaChartVertex C u) (omegaChartVertex C v) A := by
    rw [heCU, heCV]
    exact hA
  have hResult := omegaFiniteDtNEntry_three_stage_any_chart vs hne
    C D E horiginDC horiginED hcoverE hDC hED
    (omegaRefSchedule C.terminals D.terminals)
    (omegaRefSchedule D.terminals E.terminals)
    (omegaRefSchedule C.terminals E.terminals)
    (omegaRefSchedule_valid C.terminals D.terminals)
    (omegaRefSchedule_valid D.terminals E.terminals)
    (omegaRefSchedule_valid C.terminals E.terminals)
    u v hu A hA'
  exact ⟨b, hb, C, D, E, u, v, hcoverC, hcoverD, hcoverE,
    hDC, hED, horiginDC, horiginED, heCU, heCV, hResult.1, hResult.2⟩

end Rootless
end LocalStar
