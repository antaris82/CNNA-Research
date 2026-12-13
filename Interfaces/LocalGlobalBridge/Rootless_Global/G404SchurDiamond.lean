import Rootless_Global.G0j23IntrinsicSchurChain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaChartResponse_schur_diamond
    (C D D' E : OmegaFiniteResponseChart b (zeroAxis hb))
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (hD'C : FTree.TermIncl D'.terminals C.terminals)
    (hED' : FTree.TermIncl E.terminals D'.terminals)
    (lCD lDE lCD' lD'E : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hlCD' : FTree.RefSchedule C.terminals D'.terminals lCD')
    (hlD'E : FTree.RefSchedule D'.terminals E.terminals lD'E)
    (x y : Word (Child b)) :
    FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD) lDE x y =
      FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD') lD'E x y := by
  let lCE := omegaRefSchedule C.terminals E.terminals
  have h₁ := omegaChartResponse_three_stage_any C D E hDC hED
    lCD lDE lCE hlCD hlDE (omegaRefSchedule_valid C.terminals E.terminals) x y
  have h₂ := omegaChartResponse_three_stage_any C D' E hD'C hED'
    lCD' lD'E lCE hlCD' hlD'E (omegaRefSchedule_valid C.terminals E.terminals) x y
  exact h₁.1.trans h₂.1.symm

theorem omegaFiniteDtNEntry_schur_diamond
    (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (C D D' E : OmegaFiniteResponseChart b (zeroAxis hb))
    (horiginDC : D.origin = C.origin)
    (horiginD'C : D'.origin = C.origin)
    (horiginED : E.origin = D.origin)
    (horiginED' : E.origin = D'.origin)
    (hcoverE : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w E.terminals.list ∧ omegaChartVertex E w = v)
    (hDC : FTree.TermIncl D.terminals C.terminals)
    (hED : FTree.TermIncl E.terminals D.terminals)
    (hD'C : FTree.TermIncl D'.terminals C.terminals)
    (hED' : FTree.TermIncl E.terminals D'.terminals)
    (lCD lDE lCD' lD'E : List (Word (Child b)))
    (hlCD : FTree.RefSchedule C.terminals D.terminals lCD)
    (hlDE : FTree.RefSchedule D.terminals E.terminals lDE)
    (hlCD' : FTree.RefSchedule C.terminals D'.terminals lCD')
    (hlD'E : FTree.RefSchedule D'.terminals E.terminals lD'E)
    (u v : Word (Child b)) (hu : InL u E.terminals.list)
    (A : QStar) (hA : OmegaFiniteDtNEntry vs (omegaChartVertex C u) (omegaChartVertex C v) A) :
    A = FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD) lDE u v ∧
    A = FTree.schurSeq (FTree.schurSeq (omegaChartResponse C) lCD') lD'E u v := by
  let lCE := omegaRefSchedule C.terminals E.terminals
  have h₁ := omegaFiniteDtNEntry_three_stage_any_chart vs hne C D E horiginDC horiginED
    hcoverE hDC hED lCD lDE lCE hlCD hlDE (omegaRefSchedule_valid C.terminals E.terminals) u v hu A hA
  have h₂ := omegaFiniteDtNEntry_three_stage_any_chart vs hne C D' E horiginD'C horiginED'
    hcoverE hD'C hED' lCD' lD'E lCE hlCD' hlD'E (omegaRefSchedule_valid C.terminals E.terminals) u v hu A hA
  exact ⟨h₁.1,h₂.1⟩

end Rootless
end LocalStar
