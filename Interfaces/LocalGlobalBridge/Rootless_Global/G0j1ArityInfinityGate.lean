import Rootless_Global.G0i4MarkedPrimitiveOverlap
import Rootless_Global.G0bEnergyDomain
import Rootless_F2.F2b4ResponseTransport

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem omegaAritySucc_union_mem (B D : Ground.Terminals b)
    (w : Word (Child b)) :
    InL (ArityEmbedding.wordSucc w)
        (liftTerminalsSucc (omegaTerminalUnion B D)).list ↔
      InL w B.list ∨ InL w D.list := by
  calc
    InL (ArityEmbedding.wordSucc w)
        (liftTerminalsSucc (omegaTerminalUnion B D)).list ↔
      InL w (omegaTerminalUnion B D).list :=
        liftTerminalsSucc_mem_iff (omegaTerminalUnion B D) w
    _ ↔ InL w B.list ∨ InL w D.list :=
      omegaTerminalUnion_mem_iff B D w

theorem omegaAritySucc_union_omega_support (B D : Ground.Terminals b)
    (w : Word TreeN) :
    (∃ z : Word (Child (TreeN.succ b)),
        InL z (liftTerminalsSucc (omegaTerminalUnion B D)).list ∧
          ArityEmbedding.wordOmega z = w) ↔
      (∃ u : Word (Child b),
        InL u B.list ∧ ArityEmbedding.wordOmega u = w) ∨
      (∃ u : Word (Child b),
        InL u D.list ∧ ArityEmbedding.wordOmega u = w) := by
  constructor
  · intro hz
    obtain ⟨z, hmem, heq⟩ := hz
    obtain ⟨u, hu, hzu⟩ := inL_mapL_inv hmem
    rw [hzu, ArityEmbedding.wordOmega_wordSucc] at heq
    cases (omegaTerminalUnion_mem_iff B D u).mp hu with
    | inl hb => exact Or.inl ⟨u, hb, heq⟩
    | inr hd => exact Or.inr ⟨u, hd, heq⟩
  · intro h
    cases h with
    | inl hB =>
        obtain ⟨u, hu, he⟩ := hB
        refine ⟨ArityEmbedding.wordSucc u, ?_, ?_⟩
        · exact inL_mapL ArityEmbedding.wordSucc
            ((omegaTerminalUnion_mem_iff B D u).mpr (Or.inl hu))
        · rw [ArityEmbedding.wordOmega_wordSucc]
          exact he
    | inr hD =>
        obtain ⟨u, hu, he⟩ := hD
        refine ⟨ArityEmbedding.wordSucc u, ?_, ?_⟩
        · exact inL_mapL ArityEmbedding.wordSucc
            ((omegaTerminalUnion_mem_iff B D u).mpr (Or.inr hu))
        · rw [ArityEmbedding.wordOmega_wordSucc]
          exact he

theorem omegaAritySucc_union_left_incl (B D : Ground.Terminals b) :
    FTree.TermIncl (liftTerminalsSucc B)
      (liftTerminalsSucc (omegaTerminalUnion B D)) := by
  intro z hz
  obtain ⟨u, hu, he⟩ := inL_mapL_inv hz
  rw [he]
  exact inL_mapL ArityEmbedding.wordSucc (omegaTerminalUnion_left B D u hu)

theorem omegaAritySucc_union_right_incl (B D : Ground.Terminals b) :
    FTree.TermIncl (liftTerminalsSucc D)
      (liftTerminalsSucc (omegaTerminalUnion B D)) := by
  intro z hz
  obtain ⟨u, hu, he⟩ := inL_mapL_inv hz
  rw [he]
  exact inL_mapL ArityEmbedding.wordSucc (omegaTerminalUnion_right B D u hu)

theorem omegaAritySucc_union_response (B D : Ground.Terminals b)
    (x y : Word (Child b)) :
    FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D))
      (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
        FTree.freeResp (omegaTerminalUnion B D) x y :=
  freeResp_wordSucc (omegaTerminalUnion B D) x y

theorem omegaAritySucc_refine_left (B D : Ground.Terminals b)
    (x y : Word (Child b)) :
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc B))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp B x y := by
  calc
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc B))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp (liftTerminalsSucc B)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) :=
          omegaRefSchedule_freeResp
            (liftTerminalsSucc (omegaTerminalUnion B D)) (liftTerminalsSucc B)
            (omegaAritySucc_union_left_incl B D)
            (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y)
    _ = FTree.freeResp B x y := freeResp_wordSucc B x y

theorem omegaAritySucc_refine_right (B D : Ground.Terminals b)
    (x y : Word (Child b)) :
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc D))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp D x y := by
  calc
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc D))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp (liftTerminalsSucc D)
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) :=
          omegaRefSchedule_freeResp
            (liftTerminalsSucc (omegaTerminalUnion B D)) (liftTerminalsSucc D)
            (omegaAritySucc_union_right_incl B D)
            (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y)
    _ = FTree.freeResp D x y := freeResp_wordSucc D x y

theorem omegaAritySucc_refinement_commutes_left (B D : Ground.Terminals b)
    (x y : Word (Child b)) :
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc B))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.schurSeq (FTree.freeResp (omegaTerminalUnion B D))
        (omegaRefSchedule (omegaTerminalUnion B D) B) x y := by
  calc
    FTree.schurSeq
        (FTree.freeResp (liftTerminalsSucc (omegaTerminalUnion B D)))
        (omegaRefSchedule (liftTerminalsSucc (omegaTerminalUnion B D))
          (liftTerminalsSucc B))
        (ArityEmbedding.wordSucc x) (ArityEmbedding.wordSucc y) =
      FTree.freeResp B x y := omegaAritySucc_refine_left B D x y
    _ = FTree.schurSeq (FTree.freeResp (omegaTerminalUnion B D))
      (omegaRefSchedule (omegaTerminalUnion B D) B) x y :=
        (omegaRefSchedule_freeResp (omegaTerminalUnion B D) B
          (omegaTerminalUnion_left B D) x y).symm

theorem omegaInfiniteDegree_no_total_finite_outflux
    (axis : TreeN) (v : OmegaNode axis) :
    ¬ (∀ U : OmegaNode axis → QStar, omegaFiniteOutFlux axis v U) := by
  intro h
  exact omegaLayerVoltage_not_finite axis v (h (omegaLayerVoltage axis v))

theorem omegaInfiniteDegree_no_total_finite_gradient
    (axis : TreeN) (v : OmegaNode axis) :
    ¬ (∀ U : OmegaNode axis → QStar, omegaFiniteGradient axis U) := by
  intro h
  exact omegaLayerVoltage_not_finite_gradient axis v (h (omegaLayerVoltage axis v))

variable {axis : Child b}

theorem omegaAritySucc_chart_terminal_support
    (C : OmegaFiniteResponseChart b axis) (v : OmegaNode axis.idx) :
    omegaChartTerminalAt (omegaChartSucc C) v ↔ omegaChartTerminalAt C v := by
  constructor
  · intro hv
    obtain ⟨z, hz, he⟩ := hv
    obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
    rw [e] at he
    exact ⟨u, hu, (omegaChartSucc_vertex C u).symm.trans he⟩
  · intro hv
    obtain ⟨u, hu, he⟩ := hv
    refine ⟨ArityEmbedding.wordSucc u, ?_, ?_⟩
    · exact inL_mapL ArityEmbedding.wordSucc hu
    · exact (omegaChartSucc_vertex C u).trans he

theorem omegaAritySucc_commonSchur
    (C D : OmegaFiniteResponseChart b axis) :
    ∃ E : OmegaFiniteResponseChart (TreeN.succ b) (Child.inclSucc axis),
      (∀ v : OmegaNode axis.idx,
        omegaChartTerminalAt E v ↔
          omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v) ∧
      OmegaSchurRefines (omegaChartSucc C) E ∧
        OmegaSchurRefines (omegaChartSucc D) E := by
  obtain ⟨E, hE⟩ := omegaChartCommonFinite C D
  let E' := omegaChartSucc E
  have hS : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt E' v ↔
        omegaChartTerminalAt C v ∨ omegaChartTerminalAt D v :=
    fun v => (omegaAritySucc_chart_terminal_support E v).trans (hE v)
  refine ⟨E', hS, ?_, ?_⟩
  · apply omegaSchurRefines_of_support
    intro v hv
    exact (hS v).mpr
      (Or.inl ((omegaAritySucc_chart_terminal_support C v).mp hv))
  · apply omegaSchurRefines_of_support
    intro v hv
    exact (hS v).mpr
      (Or.inr ((omegaAritySucc_chart_terminal_support D v).mp hv))

end Rootless
end LocalStar
