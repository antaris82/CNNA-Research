import Rootless_Global.G0j28ExactPrimitiveEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaExactPrimitiveEnergy_of_carrier (axis : TreeN)
    (U : OmegaNode axis → QStar) (L : List (OmegaOrientedEdge axis))
    (hnd : NodupL L)
    (hout : ∀ e, ¬ InL e L → omegaEdgeDrop axis U e = 𝟘) :
    OmegaExactPrimitiveEnergy axis U (omegaEnergyOn axis U L) := by
  constructor
  · intro F hF
    unfold omegaEnergyOn
    apply omegaSupportedSum_le L F hnd hF
    · intro e
      exact mul_self_nonneg _
    · intro e he
      unfold omegaEdgeCost
      rw [hout e he]
      exact zero_mul _
  · intro M hM
    exact hM L hnd

theorem omegaNestedChart_small_energy_on_large
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    E = FTree.energyT (FTree.hull C.terminals)
      (FTree.harm (FTree.hull C.terminals)
        (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
        (fun w => g (omegaChartVertex C w))) := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let T := FTree.hull C.terminals
  let S := FTree.hull D.terminals
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have hinc : ∀ w, InL w S.verts → InL w T.verts :=
    omegaNestedChart_hull_sub vs ws hne hsubset C hcover
  have hterm : ∀ w, InL w T.verts → D.terminals.memB w = true →
      InL w S.verts := by
    intro w _ hw
    exact FTree.hull_contains D.terminals (FTree.terminal_mem_list hw)
  have hbS : S.BNonempty D.terminals.memB := FTree.hull_bnonempty D.terminals
  have hsmall := (omegaFiniteFreeResponse_eq_chart vs hne g U E D
    (omegaNestedChart_cover vs ws hne hsubset C hcover) hU).2
  have hdataEq : (fun w => g (omegaChartVertex D w)) = f := by
    funext w
    exact congrArg g (omegaNestedChart_vertex vs ws hne hsubset C hcover w)
  rw [hdataEq] at hsmall
  change E = FTree.energyT S (FTree.harm S D.terminals.memB f) at hsmall
  exact hsmall.trans (FTree.energy_sub_trace hinc hterm hbS f).symm

theorem omegaNestedChart_small_trace_and_exterior
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    (∀ w, InL w (FTree.hull C.terminals).verts →
      U (omegaChartVertex C w) =
        FTree.harm (FTree.hull C.terminals)
          (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
          (fun x => g (omegaChartVertex C x)) w) ∧
    (∀ e, ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges) →
      omegaEdgeDrop TreeN.zero U e = 𝟘) := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let T := FTree.hull C.terminals
  let S := FTree.hull D.terminals
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have hinc : ∀ w, InL w S.verts → InL w T.verts :=
    omegaNestedChart_hull_sub vs ws hne hsubset C hcover
  have hbS : T.BNonempty D.terminals.memB :=
    FTree.bnonempty_sub hinc (FTree.hull_bnonempty D.terminals)
  have hE : E = FTree.energyT T (FTree.harm T D.terminals.memB f) :=
    omegaNestedChart_small_energy_on_large vs ws hne hsubset C hcover g U E hU
  have hTrace : ∀ w, InL w T.verts → D.terminals.memB w = true →
      U (omegaChartVertex D w) = f w := by
    intro w _ hw
    have hv : InL (omegaChartVertex C w) vs :=
      ((omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mp
        (FTree.terminal_mem_list hw)).2
    change U (omegaChartVertex C w) = g (omegaChartVertex C w)
    exact hU.1 _ hv
  have hBound : omegaEnergyBound TreeN.zero U
      (FTree.energyT T (FTree.harm T D.terminals.memB f)) := by
    rw [← hE]
    exact hU.2.1
  constructor
  · intro w hw
    have hAgree := omegaChart_optimal_agrees D T hbS f U hTrace hBound w hw
    change U (omegaChartVertex C w) = FTree.harm T D.terminals.memB f w at hAgree
    exact hAgree
  · intro e he
    have heD : ¬ InL e (mapL (omegaChartOrientedEdge D) T.edges) := by
      change ¬ InL e (mapL (omegaChartOrientedEdge C) T.edges)
      exact he
    exact omegaChart_optimal_noExteriorDrop D T hbS f U hTrace hBound e heD

theorem omegaFiniteFreeResponse_nested_exact_gap_chart
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v)
    (E F G : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F)
    (hG : OmegaExactPrimitiveEnergy TreeN.zero (fun v => V v + -U v) G) :
    F = E + G := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let T := FTree.hull C.terminals
  let L := mapL (omegaChartOrientedEdge C) T.edges
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let k : Word (Child b) → QStar := fun w => h (omegaChartVertex C w)
  let W : OmegaNode TreeN.zero → QStar := fun v => V v + -U v
  have hnd : NodupL L := omegaChartOrientedEdges_nodup C T
  have hsmall := omegaNestedChart_small_trace_and_exterior vs ws hne
    hsubset C hcover g U E hU
  have hneW : ∃ v, InL v ws := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hsubset v hv⟩
  have hlarge : ∀ w, InL w T.verts →
      V (omegaChartVertex C w) = FTree.harm T C.terminals.memB k w := by
    intro w hw
    have hv := (omegaFiniteFreeResponse_eq_chart ws hneW h V F C hcover hV).1
    rw [hv]
    exact (omegaChartCutCertificate C k).agrees w hw
  have hOutV : ∀ e, ¬ InL e L → omegaEdgeDrop TreeN.zero V e = 𝟘 := by
    intro e he
    exact omegaFiniteFreeResponse_exterior_zero ws hneW h V F hV C hcover e he
  have hNeg : (fun v => -U v) = omegaScale TreeN.zero (-𝟙) U := by
    funext v
    change -U v = (-𝟙) * U v
    rw [neg_mul, one_mul]
  have hOutW : ∀ e, ¬ InL e L → omegaEdgeDrop TreeN.zero W e = 𝟘 := by
    intro e he
    have hUzero : omegaEdgeDrop TreeN.zero U e = 𝟘 := hsmall.2 e he
    have hVzero : omegaEdgeDrop TreeN.zero V e = 𝟘 := hOutV e he
    have hNegDrop : omegaEdgeDrop TreeN.zero (fun v => -U v) e = 𝟘 := by
      calc
        omegaEdgeDrop TreeN.zero (fun v => -U v) e =
            omegaEdgeDrop TreeN.zero (omegaScale TreeN.zero (-𝟙) U) e :=
          congrArg (fun P : OmegaNode TreeN.zero → QStar =>
            omegaEdgeDrop TreeN.zero P e) hNeg
        _ = (-𝟙) * omegaEdgeDrop TreeN.zero U e :=
          omegaEdgeDrop_scale TreeN.zero (-𝟙) U e
        _ = (-𝟙) * 𝟘 :=
          congrArg (fun a : QStar => (-𝟙) * a) hUzero
        _ = 𝟘 := mul_zero _
    calc
      omegaEdgeDrop TreeN.zero W e =
          omegaEdgeDrop TreeN.zero V e +
            omegaEdgeDrop TreeN.zero (fun v => -U v) e :=
        omegaEdgeDrop_add_potentials TreeN.zero V (fun v => -U v) e
      _ = 𝟘 := by
        rw [hVzero, hNegDrop, zero_add]
  have hExact : OmegaExactPrimitiveEnergy TreeN.zero W
      (omegaEnergyOn TreeN.zero W L) :=
    omegaExactPrimitiveEnergy_of_carrier TreeN.zero W L hnd hOutW
  have hGval : G = omegaEnergyOn TreeN.zero W L :=
    omegaExactPrimitiveEnergy_unique TreeN.zero W G
      (omegaEnergyOn TreeN.zero W L) hG hExact
  have hpoint : ∀ w, InL w T.verts →
      (FTree.harm T C.terminals.memB k w +
        -FTree.harm T D.terminals.memB f w) = W (omegaChartVertex C w) := by
    intro w hw
    change FTree.harm T C.terminals.memB k w +
      -FTree.harm T D.terminals.memB f w =
      V (omegaChartVertex C w) + -U (omegaChartVertex C w)
    rw [hlarge w hw, hsmall.1 w hw]
  calc
    F = E + FTree.energyT T (fun w =>
        FTree.harm T C.terminals.memB k w +
          -FTree.harm T D.terminals.memB f w) :=
      omegaFiniteFreeEnergy_nested_gap_chart vs ws hne hsubset C hcover
        g h hagree E F ⟨U, hU⟩ ⟨V, hV⟩
    _ = E + FTree.energyT T (fun w => W (omegaChartVertex C w)) := by
      exact congrArg (fun a : QStar => E + a)
        (FTree.energyT_congr_fun T hpoint)
    _ = E + omegaEnergyOn TreeN.zero W L :=
      congrArg (fun a : QStar => E + a) (omegaChartEnergy_eq C T W).symm
    _ = E + G := congrArg (fun a : QStar => E + a) hGval.symm

theorem omegaFiniteFreeResponse_nested_exact_gap
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v)
    (E F G : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F)
    (hG : OmegaExactPrimitiveEnergy TreeN.zero (fun v => V v + -U v) G) :
    F = E + G := by
  have hneW : ∃ v, InL v ws := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hsubset v hv⟩
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists ws hneW
  exact omegaFiniteFreeResponse_nested_exact_gap_chart vs ws hne hsubset
    C hcover g h U V hagree E F G hU hV hG

theorem omegaFiniteFreeResponse_nested_exact_gap_exists
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v)
    (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F) :
    ∃ G : QStar,
      OmegaExactPrimitiveEnergy TreeN.zero (fun v => V v + -U v) G ∧
        F = E + G := by
  have hneW : ∃ v, InL v ws := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hsubset v hv⟩
  obtain ⟨G, hG⟩ := omegaFiniteFreeResponse_difference_exact_exists
    vs ws hne hneW g h U V E F hU hV
  exact ⟨G, hG,
    omegaFiniteFreeResponse_nested_exact_gap vs ws hne hsubset
      g h U V hagree E F G hU hV hG⟩

end Rootless
end LocalStar
