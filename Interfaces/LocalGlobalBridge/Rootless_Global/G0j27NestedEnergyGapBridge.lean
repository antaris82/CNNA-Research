import Rootless_Global.G0j26FiniteEnergyOrthogonality
import Rootless_Global.G0j22IntrinsicSchurRefinement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaNestedChart_hull_sub
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    ∀ w, InL w
      (FTree.hull (omegaNestedChart vs ws hne hsubset C hcover).terminals).verts →
      InL w (FTree.hull C.terminals).verts := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  have hroot : InL ([] : Word (Child b)) (FTree.hull C.terminals).verts :=
    FTree.hullOf_root C.terminals.list C.terminals.nonempty
  have hterm : ∀ w, InL w D.terminals.list →
      InL w (FTree.hull C.terminals).verts := by
    intro w hw
    exact FTree.hull_contains C.terminals
      (omegaNestedChart_incl vs ws hne hsubset C hcover w hw)
  exact FTree.hull_minimal D.terminals hroot hterm

theorem omegaNestedChart_harm_orthogonal
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v) :
    FTree.ebilT (FTree.hull C.terminals)
      (FTree.harm (FTree.hull C.terminals)
        (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
        (fun w => g (omegaChartVertex C w)))
      (fun w =>
        FTree.harm (FTree.hull C.terminals) C.terminals.memB
          (fun x => h (omegaChartVertex C x)) w +
        -FTree.harm (FTree.hull C.terminals)
          (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
          (fun x => g (omegaChartVertex C x)) w) = 𝟘 := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let T := FTree.hull C.terminals
  have hsub : ∀ w, InL w T.verts → D.terminals.memB w = true →
      C.terminals.memB w = true := by
    intro w _ hw
    exact memB_true (omegaNestedChart_incl vs ws hne hsubset C hcover
      w (FTree.terminal_mem_list hw))
  have hbS : T.BNonempty D.terminals.memB := by
    exact FTree.bnonempty_sub
      (omegaNestedChart_hull_sub vs ws hne hsubset C hcover)
      (FTree.hull_bnonempty D.terminals)
  have hbB : T.BNonempty C.terminals.memB := FTree.hull_bnonempty C.terminals
  have hdata : ∀ w, InL w T.verts → D.terminals.memB w = true →
      g (omegaChartVertex C w) = h (omegaChartVertex C w) := by
    intro w _ hw
    have hmem := (omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mp
      (FTree.terminal_mem_list hw)
    exact hagree (omegaChartVertex C w) hmem.2
  exact FTree.harm_nested_orthogonal T hbS hbB hsub
    (fun w => g (omegaChartVertex C w))
    (fun w => h (omegaChartVertex C w)) hdata

theorem omegaFiniteFreeEnergy_nested_gap_chart
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v)
    (E F : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy ws h F) :
    F = E +
      FTree.energyT (FTree.hull C.terminals)
        (fun w =>
          FTree.harm (FTree.hull C.terminals) C.terminals.memB
            (fun x => h (omegaChartVertex C x)) w +
          -FTree.harm (FTree.hull C.terminals)
            (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
            (fun x => g (omegaChartVertex C x)) w) := by
  let D := omegaNestedChart vs ws hne hsubset C hcover
  let T := FTree.hull C.terminals
  let S := FTree.hull D.terminals
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let k : Word (Child b) → QStar := fun w => h (omegaChartVertex C w)
  have hinc : ∀ w, InL w S.verts → InL w T.verts :=
    omegaNestedChart_hull_sub vs ws hne hsubset C hcover
  have hterm : ∀ w, InL w T.verts → D.terminals.memB w = true →
      InL w S.verts := by
    intro w _ hw
    exact FTree.hull_contains D.terminals (FTree.terminal_mem_list hw)
  have hbS : S.BNonempty D.terminals.memB := FTree.hull_bnonempty D.terminals
  have hbB : T.BNonempty C.terminals.memB := FTree.hull_bnonempty C.terminals
  have hsub : ∀ w, InL w T.verts → D.terminals.memB w = true →
      C.terminals.memB w = true := by
    intro w _ hw
    exact memB_true (omegaNestedChart_incl vs ws hne hsubset C hcover
      w (FTree.terminal_mem_list hw))
  have hdata : ∀ w, InL w T.verts → D.terminals.memB w = true →
      f w = k w := by
    intro w _ hw
    have hm := (omegaNestedChart_terminal_iff vs ws hne hsubset C hcover w).mp
      (FTree.terminal_mem_list hw)
    exact hagree (omegaChartVertex C w) hm.2
  obtain ⟨U, hU⟩ := hE
  obtain ⟨V, hV⟩ := hF
  have hsmall := (omegaFiniteFreeResponse_eq_chart vs hne g U E D
    (omegaNestedChart_cover vs ws hne hsubset C hcover) hU).2
  have hdataEq : (fun w => g (omegaChartVertex D w)) = f := by
    funext w
    exact congrArg g (omegaNestedChart_vertex vs ws hne hsubset C hcover w)
  rw [hdataEq] at hsmall
  have hE' : E = FTree.energyT T (FTree.harm T D.terminals.memB f) := by
    change E = FTree.energyT S (FTree.harm S D.terminals.memB f) at hsmall
    calc
      E = FTree.energyT S (FTree.harm S D.terminals.memB f) := hsmall
      _ = FTree.energyT T (FTree.harm T D.terminals.memB f) :=
        (FTree.energy_sub_trace hinc hterm hbS f).symm
  have hlarge := (omegaFiniteFreeResponse_eq_chart ws
    (by obtain ⟨v, hv⟩ := hne; exact ⟨v, hsubset v hv⟩)
    h V F C hcover hV).2
  have hF' : F = FTree.energyT T (FTree.harm T C.terminals.memB k) := hlarge
  calc
    F = FTree.energyT T (FTree.harm T C.terminals.memB k) := hF'
    _ = FTree.energyT T (FTree.harm T D.terminals.memB f) +
        FTree.energyT T (fun w =>
          FTree.harm T C.terminals.memB k w +
            -FTree.harm T D.terminals.memB f w) :=
        FTree.harm_nested_energy_gap_exact T
          (FTree.bnonempty_sub hinc hbS) hbB hsub f k hdata
    _ = E + FTree.energyT T (fun w =>
          FTree.harm T C.terminals.memB k w +
            -FTree.harm T D.terminals.memB f w) := by
        rw [hE']

theorem omegaFiniteFreeEnergy_nested_gap_exists
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → g v = h v)
    (E F : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy ws h F) :
    ∃ (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
        (C : OmegaFiniteResponseChart b (zeroAxis hb))
        (hcover : ∀ v : OmegaNode TreeN.zero,
          InL v ws ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v),
      F = E + FTree.energyT (FTree.hull C.terminals)
        (fun w =>
          FTree.harm (FTree.hull C.terminals) C.terminals.memB
            (fun x => h (omegaChartVertex C x)) w +
          -FTree.harm (FTree.hull C.terminals)
            (omegaNestedChart vs ws hne hsubset C hcover).terminals.memB
            (fun x => g (omegaChartVertex C x)) w) := by
  have hneW : ∃ v, InL v ws := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hsubset v hv⟩
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists ws hneW
  exact ⟨b, hb, C, hcover,
    omegaFiniteFreeEnergy_nested_gap_chart vs ws hne hsubset C hcover
      g h hagree E F hE hF⟩

end Rootless
end LocalStar
