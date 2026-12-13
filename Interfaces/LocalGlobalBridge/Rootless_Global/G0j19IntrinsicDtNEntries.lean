import Rootless_Global.G0j18IntrinsicCrossEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b d : TreeN}
variable {hb : TreeN.PathLT TreeN.zero b} {hd : TreeN.PathLT TreeN.zero d}

def omegaTerminalPoint (v : OmegaNode TreeN.zero) :
    OmegaNode TreeN.zero → QStar := pt v

theorem omegaTerminalPoint_chart
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (x w : Word (Child b)) :
    omegaTerminalPoint (omegaChartVertex C x) (omegaChartVertex C w) =
      pt x w := by
  unfold omegaTerminalPoint
  by_cases h : w = x
  · subst w
    calc
      pt (omegaChartVertex C x) (omegaChartVertex C x) = 𝟙 :=
        pt_self (omegaChartVertex C x)
      _ = pt x x := (pt_self x).symm
  · have hv : omegaChartVertex C w ≠ omegaChartVertex C x := by
      intro he
      exact h (omegaChartVertex_injective C he)
    calc
      pt (omegaChartVertex C x) (omegaChartVertex C w) = 𝟘 :=
        pt_ne hv
      _ = pt x w := (pt_ne h).symm

def OmegaFiniteDtNEntry
    (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaNode TreeN.zero) (A : QStar) : Prop :=
  OmegaFiniteFreeCrossEnergy vs (omegaTerminalPoint x) (omegaTerminalPoint y) A

theorem omegaFiniteDtNEntry_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (x y : OmegaNode TreeN.zero) :
    ∃ A : QStar, OmegaFiniteDtNEntry vs x y A :=
  omegaFiniteFreeCrossEnergy_exists vs hne (omegaTerminalPoint x) (omegaTerminalPoint y)

theorem omegaFiniteDtNEntry_unique
    (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaNode TreeN.zero) (A B : QStar)
    (hA : OmegaFiniteDtNEntry vs x y A)
    (hB : OmegaFiniteDtNEntry vs x y B) : A = B :=
  omegaFiniteFreeCrossEnergy_unique vs (omegaTerminalPoint x) (omegaTerminalPoint y) A B hA hB

theorem omegaFiniteDtNEntry_symm
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (x y : OmegaNode TreeN.zero) (A : QStar)
    (hA : OmegaFiniteDtNEntry vs x y A) :
    OmegaFiniteDtNEntry vs y x A :=
  omegaFiniteFreeCrossEnergy_symm vs hne (omegaTerminalPoint x) (omegaTerminalPoint y) A hA

theorem omegaFiniteDtNEntry_nonneg_diagonal
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (x : OmegaNode TreeN.zero) (A : QStar)
    (hA : OmegaFiniteDtNEntry vs x x A) : 𝟘 ≤ A := by
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne (omegaTerminalPoint x)
  have he : A = E :=
    omegaFiniteFreeCrossEnergy_self vs hne (omegaTerminalPoint x) A E hA hE
  rw [he]
  exact omegaFiniteFreeEnergy_nonneg vs (omegaTerminalPoint x) E hE

theorem omegaFiniteDtNEntry_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (x y : Word (Child b))
    (hx : InL x C.terminals.list)
    (A : QStar)
    (hA : OmegaFiniteDtNEntry vs (omegaChartVertex C x) (omegaChartVertex C y) A) :
    A = omegaChartResponse C x y := by
  have hc := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover
    (omegaTerminalPoint (omegaChartVertex C x))
    (omegaTerminalPoint (omegaChartVertex C y)) A hA
  have hf :
      (fun w => omegaTerminalPoint (omegaChartVertex C x) (omegaChartVertex C w)) =
        pt x := by
    funext w
    exact omegaTerminalPoint_chart C x w
  have hg :
      (fun w => omegaTerminalPoint (omegaChartVertex C y) (omegaChartVertex C w)) =
        pt y := by
    funext w
    exact omegaTerminalPoint_chart C y w
  rw [hf, hg] at hc
  have hHull : InL x (FTree.hull C.terminals).verts :=
    FTree.hull_contains C.terminals hx
  calc
    A = omegaChartFreeCrossEnergy C (pt x) (pt y) := hc
    _ = FTree.dtnMat (FTree.hull C.terminals) C.terminals.memB x y := by
      unfold omegaChartFreeCrossEnergy
      exact (FTree.dtnMat_gram (FTree.hull C.terminals)
        (FTree.hull_bnonempty C.terminals) hHull y).symm
    _ = omegaChartResponse C x y :=
      FTree.dtnMat_eq_freeResp C.terminals
        (fun z hz => FTree.hull_contains C.terminals hz) x y

theorem omegaFiniteDtNEntry_chart_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (x y : Word (Child b))
    (hx : InL x C.terminals.list) :
    OmegaFiniteDtNEntry vs (omegaChartVertex C x) (omegaChartVertex C y)
      (omegaChartResponse C x y) := by
  obtain ⟨A, hA⟩ := omegaFiniteDtNEntry_exists vs hne
    (omegaChartVertex C x) (omegaChartVertex C y)
  have hEq := omegaFiniteDtNEntry_chart vs hne C hcover x y hx A hA
  rw [← hEq]
  exact hA

theorem omegaFiniteDtNEntry_chart_independent
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (hcoverC : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (hcoverD : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v)
    (x y : Word (Child b)) (u w : Word (Child d))
    (hx : InL x C.terminals.list) (hu : InL u D.terminals.list)
    (hxu : omegaChartVertex C x = omegaChartVertex D u)
    (hyw : omegaChartVertex C y = omegaChartVertex D w) :
    omegaChartResponse C x y = omegaChartResponse D u w := by
  obtain ⟨A, hA⟩ := omegaFiniteDtNEntry_exists vs hne
    (omegaChartVertex C x) (omegaChartVertex C y)
  have hc := omegaFiniteDtNEntry_chart vs hne C hcoverC x y hx A hA
  have hA' : OmegaFiniteDtNEntry vs
      (omegaChartVertex D u) (omegaChartVertex D w) A := by
    rw [← hxu, ← hyw]
    exact hA
  have hd' := omegaFiniteDtNEntry_chart vs hne D hcoverD u w hu A hA'
  exact hc.symm.trans hd'

def OmegaFiniteTerminalFlux
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (A : QStar) : Prop :=
  OmegaFiniteFreeCrossEnergy vs g (omegaTerminalPoint x) A

theorem omegaFiniteTerminalFlux_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) :
    ∃ A : QStar, OmegaFiniteTerminalFlux vs g x A :=
  omegaFiniteFreeCrossEnergy_exists vs hne g (omegaTerminalPoint x)

theorem omegaFiniteTerminalFlux_unique
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (A B : QStar)
    (hA : OmegaFiniteTerminalFlux vs g x A)
    (hB : OmegaFiniteTerminalFlux vs g x B) : A = B :=
  omegaFiniteFreeCrossEnergy_unique vs g (omegaTerminalPoint x) A B hA hB

theorem omegaFiniteTerminalFlux_add
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (A B : QStar)
    (hA : OmegaFiniteTerminalFlux vs g x A)
    (hB : OmegaFiniteTerminalFlux vs h x B) :
    OmegaFiniteTerminalFlux vs (fun v => g v + h v) x (A + B) :=
  omegaFiniteFreeCrossEnergy_add_left vs hne g h (omegaTerminalPoint x) A B hA hB

theorem omegaFiniteTerminalFlux_scale
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (A a : QStar)
    (hA : OmegaFiniteTerminalFlux vs g x A) :
    OmegaFiniteTerminalFlux vs (omegaScale TreeN.zero a g) x (a * A) :=
  omegaFiniteFreeCrossEnergy_smul_left vs hne g (omegaTerminalPoint x) A a hA

theorem omegaFiniteTerminalFlux_point
    (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaNode TreeN.zero) (A : QStar) :
    OmegaFiniteTerminalFlux vs (omegaTerminalPoint x) y A ↔
      OmegaFiniteDtNEntry vs x y A := Iff.rfl

end Rootless
end LocalStar
