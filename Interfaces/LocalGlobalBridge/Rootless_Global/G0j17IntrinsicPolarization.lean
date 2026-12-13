import Rootless_Global.G0j16IntrinsicAdditivity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

def omegaChartFreeCrossEnergy
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g : Word (Child b) → QStar) : QStar :=
  FTree.ebilT (FTree.hull C.terminals)
    (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)
    (FTree.harm (FTree.hull C.terminals) C.terminals.memB g)

theorem omegaChartFreeCrossEnergy_symm
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g : Word (Child b) → QStar) :
    omegaChartFreeCrossEnergy C f g = omegaChartFreeCrossEnergy C g f := by
  unfold omegaChartFreeCrossEnergy
  exact FTree.ebilT_comm (FTree.hull C.terminals) _ _

theorem omegaChartFreeCrossEnergy_add_left
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g h : Word (Child b) → QStar) :
    omegaChartFreeCrossEnergy C (fun w => f w + g w) h =
      omegaChartFreeCrossEnergy C f h + omegaChartFreeCrossEnergy C g h := by
  unfold omegaChartFreeCrossEnergy
  let T := FTree.hull C.terminals
  have hh : ∀ w, InL w T.verts →
      T.harm C.terminals.memB (fun x => f x + g x) w =
        T.harm C.terminals.memB f w + T.harm C.terminals.memB g w :=
    FTree.harm_add T (FTree.hull_bnonempty C.terminals) f g
  have hcong :
      FTree.ebilT T (T.harm C.terminals.memB (fun x => f x + g x))
          (T.harm C.terminals.memB h) =
        FTree.ebilT T
          (fun x => T.harm C.terminals.memB f x + T.harm C.terminals.memB g x)
          (T.harm C.terminals.memB h) :=
    Energy.ebilT_congr T hh (fun _ _ => rfl)
  exact hcong.trans (Energy.ebilT_add_left T
    (T.harm C.terminals.memB f) (T.harm C.terminals.memB g)
    (T.harm C.terminals.memB h))

theorem omegaChartFreeCrossEnergy_add_right
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g h : Word (Child b) → QStar) :
    omegaChartFreeCrossEnergy C f (fun w => g w + h w) =
      omegaChartFreeCrossEnergy C f g + omegaChartFreeCrossEnergy C f h := by
  calc
    omegaChartFreeCrossEnergy C f (fun w => g w + h w) =
        omegaChartFreeCrossEnergy C (fun w => g w + h w) f :=
      omegaChartFreeCrossEnergy_symm C f (fun w => g w + h w)
    _ = omegaChartFreeCrossEnergy C g f + omegaChartFreeCrossEnergy C h f :=
      omegaChartFreeCrossEnergy_add_left C g h f
    _ = omegaChartFreeCrossEnergy C f g + omegaChartFreeCrossEnergy C f h := by
      rw [omegaChartFreeCrossEnergy_symm C g f,
        omegaChartFreeCrossEnergy_symm C h f]

theorem omegaChartFreeEnergy_polarization
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g : Word (Child b) → QStar) :
    omegaChartFreeEnergy C (fun w => f w + g w) =
      omegaChartFreeEnergy C f +
        (𝟙 + 𝟙) * omegaChartFreeCrossEnergy C f g +
        omegaChartFreeEnergy C g := by
  unfold omegaChartFreeEnergy omegaChartFreeCrossEnergy
  let T := FTree.hull C.terminals
  have hh : ∀ w, InL w T.verts →
      T.harm C.terminals.memB (fun x => f x + g x) w =
        T.harm C.terminals.memB f w + T.harm C.terminals.memB g w :=
    FTree.harm_add T (FTree.hull_bnonempty C.terminals) f g
  calc
    FTree.energyT T (T.harm C.terminals.memB (fun x => f x + g x)) =
        FTree.energyT T
          (fun w => T.harm C.terminals.memB f w + T.harm C.terminals.memB g w) :=
      FTree.energyT_congr_fun T hh
    _ = FTree.energyT T (T.harm C.terminals.memB f) +
          (𝟙 + 𝟙) *
            FTree.ebilT T (T.harm C.terminals.memB f)
              (T.harm C.terminals.memB g) +
          FTree.energyT T (T.harm C.terminals.memB g) :=
      FTree.energyT_add T
        (T.harm C.terminals.memB f) (T.harm C.terminals.memB g)

theorem omegaFiniteFreeEnergy_polarization_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g h : OmegaNode TreeN.zero → QStar)
    (E F G : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy vs h F)
    (hG : OmegaFiniteFreeEnergy vs (fun v => g v + h v) G) :
    G = E + (𝟙 + 𝟙) *
      omegaChartFreeCrossEnergy C
        (fun w => g (omegaChartVertex C w))
        (fun w => h (omegaChartVertex C w)) + F := by
  obtain ⟨U, hU⟩ := hE
  obtain ⟨V, hV⟩ := hF
  obtain ⟨W, hW⟩ := hG
  have hEC := (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  have hFC := (omegaFiniteFreeResponse_eq_chart vs hne h V F C hcover hV).2
  have hGC := (omegaFiniteFreeResponse_eq_chart vs hne
    (fun v => g v + h v) W G C hcover hW).2
  rw [hGC, hEC, hFC]
  exact omegaChartFreeEnergy_polarization C
    (fun w => g (omegaChartVertex C w))
    (fun w => h (omegaChartVertex C w))

theorem omegaFiniteFreeEnergy_polarization_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h : OmegaNode TreeN.zero → QStar)
    (E F G : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy vs h F)
    (hG : OmegaFiniteFreeEnergy vs (fun v => g v + h v) G) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ C : OmegaFiniteResponseChart b (zeroAxis hb),
        (∀ v : OmegaNode TreeN.zero,
          InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) ∧
        G = E + (𝟙 + 𝟙) *
          omegaChartFreeCrossEnergy C
            (fun w => g (omegaChartVertex C w))
            (fun w => h (omegaChartVertex C w)) + F := by
  obtain ⟨d, hd, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  exact ⟨d, hd, C, hcover,
    omegaFiniteFreeEnergy_polarization_chart vs hne C hcover g h E F G hE hF hG⟩

end Rootless
end LocalStar
