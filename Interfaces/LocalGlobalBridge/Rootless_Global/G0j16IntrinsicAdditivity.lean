import Rootless_Global.G0j15IntrinsicScaling

open CSR CRing TField TOField ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

theorem harm_add (T : FTree b) {B : Word (Child b) → Bool}
    (hB : T.BNonempty B)
    (f g : Word (Child b) → QStar) :
    ∀ w, InL w T.verts →
      T.harm B (fun x => f x + g x) w =
        T.harm B f w + T.harm B g w := by
  apply harm_eq T hB
  refine ⟨?_, ?_⟩
  · intro w hw hb
    change harm T B f w + harm T B g w = f w + g w
    rw [(harm_spec T hB f).1 w hw hb,
      (harm_spec T hB g).1 w hw hb]
  · intro w hw hb
    change actT T (fun x => harm T B f x + harm T B g x) w = 𝟘
    rw [actT_add, (harm_spec T hB f).2 w hw hb,
      (harm_spec T hB g).2 w hw hb, zero_add]

end FTree

namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaEdgeDrop_add_potentials (axis : TreeN)
    (U V : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun x => U x + V x) e =
      omegaEdgeDrop axis U e + omegaEdgeDrop axis V e := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [neg_add, add_add_add_comm]

def omegaChartCutCertificate_add
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g : Word (Child b) → QStar) :
    OmegaChartOuterCertificate C (FTree.hull C.terminals)
      (fun w => f w + g w) where
  global := fun v => omegaChartFreePotential C f v + omegaChartFreePotential C g v
  terminalCover := by
    intro w hw
    exact FTree.hull_contains C.terminals hw
  agrees := by
    intro w hw
    change omegaChartCutPotential C (FTree.hull C.terminals) f
        (omegaChartVertex C w) +
      omegaChartCutPotential C (FTree.hull C.terminals) g
        (omegaChartVertex C w) =
      FTree.harm (FTree.hull C.terminals) C.terminals.memB
        (fun x => f x + g x) w
    rw [omegaChartCutPotential_agrees C (FTree.hull C.terminals) f w hw,
      omegaChartCutPotential_agrees C (FTree.hull C.terminals) g w hw]
    exact (FTree.harm_add (FTree.hull C.terminals)
      (FTree.hull_bnonempty C.terminals) f g w hw).symm
  noExteriorDrop := by
    intro e he
    have hf : omegaEdgeDrop TreeN.zero
        (omegaChartCutPotential C (FTree.hull C.terminals) f) e = 𝟘 :=
      omegaChartCutPotential_noExterior C (FTree.hull C.terminals) f e he
    have hg : omegaEdgeDrop TreeN.zero
        (omegaChartCutPotential C (FTree.hull C.terminals) g) e = 𝟘 :=
      omegaChartCutPotential_noExterior C (FTree.hull C.terminals) g e he
    have hadd : omegaEdgeDrop TreeN.zero
        (fun x => omegaChartCutPotential C (FTree.hull C.terminals) f x +
          omegaChartCutPotential C (FTree.hull C.terminals) g x) e =
        omegaEdgeDrop TreeN.zero
          (omegaChartCutPotential C (FTree.hull C.terminals) f) e +
        omegaEdgeDrop TreeN.zero
          (omegaChartCutPotential C (FTree.hull C.terminals) g) e :=
      omegaEdgeDrop_add_potentials TreeN.zero
        (omegaChartCutPotential C (FTree.hull C.terminals) f)
        (omegaChartCutPotential C (FTree.hull C.terminals) g) e
    have hzero : omegaEdgeDrop TreeN.zero
        (omegaChartCutPotential C (FTree.hull C.terminals) f) e +
        omegaEdgeDrop TreeN.zero
          (omegaChartCutPotential C (FTree.hull C.terminals) g) e = 𝟘 := by
      calc
        _ = 𝟘 + omegaEdgeDrop TreeN.zero
            (omegaChartCutPotential C (FTree.hull C.terminals) g) e :=
          congrArg (fun x : QStar => x +
            omegaEdgeDrop TreeN.zero
              (omegaChartCutPotential C (FTree.hull C.terminals) g) e) hf
        _ = 𝟘 + 𝟘 := congrArg (fun x : QStar => 𝟘 + x) hg
        _ = 𝟘 := zero_add (𝟘 : QStar)
    exact hadd.trans hzero

theorem omegaChartFreePotential_add
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f g : Word (Child b) → QStar) :
    omegaChartFreePotential C (fun w => f w + g w) =
      (fun v => omegaChartFreePotential C f v + omegaChartFreePotential C g v) := by
  funext v
  have h := omegaChartOuterCertificate_unique_zero C
    (FTree.hull C.terminals) (fun w => f w + g w)
    (omegaChartCutCertificate C (fun w => f w + g w))
    (omegaChartCutCertificate_add C f g) v
  change omegaChartFreePotential C (fun w => f w + g w) v =
    omegaChartFreePotential C f v + omegaChartFreePotential C g v at h
  exact h

theorem omegaFiniteFreeResponse_eq_chart
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧
        omegaChartVertex C w = v)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    U = omegaChartFreePotential C (fun w => g (omegaChartVertex C w)) ∧
      E = omegaChartFreeEnergy C (fun w => g (omegaChartVertex C w)) := by
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have htrace : ∀ v, InL v vs → omegaChartFreePotential C f v = g v :=
    (omegaFiniteTerminals_trace_iff vs C hcover g
      (omegaChartFreePotential C f)).mpr (omegaChartFreePotential_trace C f)
  have hcanonical : OmegaFiniteFreeResponse vs g
      (omegaChartFreePotential C f) (omegaChartFreeEnergy C f) := by
    refine ⟨htrace, omegaChartFreePotential_energyBound C f, ?_⟩
    intro V M hV hM
    exact omegaChartFreeEnergy_le_bound C f V M
      ((omegaFiniteTerminals_trace_iff vs C hcover g V).mp hV) hM
  exact omegaFiniteFreeResponse_unique vs hne g U
    (omegaChartFreePotential C f) E (omegaChartFreeEnergy C f) hU hcanonical

theorem omegaFiniteFreeResponse_add
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V F) :
    ∃ G : QStar, OmegaFiniteFreeResponse vs
      (fun v => g v + h v) (fun v => U v + V v) G := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let k : Word (Child b) → QStar := fun w => h (omegaChartVertex C w)
  have hUeq : U = omegaChartFreePotential C f :=
    (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).1
  have hVeq : V = omegaChartFreePotential C k :=
    (omegaFiniteFreeResponse_eq_chart vs hne h V F C hcover hV).1
  have hAdd : (fun v => U v + V v) =
      omegaChartFreePotential C (fun w => f w + k w) := by
    funext v
    rw [hUeq, hVeq]
    exact (congrFun (omegaChartFreePotential_add C f k) v).symm
  have hTrace : ∀ v, InL v vs →
      omegaChartFreePotential C (fun w => f w + k w) v = g v + h v :=
    (omegaFiniteTerminals_trace_iff vs C hcover (fun v => g v + h v)
      (omegaChartFreePotential C (fun w => f w + k w))).mpr
      (omegaChartFreePotential_trace C (fun w => f w + k w))
  have hCanonical : OmegaFiniteFreeResponse vs (fun v => g v + h v)
      (omegaChartFreePotential C (fun w => f w + k w))
      (omegaChartFreeEnergy C (fun w => f w + k w)) := by
    refine ⟨hTrace, omegaChartFreePotential_energyBound C (fun w => f w + k w), ?_⟩
    intro W M hW hBound
    exact omegaChartFreeEnergy_le_bound C (fun w => f w + k w) W M
      ((omegaFiniteTerminals_trace_iff vs C hcover
        (fun v => g v + h v) W).mp hW) hBound
  refine ⟨omegaChartFreeEnergy C (fun w => f w + k w), ?_⟩
  rw [hAdd]
  exact hCanonical

theorem omegaFiniteFreeResponse_add_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g h U V W : OmegaNode TreeN.zero → QStar) (E F G : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V F)
    (hW : OmegaFiniteFreeResponse vs (fun v => g v + h v) W G) :
    W = (fun v => U v + V v) := by
  obtain ⟨H, hSum⟩ := omegaFiniteFreeResponse_add vs hne g h U V E F hU hV
  exact omegaFiniteFreeResponse_unique_potential vs hne
    (fun v => g v + h v) W (fun v => U v + V v) G H hW hSum

end Rootless
end LocalStar
