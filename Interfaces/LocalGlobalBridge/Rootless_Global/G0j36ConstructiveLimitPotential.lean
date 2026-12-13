import Rootless_Global.G0j35ExactLimitGradientEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaDataWalk_descend (axis : TreeN) (v : OmegaNode axis) :
    (w : Word TreeN) → OmegaDataWalk axis v (omegaDescend axis v w)
  | [] => OmegaDataWalk.refl v
  | c :: w =>
      OmegaDataWalk.trans (omegaDataWalk_descend axis v w)
        (OmegaDataWalk.forward (omegaDescend axis v w) c)

def omegaSpineOriginData (z : TreeZ) :
    OmegaDataWalk TreeN.zero (OmegaNode.spine TreeZ.zeroZ) (OmegaNode.spine z) := by
  have hp := omegaDataWalk_descend TreeN.zero
    (OmegaNode.spine TreeZ.zeroZ) (Word.rep TreeN.zero z.pos)
  rw [omega_spine_repeat, TreeZ.zero_add'] at hp
  have hn := omegaDataWalk_descend TreeN.zero
    (OmegaNode.spine (TreeZ.ofN z.pos + -TreeZ.ofN z.neg))
    (Word.rep TreeN.zero z.neg)
  rw [omega_spine_repeat] at hn
  have hc : (TreeZ.ofN z.pos + -TreeZ.ofN z.neg) + TreeZ.ofN z.neg =
      TreeZ.ofN z.pos := by
    calc
      (TreeZ.ofN z.pos + -TreeZ.ofN z.neg) + TreeZ.ofN z.neg =
          TreeZ.ofN z.pos + (-TreeZ.ofN z.neg + TreeZ.ofN z.neg) :=
        TreeZ.add_assoc' _ _ _
      _ = TreeZ.ofN z.pos + TreeZ.zeroZ := by
        rw [TreeZ.neg_add_cancel']
      _ = TreeZ.ofN z.pos := by
        rw [TreeZ.add_comm' (TreeZ.ofN z.pos) TreeZ.zeroZ, TreeZ.zero_add']
  rw [hc] at hn
  have hw := OmegaDataWalk.trans hp (OmegaDataWalk.reverse hn)
  have hz : TreeZ.ofN z.pos + -TreeZ.ofN z.neg = z := by
    rw [← TreeZ.mkZ_eq_sub z.pos z.neg]
    exact TreeZ.mkZ_self z
  rw [hz] at hw
  exact hw

def omegaCanonicalToOriginData :
    (v : OmegaNode TreeN.zero) →
      OmegaDataWalk TreeN.zero v (OmegaNode.spine TreeZ.zeroZ)
  | .spine z => OmegaDataWalk.reverse (omegaSpineOriginData z)
  | .side z c hc w => by
      have hs := omegaDataWalk_descend TreeN.zero
        (OmegaNode.spine z) (w ++ [c])
      rw [omega_side_from_spine z c hc w] at hs
      exact OmegaDataWalk.trans (OmegaDataWalk.reverse hs)
        (OmegaDataWalk.reverse (omegaSpineOriginData z))

def omegaCanonicalDataWalk (u v : OmegaNode TreeN.zero) :
    OmegaDataWalk TreeN.zero u v :=
  OmegaDataWalk.trans (omegaCanonicalToOriginData u)
    (OmegaDataWalk.reverse (omegaCanonicalToOriginData v))

def omegaChainLimitPotential
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) : TreeR QStar :=
  omegaDataWalkGradientIntegral C μ hμ (omegaCanonicalDataWalk v anchor)

theorem omegaChainLimitPotential_spec
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    OmegaLimitPotentialValue C μ hμ anchor v
      (omegaChainLimitPotential C μ hμ anchor v) := by
  exact ⟨omegaCanonicalDataWalk v anchor, rfl⟩

theorem omegaChainLimitPotential_characterization
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) (x : TreeR QStar) :
    OmegaLimitPotentialValue C μ hμ anchor v x ↔
      x = omegaChainLimitPotential C μ hμ anchor v := by
  constructor
  · intro hx
    exact omegaLimitPotentialValue_unique C μ hμ anchor v x
      (omegaChainLimitPotential C μ hμ anchor v) hx
      (omegaChainLimitPotential_spec C μ hμ anchor v)
  · intro hx
    rw [hx]
    exact omegaChainLimitPotential_spec C μ hμ anchor v

theorem omegaChainLimitPotential_gauge
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    omegaChainLimitPotential C μ hμ anchor anchor = 𝟘 := by
  exact omegaLimitPotentialValue_unique C μ hμ anchor anchor
    (omegaChainLimitPotential C μ hμ anchor anchor) 𝟘
    (omegaChainLimitPotential_spec C μ hμ anchor anchor)
    (omegaLimitPotentialValue_gauge C μ hμ anchor)

theorem omegaChainLimitPotential_edge
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaChainLimitPotential C μ hμ anchor v +
      -omegaChainLimitPotential C μ hμ anchor (omegaStep TreeN.zero v c) =
      omegaChainLimitGradient C μ hμ (v, c) := by
  exact omegaLimitPotentialValue_edge C μ hμ anchor v c
    (omegaChainLimitPotential C μ hμ anchor v)
    (omegaChainLimitPotential C μ hμ anchor (omegaStep TreeN.zero v c))
    (omegaChainLimitPotential_spec C μ hμ anchor v)
    (omegaChainLimitPotential_spec C μ hμ anchor (omegaStep TreeN.zero v c))

theorem omegaChainLimitPotential_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (C.potential n v + -C.potential n anchor))
      (omegaChainLimitPotential C μ hμ anchor v) := by
  exact omegaLimitPotentialValue_converges C μ hμ anchor v
    (omegaChainLimitPotential C μ hμ anchor v)
    (omegaChainLimitPotential_spec C μ hμ anchor v)

theorem omegaChainLimitPotential_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    (anchor v : OmegaNode TreeN.zero) :
    omegaChainLimitPotential C μ hμ anchor v =
      omegaChainLimitPotential C ν hν anchor v := by
  exact omegaLimitPotentialValue_unique C ν hν anchor v
    (omegaChainLimitPotential C μ hμ anchor v)
    (omegaChainLimitPotential C ν hν anchor v)
    (omegaLimitPotentialValue_modulus_independent C μ ν hμ hν anchor v
      (omegaChainLimitPotential C μ hμ anchor v)
      (omegaChainLimitPotential_spec C μ hμ anchor v))
    (omegaChainLimitPotential_spec C ν hν anchor v)

theorem omegaChainLimitPotential_change_anchor
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (a b v : OmegaNode TreeN.zero) :
    omegaChainLimitPotential C μ hμ a v +
      omegaChainLimitPotential C μ hμ b a =
      omegaChainLimitPotential C μ hμ b v := by
  let p := omegaCanonicalDataWalk v a
  let q := omegaCanonicalDataWalk a b
  let r := omegaCanonicalDataWalk v b
  calc
    omegaChainLimitPotential C μ hμ a v +
        omegaChainLimitPotential C μ hμ b a =
        omegaDataWalkGradientIntegral C μ hμ (OmegaDataWalk.trans p q) :=
      (omegaDataWalkGradientIntegral_trans C μ hμ p q).symm
    _ = omegaChainLimitPotential C μ hμ b v :=
      omegaDataWalkGradientIntegral_path_independent C μ hμ
        (OmegaDataWalk.trans p q) r

def omegaRealEdgeDrop
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  V e.1 + -V (omegaStep TreeN.zero e.1 e.2)

def omegaRealEdgeCost
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  omegaRealEdgeDrop V e * omegaRealEdgeDrop V e

def omegaRealEnergyOn
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) : TreeR QStar :=
  SComplex.sumRL F (omegaRealEdgeCost V)

theorem omegaChainLimitPotential_realEdgeDrop
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaChainLimitPotential C μ hμ anchor) e =
      omegaChainLimitGradient C μ hμ e := by
  cases e with
  | mk v c =>
      change omegaChainLimitPotential C μ hμ anchor v +
        -omegaChainLimitPotential C μ hμ anchor (omegaStep TreeN.zero v c) =
        omegaChainLimitGradient C μ hμ (v, c)
      exact omegaChainLimitPotential_edge C μ hμ anchor v c

theorem omegaChainLimitPotential_realEdgeCost
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaChainLimitPotential C μ hμ anchor) e =
      omegaLimitEdgeCost C μ hμ e := by
  unfold omegaRealEdgeCost omegaLimitEdgeCost
  rw [omegaChainLimitPotential_realEdgeDrop C μ hμ anchor e]

theorem omegaChainLimitPotential_realEnergyOn
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaChainLimitPotential C μ hμ anchor) F =
      omegaLimitEnergyOn C μ hμ F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (omegaChainLimitPotential C μ hμ anchor) e +
        omegaRealEnergyOn (omegaChainLimitPotential C μ hμ anchor) es =
        omegaLimitEdgeCost C μ hμ e + omegaLimitEnergyOn C μ hμ es
      rw [omegaChainLimitPotential_realEdgeCost C μ hμ anchor e, ih]

def OmegaExactLimitPotentialEnergy
    (V : OmegaNode TreeN.zero → TreeR QStar) (L : TreeR QStar) : Prop :=
  (∀ F : List (OmegaOrientedEdge TreeN.zero),
    NodupL F → omegaRealEnergyOn V F ≤ L) ∧
  ∀ M : TreeR QStar,
    (∀ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F → omegaRealEnergyOn V F ≤ M) → L ≤ M

theorem omegaChainLimitPotential_exactEnergy
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) (L : TreeR QStar)
    (hL : OmegaExactLimitGradientEnergy C μ hμ L) :
    OmegaExactLimitPotentialEnergy
      (omegaChainLimitPotential C μ hμ anchor) L := by
  constructor
  · intro F hF
    rw [omegaChainLimitPotential_realEnergyOn C μ hμ anchor F]
    exact hL.1 F hF
  · intro M hM
    apply hL.2
    intro F hF
    rw [← omegaChainLimitPotential_realEnergyOn C μ hμ anchor F]
    exact hM F hF

theorem omegaChainLimitPotential_exactEnergy_exists
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    ∃ L : TreeR QStar,
      TreeR.ConvergesTo (fun n => TreeR.ofQ (C.energy n)) L ∧
      OmegaExactLimitPotentialEnergy
        (omegaChainLimitPotential C μ hμ anchor) L := by
  obtain ⟨L, hL, hExact⟩ := omegaChain_exactLimitGradientEnergy_exists C μ hμ
  exact ⟨L, hL, omegaChainLimitPotential_exactEnergy C μ hμ anchor L hExact⟩

end Rootless
end LocalStar
