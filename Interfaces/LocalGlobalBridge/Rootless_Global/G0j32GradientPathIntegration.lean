import Rootless_Global.G0j31EdgewiseGradientLimit
import Rootless_Global.G0vFiniteWalkCuts

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaDataWalkGradientCSeq
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TOField.CSeq QStar :=
  match p with
  | .refl _ => TOField.constSeq 𝟘
  | .forward w c => omegaChainEdgeCSeq C μ hμ (w, c)
  | .reverse q => TOField.negSeq (omegaDataWalkGradientCSeq C μ hμ q)
  | .trans q r => TOField.addSeq
      (omegaDataWalkGradientCSeq C μ hμ q)
      (omegaDataWalkGradientCSeq C μ hμ r)

theorem omegaDataWalkGradientCSeq_seq
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) (n : TreeN) :
    (omegaDataWalkGradientCSeq C μ hμ p).seq n =
      C.potential n u + -C.potential n v := by
  induction p with
  | refl v =>
      change (𝟘 : QStar) = C.potential n v + -C.potential n v
      exact (CRing.add_neg_cancel _).symm
  | forward v c =>
      change omegaEdgeDrop TreeN.zero (C.potential n) (v, c) =
        C.potential n v + -C.potential n (omegaStep TreeN.zero v c)
      rfl
  | reverse q ih =>
      change -(omegaDataWalkGradientCSeq C μ hμ q).seq n = _
      rw [ih]
      exact CRing.neg_sub' _ _
  | trans q r ih₁ ih₂ =>
      change (omegaDataWalkGradientCSeq C μ hμ q).seq n +
        (omegaDataWalkGradientCSeq C μ hμ r).seq n = _
      rw [ih₁, ih₂]
      exact CRing.sub_add_sub _ _ _

def omegaDataWalkGradientIntegral
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TreeR QStar :=
  TreeR.mkR (omegaDataWalkGradientCSeq C μ hμ p)

theorem omegaDataWalkGradientIntegral_path_independent
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    {u v : OmegaNode TreeN.zero}
    (p q : OmegaDataWalk TreeN.zero u v) :
    omegaDataWalkGradientIntegral C μ hμ p =
      omegaDataWalkGradientIntegral C μ hμ q := by
  unfold omegaDataWalkGradientIntegral
  apply TreeR.mkR_sound
  exact TOField.seqEquiv_of_eq (fun n =>
    (omegaDataWalkGradientCSeq_seq C μ hμ p n).trans
      (omegaDataWalkGradientCSeq_seq C μ hμ q n).symm)

theorem omegaDataWalkGradientIntegral_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) :
    omegaDataWalkGradientIntegral C μ hμ p =
      omegaDataWalkGradientIntegral C ν hν p := by
  unfold omegaDataWalkGradientIntegral
  apply TreeR.mkR_sound
  exact TOField.seqEquiv_of_eq (fun n =>
    (omegaDataWalkGradientCSeq_seq C μ hμ p n).trans
      (omegaDataWalkGradientCSeq_seq C ν hν p n).symm)

theorem omegaDataWalkGradientIntegral_trans
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    {u v w : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v)
    (q : OmegaDataWalk TreeN.zero v w) :
    omegaDataWalkGradientIntegral C μ hμ (OmegaDataWalk.trans p q) =
      omegaDataWalkGradientIntegral C μ hμ p +
        omegaDataWalkGradientIntegral C μ hμ q := by
  change TreeR.mkR (TOField.addSeq
    (omegaDataWalkGradientCSeq C μ hμ p)
    (omegaDataWalkGradientCSeq C μ hμ q)) = _
  exact (TreeR.add_mk _ _).symm

def OmegaLimitPotentialValue
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) (x : TreeR QStar) : Prop :=
  ∃ p : OmegaDataWalk TreeN.zero v anchor,
    omegaDataWalkGradientIntegral C μ hμ p = x

theorem omegaLimitPotentialValue_exists
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    ∃ x : TreeR QStar, OmegaLimitPotentialValue C μ hμ anchor v x := by
  obtain ⟨p⟩ := omegaDataWalk_of_reach TreeN.zero
    (omega_primitive_connected v anchor)
  exact ⟨omegaDataWalkGradientIntegral C μ hμ p, p, rfl⟩

theorem omegaLimitPotentialValue_unique
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero)
    (x y : TreeR QStar)
    (hx : OmegaLimitPotentialValue C μ hμ anchor v x)
    (hy : OmegaLimitPotentialValue C μ hμ anchor v y) : x = y := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  calc
    x = omegaDataWalkGradientIntegral C μ hμ p := hp.symm
    _ = omegaDataWalkGradientIntegral C μ hμ q :=
      omegaDataWalkGradientIntegral_path_independent C μ hμ p q
    _ = y := hq

theorem omegaLimitPotentialValue_exists_unique
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) :
    ∃ x : TreeR QStar,
      OmegaLimitPotentialValue C μ hμ anchor v x ∧
        ∀ y : TreeR QStar,
          OmegaLimitPotentialValue C μ hμ anchor v y → y = x := by
  obtain ⟨x, hx⟩ := omegaLimitPotentialValue_exists C μ hμ anchor v
  exact ⟨x, hx, fun y hy => (omegaLimitPotentialValue_unique C μ hμ anchor v y x hy hx)⟩

theorem omegaLimitPotentialValue_gauge
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor : OmegaNode TreeN.zero) :
    OmegaLimitPotentialValue C μ hμ anchor anchor 𝟘 := by
  refine ⟨OmegaDataWalk.refl anchor, ?_⟩
  rfl

theorem omegaLimitPotentialValue_converges
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) (x : TreeR QStar)
    (hx : OmegaLimitPotentialValue C μ hμ anchor v x) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (C.potential n v + -C.potential n anchor)) x := by
  obtain ⟨p, hp⟩ := hx
  have h := TreeR.ofQ_seq_converges (omegaDataWalkGradientCSeq C μ hμ p)
  have hf : (fun n => TreeR.ofQ ((omegaDataWalkGradientCSeq C μ hμ p).seq n)) =
      (fun n => TreeR.ofQ (C.potential n v + -C.potential n anchor)) := by
    funext n
    exact congrArg TreeR.ofQ (omegaDataWalkGradientCSeq_seq C μ hμ p n)
  rw [hf] at h
  rw [← hp]
  exact h

theorem omegaLimitPotentialValue_edge
    (C : OmegaFreeTerminalChain) (μ : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (anchor v : OmegaNode TreeN.zero) (c : TreeN)
    (x y : TreeR QStar)
    (hx : OmegaLimitPotentialValue C μ hμ anchor v x)
    (hy : OmegaLimitPotentialValue C μ hμ anchor (omegaStep TreeN.zero v c) y) :
    x + -y = omegaChainLimitGradient C μ hμ (v, c) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have hJoin : x = omegaChainLimitGradient C μ hμ (v, c) + y := by
    calc
      x = omegaDataWalkGradientIntegral C μ hμ p := hp.symm
      _ = omegaDataWalkGradientIntegral C μ hμ
          (OmegaDataWalk.trans (OmegaDataWalk.forward v c) q) :=
        omegaDataWalkGradientIntegral_path_independent C μ hμ p
          (OmegaDataWalk.trans (OmegaDataWalk.forward v c) q)
      _ = omegaDataWalkGradientIntegral C μ hμ (OmegaDataWalk.forward v c) +
          omegaDataWalkGradientIntegral C μ hμ q :=
        omegaDataWalkGradientIntegral_trans C μ hμ (OmegaDataWalk.forward v c) q
      _ = omegaChainLimitGradient C μ hμ (v, c) + y := by
        change TreeR.mkR (omegaChainEdgeCSeq C μ hμ (v, c)) +
          omegaDataWalkGradientIntegral C μ hμ q =
          TreeR.mkR (omegaChainEdgeCSeq C μ hμ (v, c)) + y
        exact congrArg
          (fun z : TreeR QStar =>
            TreeR.mkR (omegaChainEdgeCSeq C μ hμ (v, c)) + z) hq
  rw [hJoin]
  exact CRing.add_sub_cancel_right _ _

theorem omegaLimitPotentialValue_modulus_independent
    (C : OmegaFreeTerminalChain) (μ ν : TreeN → TreeN)
    (hμ : OmegaChainPrimitiveTailMod C μ)
    (hν : OmegaChainPrimitiveTailMod C ν)
    (anchor v : OmegaNode TreeN.zero) (x : TreeR QStar)
    (hx : OmegaLimitPotentialValue C μ hμ anchor v x) :
    OmegaLimitPotentialValue C ν hν anchor v x := by
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, (omegaDataWalkGradientIntegral_modulus_independent C ν μ hν hμ p).trans hp⟩

end Rootless
end LocalStar
