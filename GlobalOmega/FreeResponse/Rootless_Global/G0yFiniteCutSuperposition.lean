import Rootless_Global.G0tPrimitiveEdgeCut

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

private theorem omegaEdgeDrop_add (axis : TreeN)
    (U V : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (fun u => U u + V u) e =
      omegaEdgeDrop axis U e + omegaEdgeDrop axis V e := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [neg_add, add_add_add_comm]

private theorem omegaEdgeDrop_sumL {α : Type}
    (L : List α) (F : α → OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (fun u => sumL L (fun x => F x u)) e =
      sumL L (fun x => omegaEdgeDrop TreeN.zero (F x) e) := by
  induction L with
  | nil =>
      change omegaEdgeDrop TreeN.zero (fun _ => (𝟘 : QStar)) e = 𝟘
      exact omegaEdgeDrop_const TreeN.zero 𝟘 e
  | cons x xs ih =>
      change omegaEdgeDrop TreeN.zero
          (fun u => F x u + sumL xs (fun y => F y u)) e =
        omegaEdgeDrop TreeN.zero (F x) e +
          sumL xs (fun y => omegaEdgeDrop TreeN.zero (F y) e)
      rw [omegaEdgeDrop_add, ih]

def omegaFiniteCutSum (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (u : OmegaNode TreeN.zero) : QStar :=
  a + sumL L (fun x =>
    omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 u)

theorem omegaFiniteCutSum_nil (a : QStar) (u : OmegaNode TreeN.zero) :
    omegaFiniteCutSum a [] u = a := by
  change a + 𝟘 = a
  exact add_zero _

theorem omegaFiniteCutSum_drop_sum (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a L) e =
      sumL L (fun x => omegaEdgeDrop TreeN.zero
        (omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2) e) := by
  unfold omegaFiniteCutSum
  calc
    omegaEdgeDrop TreeN.zero
      (fun u => a + sumL L (fun x =>
        omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 u)) e =
        omegaEdgeDrop TreeN.zero (fun _ => a) e +
          omegaEdgeDrop TreeN.zero (fun u => sumL L (fun x =>
            omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 u)) e :=
      omegaEdgeDrop_add TreeN.zero (fun _ => a)
        (fun u => sumL L (fun x =>
          omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 u)) e
    _ = sumL L (fun x => omegaEdgeDrop TreeN.zero
        (omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2) e) := by
      rw [omegaEdgeDrop_const, zero_add, omegaEdgeDrop_sumL]

theorem omegaFiniteCutSum_noExterior (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (mapL Prod.fst L)) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a L) e = 𝟘 := by
  rw [omegaFiniteCutSum_drop_sum]
  apply sumL_eq_zero
  intro x hx
  apply omegaPrimitiveCutPotential_noExterior
  intro heq
  exact he (by
    rw [heq]
    exact inL_mapL Prod.fst hx)

theorem omegaFiniteCutSum_finiteGradient (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    omegaFiniteGradient TreeN.zero (omegaFiniteCutSum a L) :=
  ⟨mapL Prod.fst L, omegaFiniteCutSum_noExterior a L⟩

theorem omegaFiniteCutSum_boundedEnergy (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    omegaBoundedEnergy TreeN.zero (omegaFiniteCutSum a L) :=
  omegaFiniteGradient_boundedEnergy TreeN.zero
    (omegaFiniteCutSum a L) (omegaFiniteCutSum_finiteGradient a L)

theorem omegaFiniteCutSum_energyBound (a : QStar)
    (L : List (OmegaOrientedEdge TreeN.zero × QStar)) :
    omegaEnergyBound TreeN.zero (omegaFiniteCutSum a L)
      (sumL (FTree.dedupL (mapL Prod.fst L))
        (omegaEdgeCost TreeN.zero (omegaFiniteCutSum a L))) :=
  omegaFiniteGradient_energyBound TreeN.zero (omegaFiniteCutSum a L)
    (mapL Prod.fst L) (omegaFiniteCutSum_noExterior a L)

theorem omegaFiniteCutSum_drop_unique (a : QStar) :
    (L : List (OmegaOrientedEdge TreeN.zero × QStar)) →
      NodupL (mapL Prod.fst L) →
      (e : OmegaOrientedEdge TreeN.zero) → (d : QStar) →
      InL (e, d) L →
      omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a L) e = -d := by
  intro L
  induction L with
  | nil =>
      intro _ e d he
      exact he.elim
  | cons p ps ih =>
      intro hnd e d he
      have hndTail : NodupL (mapL Prod.fst ps) := hnd.2
      have hrec : omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a (p :: ps)) e =
          omegaEdgeDrop TreeN.zero
            (omegaPrimitiveCutPotential p.1.1 p.1.2 𝟘 p.2) e +
            omegaEdgeDrop TreeN.zero (omegaFiniteCutSum a ps) e := by
        rw [omegaFiniteCutSum_drop_sum]
        change omegaEdgeDrop TreeN.zero
            (omegaPrimitiveCutPotential p.1.1 p.1.2 𝟘 p.2) e +
              sumL ps (fun x => omegaEdgeDrop TreeN.zero
                (omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2) e) = _
        rw [omegaFiniteCutSum_drop_sum]
      cases he with
      | inl hp =>
          have hout : ¬ InL p.1 (mapL Prod.fst ps) := hnd.1
          have htail := omegaFiniteCutSum_noExterior a ps p.1 hout
          have heq : e = p.1 := congrArg Prod.fst hp
          have hdq : d = p.2 := congrArg Prod.snd hp
          rw [hrec, heq, hdq, htail, add_zero]
          obtain ⟨⟨v, c⟩, weight⟩ := p
          change omegaEdgeDrop TreeN.zero
            (omegaPrimitiveCutPotential v c 𝟘 weight) (v, c) = -weight
          rw [omegaPrimitiveCutPotential_drop, zero_add]
      | inr hps =>
          have hpnot : e ≠ p.1 := by
            intro hEq
            apply hnd.1
            rw [← hEq]
            exact inL_mapL Prod.fst hps
          have hzero := omegaPrimitiveCutPotential_noExterior
            p.1.1 p.1.2 𝟘 p.2 e hpnot
          rw [hrec, hzero, zero_add]
          exact ih hndTail e d hps

end Rootless
end LocalStar
