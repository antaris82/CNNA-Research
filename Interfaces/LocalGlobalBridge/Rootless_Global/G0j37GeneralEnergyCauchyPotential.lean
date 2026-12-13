import Rootless_Global.G0j36ConstructiveLimitPotential

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def OmegaGeneralEnergyCauchy
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) : Prop :=
  ∀ k n m : TreeN,
    TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m →
    omegaEnergyBound TreeN.zero
      (fun v => U n v + -U m v) (eps (K := QStar) k)

theorem omegaGeneralEnergyCauchy_gauge_sequence
    (a : TreeN → QStar) (μ : TreeN → TreeN) :
    OmegaGeneralEnergyCauchy (fun n _ => a n) μ := by
  intro k n m _ _ F _
  change omegaEnergyOn TreeN.zero (fun _ => a n + -a m) F ≤
    eps (K := QStar) k
  rw [omegaEnergyOn_const]
  exact eps_nonneg (K := QStar) k

theorem omegaGeneral_energy_tail
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (k n m : TreeN)
    (hn : TreeN.PathLE (μ k) n) (hm : TreeN.PathLE (μ k) m) :
    omegaEnergyOn TreeN.zero (fun v => U n v + -U m v) F ≤
      eps (K := QStar) k := by
  exact hμ k n m hn hm F hF

theorem omegaGeneral_edge_sq_tail
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (e : OmegaOrientedEdge TreeN.zero)
    (k n m : TreeN)
    (hn : TreeN.PathLE (μ (k + k)) n)
    (hm : TreeN.PathLE (μ (k + k)) m) :
    (omegaEdgeDrop TreeN.zero (U n) e +
        -omegaEdgeDrop TreeN.zero (U m) e) *
      (omegaEdgeDrop TreeN.zero (U n) e +
        -omegaEdgeDrop TreeN.zero (U m) e) ≤
      eps (K := QStar) k * eps k := by
  have hCost := omegaEnergyBound_edge TreeN.zero
    (fun v => U n v + -U m v) (eps (K := QStar) (k + k))
    (hμ (k + k) n m hn hm) e
  change (omegaEdgeDrop TreeN.zero
      (fun v => U n v + -U m v) e) *
    (omegaEdgeDrop TreeN.zero
      (fun v => U n v + -U m v) e) ≤ _ at hCost
  rw [omegaEdgeDrop_sub_potentials] at hCost
  rw [← eps_add k k]
  exact hCost

theorem omegaGeneral_edge_modulus
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TOField.IsModulus (fun n => omegaEdgeDrop TreeN.zero (U n) e)
      (fun k => μ (k + k)) := by
  intro k n m hn hm
  have hSquare := omegaGeneral_edge_sq_tail U μ hμ e k n m hn hm
  exact Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) hSquare

def omegaGeneralEdgeCSeq
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (e : OmegaOrientedEdge TreeN.zero) : TOField.CSeq QStar :=
  ⟨fun n => omegaEdgeDrop TreeN.zero (U n) e,
    (fun k => μ (k + k)), omegaGeneral_edge_modulus U μ hμ e⟩

def omegaGeneralLimitGradient
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ) :
    OmegaOrientedEdge TreeN.zero → TreeR QStar :=
  fun e => TreeR.mkR (omegaGeneralEdgeCSeq U μ hμ e)

theorem omegaGeneralLimitGradient_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) e))
      (omegaGeneralLimitGradient U μ hμ e) :=
  TreeR.ofQ_seq_converges (omegaGeneralEdgeCSeq U μ hμ e)

theorem omegaGeneralLimitGradient_modulus_independent
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaGeneralEnergyCauchy U μ)
    (hν : OmegaGeneralEnergyCauchy U ν)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaGeneralLimitGradient U μ hμ e =
      omegaGeneralLimitGradient U ν hν e :=
  TreeR.limit_unique
    (omegaGeneralLimitGradient_converges U μ hμ e)
    (omegaGeneralLimitGradient_converges U ν hν e)

def omegaGeneralWalkCSeq
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TOField.CSeq QStar :=
  match p with
  | .refl _ => TOField.constSeq 𝟘
  | .forward w c => omegaGeneralEdgeCSeq U μ hμ (w, c)
  | .reverse q => TOField.negSeq (omegaGeneralWalkCSeq U μ hμ q)
  | .trans q r => TOField.addSeq
      (omegaGeneralWalkCSeq U μ hμ q)
      (omegaGeneralWalkCSeq U μ hμ r)

theorem omegaGeneralWalkCSeq_seq
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) (n : TreeN) :
    (omegaGeneralWalkCSeq U μ hμ p).seq n =
      U n u + -U n v := by
  induction p with
  | refl v =>
      change (𝟘 : QStar) = U n v + -U n v
      exact (CRing.add_neg_cancel _).symm
  | forward v c =>
      change omegaEdgeDrop TreeN.zero (U n) (v, c) =
        U n v + -U n (omegaStep TreeN.zero v c)
      rfl
  | reverse q ih =>
      change -(omegaGeneralWalkCSeq U μ hμ q).seq n = _
      rw [ih]
      exact CRing.neg_sub' _ _
  | trans q r ih₁ ih₂ =>
      change (omegaGeneralWalkCSeq U μ hμ q).seq n +
        (omegaGeneralWalkCSeq U μ hμ r).seq n = _
      rw [ih₁, ih₂]
      exact CRing.sub_add_sub _ _ _

def omegaGeneralWalkIntegral
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    {u v : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v) : TreeR QStar :=
  TreeR.mkR (omegaGeneralWalkCSeq U μ hμ p)

theorem omegaGeneralWalkIntegral_independent
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    {u v : OmegaNode TreeN.zero}
    (p q : OmegaDataWalk TreeN.zero u v) :
    omegaGeneralWalkIntegral U μ hμ p =
      omegaGeneralWalkIntegral U μ hμ q := by
  unfold omegaGeneralWalkIntegral
  apply TreeR.mkR_sound
  exact TOField.seqEquiv_of_eq (fun n =>
    (omegaGeneralWalkCSeq_seq U μ hμ p n).trans
      (omegaGeneralWalkCSeq_seq U μ hμ q n).symm)

theorem omegaGeneralWalkIntegral_trans
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    {u v w : OmegaNode TreeN.zero}
    (p : OmegaDataWalk TreeN.zero u v)
    (q : OmegaDataWalk TreeN.zero v w) :
    omegaGeneralWalkIntegral U μ hμ (OmegaDataWalk.trans p q) =
      omegaGeneralWalkIntegral U μ hμ p +
        omegaGeneralWalkIntegral U μ hμ q := by
  change TreeR.mkR (TOField.addSeq
    (omegaGeneralWalkCSeq U μ hμ p)
    (omegaGeneralWalkCSeq U μ hμ q)) = _
  exact (TreeR.add_mk _ _).symm

def omegaGeneralLimitPotential
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor v : OmegaNode TreeN.zero) : TreeR QStar :=
  omegaGeneralWalkIntegral U μ hμ (omegaCanonicalDataWalk v anchor)

theorem omegaGeneralLimitPotential_gauge
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor : OmegaNode TreeN.zero) :
    omegaGeneralLimitPotential U μ hμ anchor anchor = 𝟘 := by
  have h := omegaGeneralWalkIntegral_independent U μ hμ
    (omegaCanonicalDataWalk anchor anchor) (OmegaDataWalk.refl anchor)
  change omegaGeneralLimitPotential U μ hμ anchor anchor =
    TreeR.mkR (TOField.constSeq 𝟘) at h
  exact h

theorem omegaGeneralLimitPotential_edge
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaGeneralLimitPotential U μ hμ anchor v +
      -omegaGeneralLimitPotential U μ hμ anchor
        (omegaStep TreeN.zero v c) =
      omegaGeneralLimitGradient U μ hμ (v, c) := by
  have hJoin : omegaGeneralLimitPotential U μ hμ anchor v =
      omegaGeneralLimitGradient U μ hμ (v, c) +
        omegaGeneralLimitPotential U μ hμ anchor
          (omegaStep TreeN.zero v c) := by
    calc
      omegaGeneralLimitPotential U μ hμ anchor v =
          omegaGeneralWalkIntegral U μ hμ
            (OmegaDataWalk.trans (OmegaDataWalk.forward v c)
              (omegaCanonicalDataWalk (omegaStep TreeN.zero v c) anchor)) :=
        omegaGeneralWalkIntegral_independent U μ hμ
          (omegaCanonicalDataWalk v anchor)
          (OmegaDataWalk.trans (OmegaDataWalk.forward v c)
            (omegaCanonicalDataWalk (omegaStep TreeN.zero v c) anchor))
      _ = omegaGeneralWalkIntegral U μ hμ (OmegaDataWalk.forward v c) +
          omegaGeneralWalkIntegral U μ hμ
            (omegaCanonicalDataWalk (omegaStep TreeN.zero v c) anchor) :=
        omegaGeneralWalkIntegral_trans U μ hμ (OmegaDataWalk.forward v c)
          (omegaCanonicalDataWalk (omegaStep TreeN.zero v c) anchor)
      _ = omegaGeneralLimitGradient U μ hμ (v, c) +
          omegaGeneralLimitPotential U μ hμ anchor
            (omegaStep TreeN.zero v c) := rfl
  rw [hJoin]
  exact CRing.add_sub_cancel_right _ _

theorem omegaGeneralLimitPotential_converges
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor v : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (U n v + -U n anchor))
      (omegaGeneralLimitPotential U μ hμ anchor v) := by
  let p := omegaCanonicalDataWalk v anchor
  have h := TreeR.ofQ_seq_converges (omegaGeneralWalkCSeq U μ hμ p)
  have hf : (fun n => TreeR.ofQ ((omegaGeneralWalkCSeq U μ hμ p).seq n)) =
      (fun n => TreeR.ofQ (U n v + -U n anchor)) := by
    funext n
    exact congrArg TreeR.ofQ (omegaGeneralWalkCSeq_seq U μ hμ p n)
  rw [hf] at h
  exact h

theorem omegaGeneralLimitPotential_modulus_independent
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ ν : TreeN → TreeN)
    (hμ : OmegaGeneralEnergyCauchy U μ)
    (hν : OmegaGeneralEnergyCauchy U ν)
    (anchor v : OmegaNode TreeN.zero) :
    omegaGeneralLimitPotential U μ hμ anchor v =
      omegaGeneralLimitPotential U ν hν anchor v :=
  TreeR.limit_unique
    (omegaGeneralLimitPotential_converges U μ hμ anchor v)
    (omegaGeneralLimitPotential_converges U ν hν anchor v)

theorem omegaGeneralLimitPotential_change_anchor
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (a b v : OmegaNode TreeN.zero) :
    omegaGeneralLimitPotential U μ hμ a v +
      omegaGeneralLimitPotential U μ hμ b a =
      omegaGeneralLimitPotential U μ hμ b v := by
  let p := omegaCanonicalDataWalk v a
  let q := omegaCanonicalDataWalk a b
  let r := omegaCanonicalDataWalk v b
  calc
    omegaGeneralLimitPotential U μ hμ a v +
        omegaGeneralLimitPotential U μ hμ b a =
        omegaGeneralWalkIntegral U μ hμ (OmegaDataWalk.trans p q) :=
      (omegaGeneralWalkIntegral_trans U μ hμ p q).symm
    _ = omegaGeneralLimitPotential U μ hμ b v :=
      omegaGeneralWalkIntegral_independent U μ hμ
        (OmegaDataWalk.trans p q) r

theorem omegaGeneralLimitPotential_realEdgeDrop
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaGeneralLimitPotential U μ hμ anchor) e =
      omegaGeneralLimitGradient U μ hμ e := by
  cases e with
  | mk v c =>
      change omegaGeneralLimitPotential U μ hμ anchor v +
        -omegaGeneralLimitPotential U μ hμ anchor
          (omegaStep TreeN.zero v c) =
        omegaGeneralLimitGradient U μ hμ (v, c)
      exact omegaGeneralLimitPotential_edge U μ hμ anchor v c


def omegaGeneralLimitEnergyOn
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (F : List (OmegaOrientedEdge TreeN.zero)) : TreeR QStar :=
  SComplex.sumRL F (fun e =>
    omegaGeneralLimitGradient U μ hμ e *
      omegaGeneralLimitGradient U μ hμ e)

theorem omegaGeneralLimitPotential_realEdgeCost
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaGeneralLimitPotential U μ hμ anchor) e =
      omegaGeneralLimitGradient U μ hμ e *
        omegaGeneralLimitGradient U μ hμ e := by
  unfold omegaRealEdgeCost
  rw [omegaGeneralLimitPotential_realEdgeDrop U μ hμ anchor e]

theorem omegaGeneralLimitPotential_realEnergyOn
    (U : TreeN → OmegaNode TreeN.zero → QStar)
    (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy U μ)
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaGeneralLimitPotential U μ hμ anchor) F =
      omegaGeneralLimitEnergyOn U μ hμ F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      change omegaRealEdgeCost (omegaGeneralLimitPotential U μ hμ anchor) e +
        omegaRealEnergyOn (omegaGeneralLimitPotential U μ hμ anchor) es =
        (omegaGeneralLimitGradient U μ hμ e *
          omegaGeneralLimitGradient U μ hμ e) +
          omegaGeneralLimitEnergyOn U μ hμ es
      rw [omegaGeneralLimitPotential_realEdgeCost U μ hμ anchor e, ih]

end Rootless
end LocalStar
