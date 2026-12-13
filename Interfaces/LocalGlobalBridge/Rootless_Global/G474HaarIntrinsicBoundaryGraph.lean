import Rootless_Global.G470HaarProjectionFormCompatibility
import Rootless_Global.G466HaarRelativeAdjoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarBalancedSpace (q : TreeN) (hq : (𝟘 : QStar) < natCast q) : Type :=
  {x : OmegaHaarCompletion q hq // OmegaHaarTrackedBoundary q hq x}

def omegaHaarBalancedSpacePair {q : TreeN} {hq : (𝟘 : QStar) < natCast q}
    (x y : OmegaHaarBalancedSpace q hq) : TreeRStar := cpair x.val y.val

def OmegaHaarIntrinsicGraph {q : TreeN} {hq : (𝟘 : QStar) < natCast q}
    (x y : OmegaHaarBalancedSpace q hq) : Prop := OmegaHaarTrackedOperatorGraph hq x.val y.val

def OmegaHaarIntrinsicAdjointGraph {q : TreeN} {hq : (𝟘 : QStar) < natCast q}
    (x y : OmegaHaarBalancedSpace q hq) : Prop :=
  ∀ u v : OmegaHaarBalancedSpace q hq, OmegaHaarIntrinsicGraph u v →
    omegaHaarBalancedSpacePair y u = omegaHaarBalancedSpacePair x v

theorem omegaHaarIntrinsicGraph_eq_adjoint {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarBalancedSpace q hq) :
    OmegaHaarIntrinsicGraph x y ↔ OmegaHaarIntrinsicAdjointGraph x y := by
  constructor
  · intro h u v huv
    exact omegaHaarTrackedGraph_symmetric hq x.val y.val u.val v.val h huv
  · intro h
    apply (omegaHaarTrackedGraph_iff_relative_adjoint hq hp x.val y.val x.property y.property).mpr
    intro u v huv
    have hb := omegaHaarTrackedGraph_boundary hq u v huv
    exact h ⟨u,hb.1⟩ ⟨v,hb.2⟩ huv

theorem omegaHaarIntrinsicGraph_single_valued {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y z : OmegaHaarBalancedSpace q hq) (hy : OmegaHaarIntrinsicGraph x y) (hz : OmegaHaarIntrinsicGraph x z) : y = z :=
  Subtype.ext (omegaHaarTrackedGraph_single_valued hq x.val y.val z.val hy hz)

theorem omegaHaarIntrinsicGraph_domain_dense {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarBalancedSpace q hq) (k : TreeN) :
    ∃ u v : OmegaHaarBalancedSpace q hq, OmegaHaarIntrinsicGraph u v ∧
      cdist2 x.val u.val ≤ TreeR.ofQ (eps k * eps k) := by
  obtain ⟨u,v,hg,hc⟩ := omegaHaarTrackedGraph_domain_dense hq x.val x.property k
  have h := omegaHaarTrackedGraph_boundary hq u v hg
  exact ⟨⟨u,h.1⟩,⟨v,h.2⟩,hg,hc⟩

theorem omegaHaarIntrinsicGraph_nonneg {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarBalancedSpace q hq) (h : OmegaHaarIntrinsicGraph x y) :
    𝟘 ≤ omegaHaarBalancedSpacePair y x :=
  omegaHaarTrackedGraph_nonneg hq hp x.val y.val h

theorem omegaHaarTrackedGraph_resolvent_param_unique {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : OmegaHaarCompletion q hq)
    (h : OmegaHaarTrackedOperatorGraph hq x y) :
    ∃ t : OmegaHaarCompletion q hq, OmegaHaarTrackedBoundary q hq t ∧
      omegaHaarResolvent hq hp t = x ∧ omegaHaarResolventImage hq hp t = y ∧
      (∀ s : OmegaHaarCompletion q hq, omegaHaarResolvent hq hp s = x →
        omegaHaarResolventImage hq hp s = y → s = t) := by
  let t := Comp.add x y
  have hb := omegaHaarTrackedGraph_boundary hq x y h
  have ht : OmegaHaarTrackedBoundary q hq t := omegaHaarTrackedBoundary_add q hq x y hb.1 hb.2
  have hx : omegaHaarResolvent hq hp t = x := omegaHaarTrackedGraph_resolvent_eq hq hp x y h
  have hg := omegaHaarTrackedGraph_resolvent hq hp t ht
  have hg' : OmegaHaarTrackedOperatorGraph hq x (omegaHaarResolventImage hq hp t) :=
    Eq.mp (congrArg (fun z => OmegaHaarTrackedOperatorGraph hq z (omegaHaarResolventImage hq hp t)) hx) hg
  have hy := omegaHaarTrackedGraph_single_valued hq x (omegaHaarResolventImage hq hp t) y hg' h
  refine ⟨t,ht,hx,hy,fun s hs hs' => ?_⟩
  have he := omegaHaarResolvent_completed_partition hq hp s
  rw [hs,hs'] at he
  exact he.symm

end Rootless
end LocalStar
