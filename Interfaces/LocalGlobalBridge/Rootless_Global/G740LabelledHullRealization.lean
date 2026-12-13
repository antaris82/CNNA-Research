import Rootless_Global.G738GreenHullMetric

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

abbrev r196LabelCode {ι : Type} (C : ι → ι → TreeN) :=
  r193Code ι (fun t => C t t)

abbrev r196LabelQuot {ι : Type} (C : ι → ι → TreeN) :=
  Quot (r193CodeRel C : r196LabelCode C → r196LabelCode C → Prop)

def r196LabelValue {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (u : r196LabelCode C) : OmegaNode TreeN.zero :=
  r193Position a (f u.terminal) u.depth

theorem r196LabelValue_spec {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (u : r196LabelCode C) :
    r192PathPrefix a (f u.terminal) (r196LabelValue C a f u) ∧
      omegaComputedDistance a (r196LabelValue C a f u) = u.depth := by
  have hb := u.bounded
  change TreeN.PathLE u.depth (C u.terminal u.terminal) at hb
  rw [hC u.terminal u.terminal, r190CommonAnchorEdges_diagonal] at hb
  exact r193Position_spec a (f u.terminal) u.depth hb

theorem r196LabelValue_eq_iff {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (u v : r196LabelCode C) : r196LabelValue C a f u = r196LabelValue C a f v ↔ r193CodeRel C u v := by
  have hu := r196LabelValue_spec C a f hC u
  have hv := r196LabelValue_spec C a f hC v
  have h := r192Prefix_code_eq a (f u.terminal) (f v.terminal) _ _ hu.1 hv.1
  rw [hu.2, hv.2, ← hC u.terminal v.terminal] at h
  exact h

def r196LabelEval {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t)) :
    r196LabelQuot C → OmegaNode TreeN.zero :=
  Quot.lift (r196LabelValue C a f) (fun u v h => (r196LabelValue_eq_iff C a f hC u v).mpr h)

theorem r196LabelEval_injective {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t)) :
    Function.Injective (r196LabelEval C a f hC) := by
  intro u v
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v =>
      intro h
      exact Quot.sound ((r196LabelValue_eq_iff C a f hC u v).mp h)

theorem r196LabelEval_image {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (x : OmegaNode TreeN.zero) :
    (∃ q, r196LabelEval C a f hC q = x) ↔ ∃ t, r192PathPrefix a (f t) x := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h
    subst x
    induction q using Quot.inductionOn with
    | _ u => exact ⟨u.terminal,(r196LabelValue_spec C a f hC u).1⟩
  · intro h
    obtain ⟨t,ht⟩ := h
    have hb := r192PathPrefix_depth_le a (f t) x ht
    rw [← r190CommonAnchorEdges_diagonal a (f t), ← hC t t] at hb
    let u : r196LabelCode C := ⟨t,omegaComputedDistance a x,hb⟩
    refine ⟨Quot.mk _ u, ?_⟩
    change r196LabelValue C a f u = x
    have hu := r196LabelValue_spec C a f hC u
    apply (r192Prefix_code_eq a (f t) (f t) _ x hu.1 ht).mpr
    refine ⟨hu.2, ?_⟩
    rw [hu.2, ← hC t t]
    exact hb

theorem r196LabelCodeDistance_actual {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (u v : r196LabelCode C) : r194CodeDistance C u v =
      natCast (omegaComputedDistance (r196LabelValue C a f u) (r196LabelValue C a f v)) := by
  have hu := r196LabelValue_spec C a f hC u
  have hv := r196LabelValue_spec C a f hC v
  have hc := r194Prefix_common_depth a (f u.terminal) (f v.terminal) _ _ hu.1 hv.1
  rw [hu.2,hv.2, ← hC u.terminal v.terminal] at hc
  rw [omegaGreen_recovers_terminal_distance a,
    omegaGreen_diagonal_unconditional, omegaGreen_diagonal_unconditional,
    hu.2,hv.2,r190Green_common_edge_count,hc] <;> rfl

def r196LabelMark {ι : Type} (C : ι → ι → TreeN) (t : ι) : r196LabelQuot C :=
  Quot.mk _ ⟨t,C t t,TreeN.le_refl _⟩

theorem r196LabelMark_eval {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (t : ι) : r196LabelEval C a f hC (r196LabelMark C t) = f t := by
  let u : r196LabelCode C := ⟨t,C t t,TreeN.le_refl _⟩
  change r196LabelValue C a f u = f t
  have hu := r196LabelValue_spec C a f hC u
  apply (r192Prefix_code_eq a (f t) (f t) _ _ hu.1 (fun _ h => h)).mpr
  rw [hu.2]
  refine ⟨(hC t t).trans (r190CommonAnchorEdges_diagonal a (f t)), ?_⟩
  rw [← hC t t]
  exact TreeN.le_refl _

theorem r196LabelRealizations_distance {ι : Type} (C : ι → ι → TreeN)
    (a b : OmegaNode TreeN.zero) (f g : ι → OmegaNode TreeN.zero)
    (hf : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (hg : ∀ s t, C s t = r190CommonAnchorEdges b (g s) (g t))
    (u v : r196LabelQuot C) :
    omegaComputedDistance (r196LabelEval C a f hf u) (r196LabelEval C a f hf v) =
    omegaComputedDistance (r196LabelEval C b g hg u) (r196LabelEval C b g hg v) := by
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v =>
      apply natCast_injective (K := QStar)
      exact (r196LabelCodeDistance_actual C a f hf u v).symm.trans
        (r196LabelCodeDistance_actual C b g hg u v)

theorem r196LabelRealizations_adjacent {ι : Type} (C : ι → ι → TreeN)
    (a b : OmegaNode TreeN.zero) (f g : ι → OmegaNode TreeN.zero)
    (hf : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (hg : ∀ s t, C s t = r190CommonAnchorEdges b (g s) (g t))
    (u v : r196LabelQuot C) :
    OmegaPrimitiveAdjacent TreeN.zero (r196LabelEval C a f hf u) (r196LabelEval C a f hf v) ↔
    OmegaPrimitiveAdjacent TreeN.zero (r196LabelEval C b g hg u) (r196LabelEval C b g hg v) := by
  rw [r194PrimitiveAdjacent_iff_distance_one, r194PrimitiveAdjacent_iff_distance_one,
    r196LabelRealizations_distance C a b f g hf hg u v]

theorem r196LabelRealizations_unique_match {ι : Type} (C : ι → ι → TreeN)
    (a b : OmegaNode TreeN.zero) (f g : ι → OmegaNode TreeN.zero)
    (hf : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (hg : ∀ s t, C s t = r190CommonAnchorEdges b (g s) (g t))
    (x : OmegaNode TreeN.zero) (hx : ∃ t, r192PathPrefix a (f t) x) :
    ∃ y, (∃ q, r196LabelEval C a f hf q = x ∧ r196LabelEval C b g hg q = y) ∧
      ∀ z, (∃ q, r196LabelEval C a f hf q = x ∧ r196LabelEval C b g hg q = z) → z = y := by
  obtain ⟨q,hq⟩ := (r196LabelEval_image C a f hf x).mpr hx
  refine ⟨r196LabelEval C b g hg q,⟨q,hq,rfl⟩,?_⟩
  intro z hz
  obtain ⟨p,hp,hz⟩ := hz
  have h := r196LabelEval_injective C a f hf (hp.trans hq.symm)
  exact hz.symm.trans (congrArg (r196LabelEval C b g hg) h)

theorem r196LabelEval_unique {ι : Type} (C : ι → ι → TreeN) (a : OmegaNode TreeN.zero)
    (f : ι → OmegaNode TreeN.zero) (hC : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (i₀ : ι) (hanchor : f i₀ = a) (F : r196LabelQuot C → OmegaNode TreeN.zero)
    (h : ∀ q t, omegaComputedDistance (F q) (f t) =
      omegaComputedDistance (r196LabelEval C a f hC q) (f t)) : F = r196LabelEval C a f hC := by
  funext q
  induction q using Quot.inductionOn with
  | _ u =>
    let q : r196LabelQuot C := Quot.mk _ u
    let x := r196LabelValue C a f u
    let y := F q
    let t := f u.terminal
    have hx := (r196LabelValue_spec C a f hC u).1
    have hda : omegaComputedDistance a y = omegaComputedDistance a x := by
      rw [omegaComputedDistance_symmetric y a, omegaComputedDistance_symmetric x a]
      have hh := h q i₀
      rw [hanchor] at hh
      exact hh
    have hdt : omegaComputedDistance y t = omegaComputedDistance x t := h q u.terminal
    have hy : r192PathPrefix a t y := by
      apply (r194Prefix_iff_distance_add a t y).mpr
      rw [hda,hdt]
      exact (r194Prefix_iff_distance_add a t x).mp hx
    change y = x
    apply (r192Prefix_code_eq a t t y x hy hx).mpr
    refine ⟨hda, ?_⟩
    rw [hda, r190CommonAnchorEdges_diagonal]
    exact r192PathPrefix_depth_le a t x hx

theorem r196LabelRealizations_unique_isometry {ι : Type} (C : ι → ι → TreeN)
    (a b : OmegaNode TreeN.zero) (f g : ι → OmegaNode TreeN.zero)
    (hf : ∀ s t, C s t = r190CommonAnchorEdges a (f s) (f t))
    (hg : ∀ s t, C s t = r190CommonAnchorEdges b (g s) (g t))
    (i₀ : ι) (hanchor : g i₀ = b) (F : r196LabelQuot C → OmegaNode TreeN.zero)
    (hiso : ∀ q r, omegaComputedDistance (F q) (F r) =
      omegaComputedDistance (r196LabelEval C a f hf q) (r196LabelEval C a f hf r))
    (hmark : ∀ t, F (r196LabelMark C t) = g t) : F = r196LabelEval C b g hg := by
  apply r196LabelEval_unique C b g hg i₀ hanchor F
  intro q t
  calc
    omegaComputedDistance (F q) (g t) = omegaComputedDistance (F q) (F (r196LabelMark C t)) := by
      rw [hmark t]
    _ = omegaComputedDistance (r196LabelEval C a f hf q)
        (r196LabelEval C a f hf (r196LabelMark C t)) := hiso q (r196LabelMark C t)
    _ = omegaComputedDistance (r196LabelEval C b g hg q)
        (r196LabelEval C b g hg (r196LabelMark C t)) :=
      r196LabelRealizations_distance C a b f g hf hg q (r196LabelMark C t)
    _ = _ := by rw [r196LabelMark_eval C b g hg t]

end Rootless
end LocalStar
