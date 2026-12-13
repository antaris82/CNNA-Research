import Rootless_Global.G737GreenHullCodes
import Rootless_Ends.H1e6aUndirectedRayDirection

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def r194Min (m n : TreeN) : TreeN := if TreeN.PathLE m n then m else n

theorem r194Min_left (m n : TreeN) : TreeN.PathLE (r194Min m n) m := by
  unfold r194Min
  by_cases h : TreeN.PathLE m n
  · rw [ite_eq_left h]
    exact TreeN.le_refl _
  · rw [ite_eq_right h]
    exact (TreeN.le_or_lt n m).elim id (fun hl => (h (TreeN.le_of_lt hl)).elim)

theorem r194Min_right (m n : TreeN) : TreeN.PathLE (r194Min m n) n := by
  unfold r194Min
  by_cases h : TreeN.PathLE m n
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact TreeN.le_refl _

theorem r194Min_greatest (m n k : TreeN) (hm : TreeN.PathLE k m) (hn : TreeN.PathLE k n) :
    TreeN.PathLE k (r194Min m n) := by
  unfold r194Min
  by_cases h : TreeN.PathLE m n
  · rw [ite_eq_left h]
    exact hm
  · rw [ite_eq_right h]
    exact hn

theorem r194Prefix_common_depth (a s t x y : OmegaNode TreeN.zero)
    (hx : r192PathPrefix a s x) (hy : r192PathPrefix a t y) :
    r190CommonAnchorEdges a x y = r194Min (r194Min (omegaComputedDistance a x)
      (omegaComputedDistance a y)) (r190CommonAnchorEdges a s t) := by
  let z := r191Median a x y
  let k := r194Min (r194Min (omegaComputedDistance a x) (omegaComputedDistance a y))
    (r190CommonAnchorEdges a s t)
  have hz := r192Median_prefix a x y
  have hzdepth : omegaComputedDistance a z = r190CommonAnchorEdges a x y := r191Median_distance a x y
  have hzs : r192PathPrefix a (r191Median a s t) z := fun e he =>
    (r191Median_common_path a s t e).mpr ⟨hx e (hz.1 e he),hy e (hz.2 e he)⟩
  have htop := r192PathPrefix_depth_le a _ z hzs
  rw [r191Median_distance a s t] at htop
  have hupper : TreeN.PathLE (omegaComputedDistance a z) k :=
    r194Min_greatest _ _ _ (r194Min_greatest _ _ _
      (r192PathPrefix_depth_le a x z hz.1) (r192PathPrefix_depth_le a y z hz.2)) htop
  have hkx : TreeN.PathLE k (omegaComputedDistance a x) :=
    TreeN.le_trans (r194Min_left _ _) (r194Min_left _ _)
  have hky : TreeN.PathLE k (omegaComputedDistance a y) :=
    TreeN.le_trans (r194Min_left _ _) (r194Min_right _ _)
  have hkc : TreeN.PathLE k (r190CommonAnchorEdges a s t) := r194Min_right _ _
  let u := r193Position a s k
  let v := r193Position a t k
  have hu := r193Position_spec a s k (TreeN.le_trans hkx (r192PathPrefix_depth_le a s x hx))
  have hv := r193Position_spec a t k (TreeN.le_trans hky (r192PathPrefix_depth_le a t y hy))
  have huv : u = v := by
    apply (r192Prefix_code_eq a s t u v hu.1 hv.1).mpr
    rw [hu.2,hv.2]
    exact ⟨rfl,hkc⟩
  have hux : r192PathPrefix a x u := by
    apply r192PathPrefix_of_depth_le a s u x hu.1 hx
    rw [hu.2]
    exact hkx
  have huy : r192PathPrefix a y u := by
    rw [huv]
    apply r192PathPrefix_of_depth_le a t v y hv.1 hy
    rw [hv.2]
    exact hky
  have huz : r192PathPrefix a z u := fun e he =>
    (r191Median_common_path a x y e).mpr ⟨hux e he,huy e he⟩
  have hlower := r192PathPrefix_depth_le a z u huz
  rw [hu.2] at hlower
  exact hzdepth.symm.trans (TreeN.le_antisymm hupper hlower)

def r194CodeDistance {ι : Type} (overlap : ι → ι → TreeN) {height : ι → TreeN}
    (u v : r193Code ι height) : QStar :=
  let m := natCast (K := QStar) (r194Min (r194Min u.depth v.depth) (overlap u.terminal v.terminal))
  (natCast u.depth + natCast v.depth) + -(m + m)

theorem r194CodeDistance_actual (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u v : r193HullCode a B) :
    r194CodeDistance (fun s t : r193Terminal B => r190CommonAnchorEdges a s.val t.val) u v =
      natCast (omegaComputedDistance (r193CodeValue a B u) (r193CodeValue a B v)) := by
  have hu := r193CodeValue_spec a B u
  have hv := r193CodeValue_spec a B v
  have hc := r194Prefix_common_depth a u.terminal.val v.terminal.val _ _ hu.1 hv.1
  rw [hu.2,hv.2] at hc
  rw [omegaGreen_recovers_terminal_distance a,
    omegaGreen_diagonal_unconditional, omegaGreen_diagonal_unconditional,
    hu.2,hv.2,r190Green_common_edge_count,hc] <;> rfl

theorem r194CodeDistance_respects (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u u' v v' : r193HullCode a B) (hu : r193HullRel a B u u') (hv : r193HullRel a B v v') :
    r194CodeDistance (fun s t : r193Terminal B => r190CommonAnchorEdges a s.val t.val) u v =
    r194CodeDistance (fun s t : r193Terminal B => r190CommonAnchorEdges a s.val t.val) u' v' := by
  rw [r194CodeDistance_actual, r194CodeDistance_actual,
    (r193CodeValue_eq_iff a B u u').mpr hu, (r193CodeValue_eq_iff a B v v').mpr hv]

private theorem r194Parent_distance (x : OmegaNode TreeN.zero) :
    omegaComputedDistance x (omegaParent TreeN.zero x) = TreeN.one := by
  let p : OmegaConfluentPath x (omegaParent TreeN.zero x) :=
    ⟨omegaParent TreeN.zero x,TreeN.one,TreeN.zero,rfl,rfl,fun _ _ h => h⟩
  rw [omegaComputedDistance_certificateIndependent x _ p] <;> rfl

theorem r194PrimitiveAdjacent_iff_distance_one (x y : OmegaNode TreeN.zero) :
    OmegaPrimitiveAdjacent TreeN.zero x y ↔ omegaComputedDistance x y = TreeN.one := by
  constructor
  · intro h
    cases h with
    | inl h => rw [← h]; exact r194Parent_distance x
    | inr h => rw [← h, omegaComputedDistance_symmetric y _]; exact r194Parent_distance y
  · intro h
    let p := omegaComputedConfluentPath x y
    change p.leftLength + p.rightLength = TreeN.one at h
    have hl := p.leftAt
    have hr := p.rightAt
    cases hL : p.leftLength with
    | nil =>
      rw [hL] at h hl
      change p.rightLength = TreeN.one at h
      rw [h] at hr
      exact Or.inr (hr.trans hl.symm)
    | cons c L =>
      cases c
      rw [hL] at h hl
      have hz : L + p.rightLength = TreeN.zero := TreeN.succ_injective h
      have hL0 := TreeN.eq_zero_of_add_eq_zero_left hz
      have hR0 := TreeN.eq_zero_of_add_eq_zero_right hz
      rw [hL0] at hl
      rw [hR0] at hr
      exact Or.inl (hl.trans hr.symm)

theorem r194CodeAdjacent (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u v : r193HullCode a B) :
    OmegaPrimitiveAdjacent TreeN.zero (r193CodeValue a B u) (r193CodeValue a B v) ↔
      r194CodeDistance (fun s t : r193Terminal B => r190CommonAnchorEdges a s.val t.val) u v = 𝟙 := by
  rw [r194PrimitiveAdjacent_iff_distance_one, r194CodeDistance_actual]
  constructor
  · intro h
    rw [h] <;> rfl
  · intro h
    apply natCast_injective (K := QStar)
    exact h


def r194HullDistance (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero)) :
    r193HullQuot a B → r193HullQuot a B → QStar :=
  Quot.lift (fun u => Quot.lift
    (r194CodeDistance (fun s t : r193Terminal B => r190CommonAnchorEdges a s.val t.val) u)
    (fun v v' h => r194CodeDistance_respects a B u u v v'
      ((r193HullRel_equivalence a B).refl u) h))
    (fun u u' h => funext (fun q => Quot.inductionOn q (fun v =>
      r194CodeDistance_respects a B u u' v v h ((r193HullRel_equivalence a B).refl v))))

theorem r194HullDistance_actual (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u v : r193HullQuot a B) : r194HullDistance a B u v =
      natCast (omegaComputedDistance (r193HullEval a B u) (r193HullEval a B v)) := by
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v => exact r194CodeDistance_actual a B u v

theorem r194HullAdjacent (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (u v : r193HullQuot a B) : OmegaPrimitiveAdjacent TreeN.zero (r193HullEval a B u) (r193HullEval a B v) ↔
      r194HullDistance a B u v = 𝟙 := by
  induction u using Quot.inductionOn with
  | _ u =>
    induction v using Quot.inductionOn with
    | _ v => exact r194CodeAdjacent a B u v

def r194TerminalMark (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (t : r193Terminal B) : r193HullQuot a B :=
  Quot.mk _ ⟨t,r190CommonAnchorEdges a t.val t.val,TreeN.le_refl _⟩

theorem r194TerminalMark_eval (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (t : r193Terminal B) : r193HullEval a B (r194TerminalMark a B t) = t.val := by
  let k := r190CommonAnchorEdges a t.val t.val
  have hk : k = omegaComputedDistance a t.val := r190CommonAnchorEdges_diagonal a t.val
  have hb : TreeN.PathLE k (omegaComputedDistance a t.val) := by
    rw [hk]
    exact TreeN.le_refl _
  have h := r193Position_spec a t.val k hb
  change r193Position a t.val k = t.val
  apply (r192Prefix_code_eq a t.val t.val _ _ h.1 (fun _ he => he)).mpr
  rw [h.2]
  exact ⟨hk,TreeN.le_refl _⟩

theorem r194Prefix_iff_distance_add (a t x : OmegaNode TreeN.zero) :
    r192PathPrefix a t x ↔ omegaComputedDistance a x + omegaComputedDistance x t = omegaComputedDistance a t := by
  have h := omegaGreen_double_distance_unconditional a x t
  rw [r190Green_common_edge_count, r190CommonAnchorEdges_symmetric a x t] at h
  constructor
  · intro hp
    have hc := (r192PathPrefix_iff_count a t x).mp hp
    rw [hc, add_assoc] at h
    have he := CRing.add_left_cancel h
    apply natCast_injective (K := QStar)
    rw [natCast_add]
    exact he
  · intro hd
    have hc := congrArg (natCast (K := QStar)) hd
    rw [natCast_add] at hc
    rw [← hc, ← add_assoc] at h
    have he := CRing.add_right_cancel h
    apply (r192PathPrefix_iff_count a t x).mpr
    apply natCast_injective (K := QStar)
    apply mul_left_cancel' (LocalStar.two_ne_zero' (K := QStar))
    rw [LocalStar.two_mul', LocalStar.two_mul']
    exact he

theorem r194HullEval_unique (a : OmegaNode TreeN.zero) (B : List (OmegaNode TreeN.zero))
    (ha : InL a B) (F : r193HullQuot a B → OmegaNode TreeN.zero)
    (h : ∀ q t, InL t B → omegaComputedDistance (F q) t = omegaComputedDistance (r193HullEval a B q) t) :
    F = r193HullEval a B := by
  funext q
  induction q using Quot.inductionOn with
  | _ u =>
    let q : r193HullQuot a B := Quot.mk _ u
    let x := r193CodeValue a B u
    let y := F q
    let t := u.terminal.val
    have hx := (r193CodeValue_spec a B u).1
    have hda : omegaComputedDistance a y = omegaComputedDistance a x := by
      rw [omegaComputedDistance_symmetric y a, omegaComputedDistance_symmetric x a]
      exact h q a ha
    have hdt : omegaComputedDistance y t = omegaComputedDistance x t := h q t u.terminal.property
    have hy : r192PathPrefix a t y := by
      apply (r194Prefix_iff_distance_add a t y).mpr
      rw [hda,hdt]
      exact (r194Prefix_iff_distance_add a t x).mp hx
    change y = x
    apply (r192Prefix_code_eq a t t y x hy hx).mpr
    refine ⟨hda, ?_⟩
    rw [hda, r190CommonAnchorEdges_diagonal]
    exact r192PathPrefix_depth_le a t x hx


theorem r194Inverse_overlap_unique (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (G : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hrow : ∀ x, InL x B → G a x = 𝟘)
    (hcol : ∀ t, InL t B → G t a = 𝟘)
    (hmat : ∀ t, InL t B → t ≠ a → ∀ w, InL w B → w ≠ a →
      sumL B (fun v => G t v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse t w) :
    ∃ C : r193Terminal B → r193Terminal B → TreeN,
      (∀ s t, (natCast (C s t) : QStar) = G s.val t.val) ∧
      (∀ D : r193Terminal B → r193Terminal B → TreeN,
        (∀ s t, (natCast (D s t) : QStar) = G s.val t.val) → D = C) := by
  let C : r193Terminal B → r193Terminal B → TreeN := fun s t => r190CommonAnchorEdges a s.val t.val
  have hc : ∀ s t, (natCast (C s t) : QStar) = G s.val t.val := by
    intro s t
    rw [r190DtN_inverse_columns a B ha hn G hrow hcol hmat s.val t.val s.property t.property]
    exact (r190Green_common_edge_count a s.val t.val).symm
  refine ⟨C,hc,?_⟩
  intro D hd
  funext s t
  apply natCast_injective (K := QStar)
  exact (hd s t).trans (hc s t).symm

end Rootless
end LocalStar
