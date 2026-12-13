import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G79Cardinality
import Rootless_Ends.H1e5cBackwardCutClass

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem r191Cone_common_ancestor_comparable (x y v : OmegaNode TreeN.zero)
    (hx : OmegaInCone TreeN.zero x v) (hy : OmegaInCone TreeN.zero y v) :
    OmegaInCone TreeN.zero x y ∨ OmegaInCone TreeN.zero y x := by
  obtain ⟨m, hm⟩ := omegaParentIter_from_cone TreeN.zero x v hx
  obtain ⟨n, hn⟩ := omegaParentIter_from_cone TreeN.zero y v hy
  cases TreeN.le_or_lt m n with
  | inl h =>
      obtain ⟨k, hk⟩ := TreeN.exists_of_le h
      have he : omegaParentIter TreeN.zero x k = y := by
        rw [hk, omegaParentIter_add, hm] at hn
        exact hn
      apply Or.inr
      rw [← he]
      exact omegaParentIter_inCone x k
  | inr h =>
      obtain ⟨k, hk⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
      have he : omegaParentIter TreeN.zero y k = x := by
        rw [hk, omegaParentIter_add, hn] at hm
        exact hm
      apply Or.inl
      rw [← he]
      exact omegaParentIter_inCone y k

private theorem r191Confluent_cone (r x y : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero r (omegaComputedConfluent x y) ↔
      OmegaInCone TreeN.zero r x ∧ OmegaInCone TreeN.zero r y := by
  have h := omegaComputedConfluent_spec x y
  exact ⟨fun hr => ⟨omegaConfluentCone_trans _ _ _ hr h.1,
    omegaConfluentCone_trans _ _ _ hr h.2.1⟩, fun hr => h.2.2 r hr.1 hr.2⟩

private def r191Deeper (x y : OmegaNode TreeN.zero) : OmegaNode TreeN.zero :=
  letI : Decidable (OmegaInCone TreeN.zero x y) := omegaConeDecidable x y
  if OmegaInCone TreeN.zero x y then y else x

private theorem r191Deeper_cases (x y : OmegaNode TreeN.zero) :
    r191Deeper x y = x ∨ r191Deeper x y = y := by
  letI : Decidable (OmegaInCone TreeN.zero x y) := omegaConeDecidable x y
  by_cases h : OmegaInCone TreeN.zero x y
  · exact Or.inr (by rw [r191Deeper, ite_eq_left h])
  · exact Or.inl (by rw [r191Deeper, ite_eq_right h])

private theorem r191Deeper_cone (r x y : OmegaNode TreeN.zero)
    (hc : OmegaInCone TreeN.zero x y ∨ OmegaInCone TreeN.zero y x) :
    OmegaInCone TreeN.zero r (r191Deeper x y) ↔
      OmegaInCone TreeN.zero r x ∨ OmegaInCone TreeN.zero r y := by
  letI : Decidable (OmegaInCone TreeN.zero x y) := omegaConeDecidable x y
  by_cases h : OmegaInCone TreeN.zero x y
  · rw [show r191Deeper x y = y by rw [r191Deeper, ite_eq_left h]]
    exact ⟨Or.inr, fun hr => hr.elim (fun hx => omegaConfluentCone_trans r x y hx h) id⟩
  · have hy : OmegaInCone TreeN.zero y x := hc.elim (fun hx => (h hx).elim) id
    rw [show r191Deeper x y = x by rw [r191Deeper, ite_eq_right h]]
    exact ⟨Or.inl, fun hr => hr.elim id (fun hz => omegaConfluentCone_trans r y x hz hy)⟩

def r191Median (a s t : OmegaNode TreeN.zero) : OmegaNode TreeN.zero :=
  r191Deeper (r191Deeper (omegaComputedConfluent a s) (omegaComputedConfluent a t))
    (omegaComputedConfluent s t)

theorem r191Median_cone (r a s t : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero r (r191Median a s t) ↔
      (OmegaInCone TreeN.zero r a ∧ OmegaInCone TreeN.zero r s) ∨
      (OmegaInCone TreeN.zero r a ∧ OmegaInCone TreeN.zero r t) ∨
      (OmegaInCone TreeN.zero r s ∧ OmegaInCone TreeN.zero r t) := by
  let x := omegaComputedConfluent a s
  let y := omegaComputedConfluent a t
  let z := omegaComputedConfluent s t
  have hx := omegaComputedConfluent_spec a s
  have hy := omegaComputedConfluent_spec a t
  have hz := omegaComputedConfluent_spec s t
  have hxy := r191Cone_common_ancestor_comparable x y a hx.1 hy.1
  have hd : OmegaInCone TreeN.zero (r191Deeper x y) z ∨
      OmegaInCone TreeN.zero z (r191Deeper x y) := by
    cases r191Deeper_cases x y with
    | inl h =>
        rw [h]
        exact r191Cone_common_ancestor_comparable x z s hx.2.1 hz.1
    | inr h =>
        rw [h]
        exact r191Cone_common_ancestor_comparable y z t hy.2.1 hz.2.1
  change OmegaInCone TreeN.zero r (r191Deeper (r191Deeper x y) z) ↔ _
  rw [r191Deeper_cone r _ _ hd, r191Deeper_cone r _ _ hxy]
  change (OmegaInCone TreeN.zero r (omegaComputedConfluent a s) ∨
    OmegaInCone TreeN.zero r (omegaComputedConfluent a t)) ∨
    OmegaInCone TreeN.zero r (omegaComputedConfluent s t) ↔ _
  rw [r191Confluent_cone r a s, r191Confluent_cone r a t, r191Confluent_cone r s t]
  constructor
  · intro h
    exact h.elim (fun h' => h'.elim Or.inl (fun h'' => Or.inr (Or.inl h'')))
      (fun h' => Or.inr (Or.inr h'))
  · intro h
    exact h.elim (fun h' => Or.inl (Or.inl h'))
      (fun h' => h'.elim (fun h'' => Or.inl (Or.inr h'')) Or.inr)

private theorem r191Median_separator (a s t : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeSeparatesTerminals e.1 e.2 a (r191Median a s t) ↔
      omegaEdgeSeparatesTerminals e.1 e.2 a s ∧
      omegaEdgeSeparatesTerminals e.1 e.2 a t := by
  let r := omegaStep TreeN.zero e.1 e.2
  let A := OmegaInCone TreeN.zero r a
  let S := OmegaInCone TreeN.zero r s
  let T := OmegaInCone TreeN.zero r t
  let M := OmegaInCone TreeN.zero r (r191Median a s t)
  have hm : M ↔ (A ∧ S) ∨ (A ∧ T) ∨ (S ∧ T) := r191Median_cone r a s t
  change ((¬ A ∧ M) ∨ (A ∧ ¬ M)) ↔
    ((¬ A ∧ S) ∨ (A ∧ ¬ S)) ∧ ((¬ A ∧ T) ∨ (A ∧ ¬ T))
  constructor
  · intro h
    cases h with
    | inl h =>
        have hst : S ∧ T := by
          cases hm.mp h.2 with
          | inl h' => exact (h.1 h'.1).elim
          | inr h' =>
              cases h' with
              | inl h'' => exact (h.1 h''.1).elim
              | inr h'' => exact h''
        exact ⟨Or.inl ⟨h.1, hst.1⟩, Or.inl ⟨h.1, hst.2⟩⟩
    | inr h =>
        exact ⟨Or.inr ⟨h.1, fun hs => h.2 (hm.mpr (Or.inl ⟨h.1, hs⟩))⟩,
          Or.inr ⟨h.1, fun ht => h.2 (hm.mpr (Or.inr (Or.inl ⟨h.1, ht⟩)))⟩⟩
  · intro h
    cases h.1 with
    | inl hs =>
        cases h.2 with
        | inl ht => exact Or.inl ⟨hs.1, hm.mpr (Or.inr (Or.inr ⟨hs.2, ht.2⟩))⟩
        | inr ht => exact (hs.1 ht.1).elim
    | inr hs =>
        cases h.2 with
        | inl ht => exact (ht.1 hs.1).elim
        | inr ht =>
            apply Or.inr
            refine ⟨hs.1, ?_⟩
            intro hM
            exact (hm.mp hM).elim (fun h' => hs.2 h'.2)
              (fun h' => h'.elim (fun h'' => ht.2 h''.2) (fun h'' => hs.2 h''.1))

theorem r191Median_common_path (a s t : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaComputedPairHullEdges a (r191Median a s t)) ↔
      InL e (omegaComputedPairHullEdges a s) ∧ InL e (omegaComputedPairHullEdges a t) := by
  rw [omegaComputedPairHullEdges_mem_iff, omegaComputedPairHullEdges_mem_iff,
    omegaComputedPairHullEdges_mem_iff]
  exact r191Median_separator a s t e

theorem r191PairHull_count (a t : OmegaNode TreeN.zero) :
    countL (omegaComputedPairHullEdges a t) = omegaComputedDistance a t := by
  let p := omegaComputedConfluentPath a t
  change countL (appL (omegaUpEdges a p.leftLength) (omegaUpEdges t p.rightLength)) =
    p.leftLength + p.rightLength
  rw [omegaListCount_appL, omegaUpEdges_count, omegaUpEdges_count]

theorem r191Median_distance (a s t : OmegaNode TreeN.zero) :
    omegaComputedDistance a (r191Median a s t) = r190CommonAnchorEdges a s t := by
  let L := omegaComputedPairHullEdges a s
  let R := omegaComputedPairHullEdges a t
  let H := omegaComputedPairHullEdges a (r191Median a s t)
  let p := fun e : OmegaOrientedEdge TreeN.zero => memB e L
  have hnL : NodupL R := omegaConfluentPath_edges_nodup a t (omegaComputedConfluentPath a t)
  have hnH : NodupL H := omegaConfluentPath_edges_nodup a (r191Median a s t)
    (omegaComputedConfluentPath a (r191Median a s t))
  have hc : countL H = countL (filterL p R) := by
    apply omegaListCount_eq_of_same_members H (filterL p R) hnH (nodup_filterL p hnL)
    intro e
    rw [inL_filterL_iff]
    change InL e H ↔ InL e R ∧ memB e L = true
    rw [memB_iff]
    exact (r191Median_common_path a s t e).trans ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩
  calc
    _ = countL H := (r191PairHull_count a (r191Median a s t)).symm
    _ = countL (filterL p R) := hc
    _ = r190CommonAnchorEdges a s t := countL_filterL p R

theorem r191Green_median_depth (a s t : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a s t = natCast (omegaComputedDistance a (r191Median a s t)) := by
  rw [r191Median_distance, r190Green_common_edge_count]

theorem r191DtN_inverse_median_depth (a s t : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (G : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hrow : ∀ x, InL x B → G a x = 𝟘)
    (hcol : ∀ u, InL u B → G u a = 𝟘)
    (hmat : ∀ u, InL u B → u ≠ a → ∀ w, InL w B → w ≠ a →
      sumL B (fun v => G u v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse u w)
    (hs : InL s B) (ht : InL t B) :
    G s t = natCast (omegaComputedDistance a (r191Median a s t)) := by
  rw [r190DtN_inverse_columns a B ha hn G hrow hcol hmat s t hs ht]
  exact r191Green_median_depth a s t

end Rootless
end LocalStar
