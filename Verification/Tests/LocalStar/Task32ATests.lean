module

public import LocalStar.BarycentricFlowFinite

@[expose] public section

/-!
# Task 32A — regression controls for the finite edge-flow foundations

Concrete, non-tautological instances at the arities `b = 0, 1, 2, 4` of the finite rational flow
theory of `LocalStar.BarycentricFlowFinite`:

* `b = 0`: the only rational point is the root vertex (root weight `1`, zero flow);
* `b = 1`: a depth-two chain — both chain coordinates are `1`, the outgoing flow of `[u1]` is `1`
  (no mass at `[u1]`), the truncation at depth `1` of its flow is the vertex `[u1]`;
* `b = 2`: the midpoint of the two first-level vertices — the root flow splits `1/2 + 1/2`, the exact
  root outflow is `1`;
* `b = 2`: a genuine nonzero first moment (`2` for the depth-two vertex), both as `firstMoment` and as
  the finite edge-mass sum over depths `1..2`;
* `b = 4`: a concrete finite combination `½ δ_[h0] + ½ δ_[h0 h1]` (the vertex `h1 :: [h0]`) with a
  **strict** outgoing-flow inequality at `[h0]`, because the vertex mass `½` remains there;
* `b = 4`: a nontrivial finite truncation distance `1/4` between the depth-`1` and depth-`2`
  truncations of the geometric ray flow, and its first-level and weight data.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
open Word (depth)

namespace LocalStar

namespace SComplex

namespace Task32ATests

open FTree Ground BaryMetricExamples

/-! ## `b = 0`: the root-only tree -/

/-- `b = 0`: every rational point has root weight `1` (root normalization with an empty child sum). -/
theorem test_b0_root_weight (p : BaryPt TreeN.zero) : p.coef.fn [] = 𝟙 := by
  have h := realize_root_flow p
  rw [sumC_eq_zero (fun c => (Child.zero_empty c).elim), add_zero] at h
  exact h.symm

/-- `b = 0`: the first level carries no flow. -/
theorem test_b0_level_one (p : BaryPt TreeN.zero) : levelQ (realize p) (succ TreeN.zero) = 𝟘 := by
  have h := realize_mass_telescope p TreeN.zero
  have e : sumL (ballL TreeN.zero TreeN.zero) p.coef.fn = p.coef.fn [] := add_zero _
  rw [e, test_b0_root_weight p] at h
  have h2 : -𝟙 + (𝟙 + levelQ (realize p) (succ TreeN.zero)) = -𝟙 + 𝟙 := by rw [h]
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

/-! ## `b = 1`: a depth-two chain -/

theorem test_b1_chain_coords : realize (vertexPt [u1, u1]) [u1] = 𝟙 ∧
    realize (vertexPt [u1, u1]) [u1, u1] = 𝟙 := by
  refine ⟨?_, ?_⟩
  · rw [realize_vertex, xcoord_fn]
    exact ecoord_mem (u := [u1, u1]) (e := [u1]) (Or.inr (Or.inl rfl))
  · rw [realize_vertex, xcoord_fn]
    exact ecoord_mem (u := [u1, u1]) (e := [u1, u1]) (Or.inl rfl)

/-- `b = 1`: the conservation identity at `[u1]` — no mass sits there, so the whole incoming flow
`1` leaves through the child. -/
theorem test_b1_chain_outflow : sumC TreeN.one (fun c => realize (vertexPt [u1, u1]) (c :: [u1])) = 𝟙 := by
  have h := realize_flow (vertexPt [u1, u1]) (v := [u1]) (fun e => nomatch e)
  have h0 : (vertexPt [u1, u1]).coef.fn [u1] = 𝟘 :=
    pt_ne (a := [u1, u1]) (x := [u1]) (fun e => nomatch e)
  rw [h0, zero_add, test_b1_chain_coords.1] at h
  exact h.symm

/-- `b = 1`: the depth-`1` truncation of the chain flow is the vertex `[u1]` (its coefficient there
is the full incoming flow `1`). -/
theorem test_b1_chain_trunc_one :
    (truncPt (flowOfPt (vertexPt [u1, u1])) TreeN.one).coef.fn [u1] = 𝟙 := by
  show truncCoef (flowOfPt (vertexPt [u1, u1])) TreeN.one [u1] = 𝟙
  rw [truncCoef_eq _ (N := TreeN.one) (v := [u1]) rfl]
  exact (weightQ_add_child (realize (vertexPt [u1, u1])) (v := [u1]) (fun e => nomatch e)).trans
    test_b1_chain_coords.1

/-! ## `b = 2`: the root flow split between two children -/

/-- The midpoint of the two first-level vertices. -/
def midB2 : BaryPt TreeN.two :=
  mixPt (vertexPt [d0]) (vertexPt [d1]) (eps TreeN.one) (eps_nonneg _) (eps_le_one _)

theorem half_complement : (𝟙 : QStar) + -eps TreeN.one = eps TreeN.one := by
  rw [← eps_zero (K := QStar)]
  exact eps_sub_succ TreeN.zero

theorem test_b2_mid_split : realize midB2 [d0] = eps TreeN.one ∧ realize midB2 [d1] = eps TreeN.one := by
  refine ⟨?_, ?_⟩
  · unfold midB2
    rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
      ecoord_mem (u := [d0]) (e := [d0]) (Or.inl rfl),
      ecoord_not_mem (u := [d1]) (e := [d0]) (fun h => by
        cases h with
        | inl e => exact d0_ne_d1 (List.cons.inj e).1
        | inr h => exact h.elim),
      mul_one, mul_zero, add_zero, half_complement]
  · unfold midB2
    rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
      ecoord_mem (u := [d1]) (e := [d1]) (Or.inl rfl),
      ecoord_not_mem (u := [d0]) (e := [d1]) (fun h => by
        cases h with
        | inl e => exact d0_ne_d1 (List.cons.inj e).1.symm
        | inr h => exact h.elim),
      mul_one, mul_zero, zero_add]

/-- The exact root outflow of the midpoint is `1` (no root mass). -/
theorem test_b2_mid_root_outflow : sumC TreeN.two (fun c => realize midB2 [c]) = 𝟙 := by
  have h := realize_root_flow midB2
  have h0 : midB2.coef.fn [] = 𝟘 := by
    show (𝟙 + -eps TreeN.one) * pt [d0] [] + eps TreeN.one * pt [d1] [] = 𝟘
    rw [pt_ne (a := [d0]) (x := ([] : Word (Child TreeN.two))) (fun e => nomatch e),
      pt_ne (a := [d1]) (x := ([] : Word (Child TreeN.two))) (fun e => nomatch e), mul_zero, mul_zero,
      add_zero]
  rw [h0, zero_add] at h
  exact h.symm

/-! ## A genuine nonzero first moment -/

/-- The first moment of the depth-two vertex at `b = 2` is `2` (via the distance to the root). -/
theorem test_b2_first_moment : firstMoment (vertexPt [d0, d0]) = 𝟙 + 𝟙 := by
  rw [← bdist_root_eq_firstMoment]
  exact test_b2_depth_two

/-- The same value as the finite edge-mass sum over depths `1..2` (B6). -/
theorem test_b2_edge_mass :
    sumL (shellL TreeN.two TreeN.zero TreeN.two) (realize (vertexPt [d0, d0])) = 𝟙 + 𝟙 := by
  rw [first_moment (vertexPt [d0, d0]) (N := TreeN.two) (fun u hu => pt_ne (fun e => by
      rw [e] at hu
      exact TreeN.lt_irrefl _ hu))]
  exact test_b2_first_moment

/-! ## `b = 4`: a finite combination with a strict outgoing-flow inequality -/

/-- `½ δ_[h0] + ½ δ_(h1 :: [h0])`. -/
def mixB4 : BaryPt four :=
  mixPt (vertexPt [h0]) (vertexPt [h1, h0]) (eps TreeN.one) (eps_nonneg _) (eps_le_one _)

theorem test_b4_mix_coef : mixB4.coef.fn [h0] = eps TreeN.one := by
  show (𝟙 + -eps TreeN.one) * pt [h0] [h0] + eps TreeN.one * pt [h1, h0] [h0] = eps TreeN.one
  rw [pt_self, pt_ne (a := [h1, h0]) (x := [h0]) (fun e => nomatch e), mul_one, mul_zero, add_zero,
    half_complement]

theorem test_b4_mix_edge : realize mixB4 [h0] = 𝟙 := by
  unfold mixB4
  rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
    ecoord_mem (u := [h0]) (e := [h0]) (Or.inl rfl),
    ecoord_mem (u := [h1, h0]) (e := [h0]) (Or.inr (Or.inl rfl)), mul_one, mul_one,
    half_complement]
  exact (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero

/-- **Strict conservation inequality**: at `[h0]` the outgoing flow is `1/2`, strictly below the
incoming flow `1`, because the vertex mass `1/2` remains at `[h0]`. -/
theorem test_b4_strict_outflow :
    sumC four (fun c => realize mixB4 (c :: [h0])) = eps TreeN.one ∧
      sumC four (fun c => realize mixB4 (c :: [h0])) < realize mixB4 [h0] := by
  have h := realize_flow mixB4 (v := [h0]) (fun e => nomatch e)
  rw [test_b4_mix_coef] at h
  refine ⟨?_, ?_⟩
  · have h2 : -eps TreeN.one + realize mixB4 [h0] =
        -eps TreeN.one + (eps TreeN.one + sumC four (fun c => realize mixB4 (c :: [h0]))) := by rw [← h]
    rw [← add_assoc, neg_add_cancel, zero_add, test_b4_mix_edge, add_comm, half_complement] at h2
    exact h2.symm
  · rw [h, add_comm]
    exact lt_add_of_pos_right (eps_pos TreeN.one)

/-! ## `b = 4`: a nontrivial truncation distance -/

/-- Two successive truncations of the geometric ray flow are at distance exactly `1/4` (C6). -/
theorem test_b4_trunc_dist :
    bdist (truncPt (geoFlow h0) TreeN.one) (truncPt (geoFlow h0) TreeN.two) = eps TreeN.two := by
  have h := trunc_dist (geoFlow h0) TreeN.one TreeN.one
  rw [show sumL (shellL four TreeN.one TreeN.one) (geoFlow h0).fn =
      eps TreeN.one + -eps (TreeN.one + TreeN.one) from geo_shell h0 TreeN.one TreeN.one] at h
  exact h.trans (eps_sub_succ TreeN.one)

/-- The geometric flow: second-level flow `1/4` and positive reconstructed weights. -/
theorem test_b4_geo_data : levelQ (geoFn h0) TreeN.two = eps TreeN.two ∧
    weightQ (geoFn h0) [] = eps TreeN.one ∧ weightQ (geoFn h0) [h0] = eps TreeN.two :=
  ⟨geo_level h0 TreeN.one, geo_weight_root h0, geo_weight_chain h0 TreeN.zero⟩

/-- The depth-`0` truncation of the geometric flow is the root vertex. -/
theorem test_b4_trunc_zero :
    BaryPt.Eqv (truncPt (geoFlow h0) TreeN.zero) (vertexPt ([] : Word (Child four))) :=
  truncPt_zero_eqv (geoFlow h0)

end Task32ATests

end SComplex

end LocalStar

end
