module

public import LocalStar.EdgeL1Metric
public import LocalStar.VertexRayComparison
public import LocalStar.SpaceAtlasCompleteness
public import LocalStar.SpaceAtlasManifold

@[expose] public section

/-!
# Task 30 — kernel-checked controls for the structural atlas

Concrete instances at arities `b = 0, 1, 2, 4` for the prefix-uniform completion, the fan /
compactness equivalence, the vertex-versus-ray comparison, the edge-coordinate `L¹` distance and
the completion boundary of `TreeR QStar` (agreement of the modulus-adjusted diagonal, failure of the
raw diagonal).  The barycentric metric controls (support witnesses, root / parent-child / sibling /
depth-two distances, a genuine non-vertex distance, separation, weak-versus-metric strictness and
local dimension) live in `LocalStar.BarycentricMetric` (namespace `BaryMetricExamples`), because
that branch already has the maximal admitted import depth.
-/

open CSR CRing TField TOField ListOps Ray RayUniform TreeR

namespace LocalStar.Task30Tests

open FTree EdgeL1 VertexRay MetricTop

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
abbrev four : TreeN := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

theorem d0_ne_d1 : d0 ≠ d1 := by decide
theorem h0_ne_h1 : h0 ≠ h1 := by decide

/-! ## Arity zero and one -/

theorem test_b0_no_ray (r : Ray (Child TreeN.zero)) : False := ray_b0_empty r

theorem test_b0_compact : (prefixTopology (Child TreeN.zero)).Compact (fun _ => True) := compact_b0

theorem test_b1_compact : (prefixTopology (Child TreeN.one)).Compact (fun _ => True) := compact_b1

/-! ## Prefix-uniform completion at `b = 2` -/

/-- The rays `d0^n d1 d1 …` converge prefix-uniformly to the constant ray `d0 d0 …`. -/
theorem test_b2_prefix_limit :
    modLimit (prefixRays (const d1) (const d0)) (fun k => k) = const d0 :=
  prefixRays_limit (const d1) (const d0)

/-- A second, different valid modulus (`k ↦ k + 1`) gives the same limit (P4). -/
theorem test_b2_modulus_indep :
    modLimit (prefixRays (const d1) (const d0)) TreeN.succ = const d0 := by
  have hμ : RayCauchyMod (prefixRays (const d1) (const d0)) TreeN.succ := fun k m n hm hn =>
    prefixRays_cauchyMod (const d1) (const d0) k m n
      (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) hm)
      (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) hn)
  rw [modLimit_indep hμ (prefixRays_cauchyMod _ _)]
  exact test_b2_prefix_limit

/-- The terms of the sequence are genuinely different from the limit (nontrivial convergence). -/
theorem test_b2_terms_differ (n : TreeN) : prefixRays (const d1) (const d0) n ≠ const d0 := by
  intro h
  have e : rayOf (const d1) (prefixAt (const d0) n) n = d0 := congrFun h n
  rw [rayOf_tail (const d1) (prefixAt (const d0) n) (by rw [depth_prefixAt]; exact TreeN.le_refl n)]
    at e
  exact d0_ne_d1 e.symm

/-- **Vertex metric vs ray boundary at `b = 2`.** -/
theorem test_b2_vertex_vs_ray :
    ¬ GCauchy (prefixAt (const d0)) ∧ RayConverges (prefixRays (const d1) (const d0)) (const d0) :=
  ⟨(vertex_vs_ray (const d1) (const d0)).1, (vertex_vs_ray (const d1) (const d0)).2.2.2.2⟩

/-- Boundary atlas at `b = 2`: compactness of the binary boundary is exactly the fan principle. -/
theorem test_b2_compact_iff_fan :
    (prefixTopology (Child TreeN.two)).Compact (fun _ => True) ↔ FanPrinciple (Child TreeN.two) :=
  compact_iff_fan_child d0

/-! ## Edge-coordinate `L¹` distance -/

/-- The root-path edge-indicator vector of a vertex as a finitely supported function. -/
def evec {b : TreeN} (u : Word (Child b)) : Energy.FinPot b :=
  ⟨ecoord u, sufs u, fun _ he => ecoord_not_mem he⟩

theorem test_b4_l1_siblings : l1dist (evec [h0]) (evec [h1]) = 𝟙 + 𝟙 := by
  rw [l1dist_of_ecoord (fun _ => rfl) (fun _ => rfl)]
  exact globalR_siblings [] h0_ne_h1

theorem test_b2_l1_depth_two : l1dist (evec ([] : Word (Child TreeN.two))) (evec [d0, d0]) = 𝟙 + 𝟙 := by
  rw [l1dist_of_ecoord (u := []) (v := [d0, d0]) (fun _ => rfl) (fun _ => rfl)]
  exact globalR_root_chain d0

theorem test_b1_l1_parent_child : l1dist (evec [u1]) (evec [u1, u1]) = 𝟙 := by
  rw [l1dist_of_ecoord (fun _ => rfl) (fun _ => rfl)]
  exact globalR_parent_child [u1] u1

/-- Two support witnesses for the same function are at distance `0`. -/
theorem test_witness_zero :
    l1dist (evec [d0]) ⟨ecoord [d0], [[d0], [d1]], fun _ he => ecoord_not_mem (fun h => he
      (match h with
       | Or.inl e => Or.inl e
       | Or.inr h' => h'.elim))⟩ = 𝟘 :=
  (l1dist_eq_zero_iff _ _).mpr (fun _ => rfl)

/-! ## Metric topology of `QStar` -/

theorem test_qstar_separated :
    ∃ U V : QStar → Prop, MOpen (absDist QStar) U ∧ MOpen (absDist QStar) V ∧ U 𝟘 ∧ V 𝟙 ∧
      ∀ z, U z → V z → False :=
  separate_of_pos (absDist QStar) (by
    show (𝟘 : QStar) < TOField.abs ((𝟘 : QStar) + -𝟙)
    rw [zero_add, abs_neg, abs_of_pos zero_lt_one]
    exact zero_lt_one)

/-! ## The completion boundary of `TreeR QStar` -/

/-- **Disagreement**: the raw diagonal of explicit representatives of a constant (Cauchy) class
sequence is not Cauchy. -/
theorem test_raw_diagonal_fails :
    ¬ IsCauchy (fun n => (bump (K := QStar) n).seq n) :=
  rawDiag_counterexample.2.2.1

/-- **Agreement**: the modulus-adjusted diagonal of the same representatives is Cauchy and its
explicit limit is `0`. -/
theorem test_repDiag_agrees :
    IsCauchy (repDiag (bump (K := QStar))) ∧
      ConvergesTo (fun n => mkR (bump (K := QStar) n)) (ofQ 𝟘) := by
  have hc : RCauchyMod (fun n => mkR (bump (K := QStar) n)) (fun k => k) :=
    rawDiag_counterexample.2.1
  refine ⟨repDiag_isCauchy (rcauchy_of_rcauchyMod hc), ?_⟩
  have h := repLimit_converges bump (fun k => k) hc
  have e : repLimit bump (fun k => k) hc = ofQ 𝟘 := by
    apply limit_unique h
    intro k
    exact ⟨TreeN.zero, fun n _ => by
      show RClose (mkR (bump (K := QStar) n)) (ofQ 𝟘) (eps k)
      rw [mkR_bump]
      exact rclose_self _ (eps k) (eps_nonneg k)⟩
  rw [e] at h
  exact h

/-! ## Real-line topology -/

/-- Translating by `1` is a homeomorphism of `TreeR QStar`; it moves `0` to `1`. -/
theorem test_translate_one : (translateChart (K := QStar) 𝟙).f 𝟘 = 𝟙 := CSR.zero_add 𝟙

/-- The open interval `(0, 1)` of `TreeR QStar` is open. -/
theorem test_interval_open : (realTopology QStar).IsOpen (fun y => (𝟘 : TreeRStar) < y ∧ y < 𝟙) :=
  interval_open 𝟘 𝟙

end LocalStar.Task30Tests

end
