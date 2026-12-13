module

public import LocalStar.BarycentricCompletion
public import LocalStar.BarycentricInfiniteSupport
public import LocalStar.BarycentricRealCoordinates

@[expose] public section

/-!
# Task 31 — regression controls for the barycentric completion

Concrete, non-tautological instances at the arities `b = 1, 2, 4` (arity `0` and the controls that
need the properness / local-compactness modules are in the `Examples` namespaces at the end of
`LocalStar.BarycentricCompletionProperness` and `LocalStar.BarycentricLocalObstructions`, which sit
at the depth budget and cannot be imported here).

* completed vertex distances: root–child `1` (`b = 1`), parent–child `1` and siblings `2`
  (`b = 2`), siblings `2` (`b = 4`), all through the constant-sequence embedding;
* injectivity of the embedding on distinct vertices; two support witnesses with one completion
  point;
* the nonconstant Cauchy sequence `infPt u1`: a concrete positive step `bdist (P 0) (P 1) = 1/4`,
  its Cauchy data, the tracked tower of its embedded points and the identification of the tower
  limit with the class of the sequence;
* explicit finite candidates excluded as limits (the root vertex at `b = 1`, the vertex `[h0]` at
  `b = 4`);
* real coordinates: the real distance of two embedded sibling vertices is `2`;
* local non-total-boundedness at `b = 1` and `b = 4` and a concrete separated pair.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ maxN)

namespace LocalStar

namespace SComplex

namespace Task31Tests

open FTree Ground BaryMetricExamples

/-! ## Completed vertex distances -/

theorem test_b1_completed_root_child :
    completedDist (embedBary (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one)))))
      (embedBary (BaryPtE.mk (vertexPt [u1]))) = 𝟙 := by
  rw [completedDist_embed, bdistE_mk, test_b1_root_child]
  rfl

theorem test_b2_completed_parent_child :
    completedDist (embedBary (BaryPtE.mk (vertexPt [d0])))
      (embedBary (BaryPtE.mk (vertexPt [d1, d0]))) = 𝟙 := by
  rw [completedDist_embed, bdistE_mk, test_b2_parent_child]
  rfl

theorem test_b2_completed_siblings :
    completedDist (embedBary (BaryPtE.mk (vertexPt [d0]))) (embedBary (BaryPtE.mk (vertexPt [d1]))) =
      𝟙 + 𝟙 := by
  rw [completedDist_embed, bdistE_mk, test_b2_siblings, TreeR.ofQ_add]
  rfl

theorem test_b4_completed_siblings :
    completedDist (embedBary (BaryPtE.mk (vertexPt [h0]))) (embedBary (BaryPtE.mk (vertexPt [h1]))) =
      𝟙 + 𝟙 := by
  rw [completedDist_embed, bdistE_mk, test_b4_siblings, TreeR.ofQ_add]
  rfl

/-- Injectivity on two distinct sibling vertices (`b = 4`). -/
theorem test_b4_embed_distinct :
    embedBary (BaryPtE.mk (vertexPt [h0])) ≠ embedBary (BaryPtE.mk (vertexPt [h1])) :=
  embed_mk_ne fun h => test_b4_nonzero ((bdist_eq_zero_iff _ _).mpr h)

/-- Two different support witnesses define one completion point (`b = 2`). -/
theorem test_b2_witnesses_one_point :
    (vertexPtW [d0] []).coef.supp ≠ (vertexPt [d0]).coef.supp ∧
      embedBary (BaryPtE.mk (vertexPtW [d0] [])) = embedBary (BaryPtE.mk (vertexPt [d0])) :=
  ⟨test_witness_collapse.1, embed_mk_eqv test_witness_collapse.2.1⟩

/-! ## The nonconstant Cauchy sequence at `b = 1` -/

/-- A concrete positive step: `bdist (P 0) (P 1) = 1/4`. -/
theorem test_b1_first_step :
    bdist (infPt u1 TreeN.zero) (infPt u1 TreeN.one) = eps TreeN.one * eps TreeN.one := by
  calc
    bdist (infPt u1 TreeN.zero) (infPt u1 TreeN.one) =
        bdist (vertexPt ([] : Word (Child TreeN.one)))
          (mixPt (vertexPt []) (vertexPt [u1]) (infW TreeN.zero)
            (infW_nonneg TreeN.zero) (infW_le_one TreeN.zero)) := rfl
    _ = infW TreeN.zero * bdist (vertexPt []) (vertexPt [u1]) :=
      bdist_mix _ _ _ (infW_nonneg TreeN.zero) (infW_le_one TreeN.zero)
    _ = eps TreeN.one * eps TreeN.one := by
      rw [test_b1_root_child, mul_one]
      rfl

theorem test_b1_first_step_pos : 𝟘 < bdist (infPt u1 TreeN.zero) (infPt u1 TreeN.one) := by
  rw [test_b1_first_step]
  exact mul_pos (eps_pos _) (eps_pos _)

/-- The Cauchy data of the sequence. -/
def seqB1 : BaryCSeq TreeN.one := ⟨fun n => BaryPtE.mk (infPt u1 n), fun k => k, infPt_isMod u1⟩

/-- The sequence is not constant: its first two terms are distinct extensional points. -/
theorem test_b1_nonconstant : seqB1.seq TreeN.zero ≠ seqB1.seq TreeN.one := fun h => by
  have e := congrArg (bdistE (seqB1.seq TreeN.zero)) h
  rw [bdistE_self] at e
  exact ne_of_lt test_b1_first_step_pos e

/-- The tower of embedded terms (explicit representatives, modulus `k ↦ k`). -/
def towerB1 : BaryTower TreeN.one where
  rep := fun i => constB (BaryPtE.mk (infPt u1 i))
  ν := fun k => k
  isMod := fun k i j hi hj => by
    show completedDist (embedBary _) (embedBary _) ≤ _
    rw [completedDist_embed]
    exact TreeR.ofQ_le_ofQ (infPt_isMod u1 k i j hi hj)

/-- **Tracked completeness, concretely**: the diagonal limit of the tower of embedded terms is the
completion class of the sequence itself. -/
theorem test_b1_tower_limit : towerB1.limit = BaryComplete.mk seqB1 :=
  mk_eq_of_seq_eq fun _ => rfl

/-! ## Finite candidates excluded as limits -/

/-- The root vertex is not a limit of the sequence (`b = 1`). -/
theorem test_b1_root_not_limit :
    ¬ ∀ k, ∃ N : TreeN, ∀ n, PathLE N n →
      bdistE (BaryPtE.mk (infPt u1 n)) (BaryPtE.mk (vertexPt [])) ≤ eps k :=
  fun h => infPt_no_limit u1 ⟨_, h⟩

/-- An explicit positive lower bound for the distance of late terms to the vertex `[h0]`
(`b = 4`). -/
theorem test_b4_far_from_vertex {n : TreeN}
    (hn : PathLE (succ (maxDepth (realizePot (vertexPt [h0])).supp)) n) :
    𝟘 < bdist (infPt h0 n) (vertexPt [h0]) :=
  lt_of_lt_of_le (infW_pos _) (infPt_far h0 _ hn)

/-! ## Real coordinates -/

theorem test_b2_real_siblings :
    realDist (toReal (vertexPt [d0])) (toReal (vertexPt [d1])) = 𝟙 + 𝟙 := by
  rw [realDist_toReal, test_b2_siblings, TreeR.ofQ_add]
  rfl

/-! ## Local non-total-boundedness -/

theorem test_b1_ball_not_totallyBounded :
    ¬ TotallyBoundedE (fun x => bdistE (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one)))) x <
      eps TreeN.zero) :=
  ball_not_totallyBounded u1 TreeN.zero

theorem test_b4_ball_not_totallyBounded (k : TreeN) :
    ¬ TotallyBoundedE (fun x => bdistE (BaryPtE.mk (vertexPt ([] : Word (Child four)))) x < eps k) :=
  ball_not_totallyBounded h0 k

/-- A concrete separated pair of the ray family (`b = 2`, radius `1`). -/
theorem test_b2_separated_pair :
    eps (succ (succ TreeN.zero)) ≤ bdist (rayPt d0 TreeN.zero TreeN.zero) (rayPt d0 TreeN.zero TreeN.one) :=
  rayPt_separated d0 TreeN.zero (TreeN.lt_succ_self _)

end Task31Tests

end SComplex

end LocalStar

end
