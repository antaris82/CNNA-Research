import Bridge.SkewGauge5.SkewGaugeHelmert
import Bridge.FiniteIndexPort
import Bridge.NumberEvaluation
import LocalStar.ResponseGenesisLongitudinalLieGeneration
import Rootless_Global.G577HistoricalMixedReflection
-- CL-85 (claim 68d3f207fd83458ead71629730dd174f): accepted candidate SkewGaugeNativePort.lean, body verbatim; integrated as comparison module Bridge.SkewGauge5.SkewGaugeNativePort.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.PLie LocalStar.Rootless CSR CRing TField FinSum
open scoped Matrix BigOperators

namespace CNNAComparison.SkewGauge5

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing

def vertex (i : Fin 5) : LV four :=
  Fin.cases LV.center (fun j => LV.leaf (IndexPort.decode j)) i

def vertexIndex (u : LV four) : Fin 5 :=
  match u with
  | .center => 0
  | .leaf j => (IndexPort.encode j : Fin 4).succ

theorem vertex_index (u : LV four) : vertex (vertexIndex u) = u := by
  cases u with
  | center => rfl
  | leaf j =>
    change LV.leaf (IndexPort.decode (IndexPort.encode j)) = LV.leaf j
    rw [IndexPort.decode_encode]

theorem index_vertex (i : Fin 5) : vertexIndex (vertex i) = i := by
  refine Fin.cases rfl (fun j => ?_) i
  change (IndexPort.encode (IndexPort.decode j : Child four)).succ = j.succ
  exact congrArg Fin.succ (IndexPort.encode_decode (b := four) j)

private theorem decode_last (c : UnitChild) (b : TreeN) :
    IndexPort.decode (b := c :: b) (Fin.last (IndexPort.count b)) = Child.last c b := by
  apply (Function.LeftInverse.injective (IndexPort.decode_encode (b := c :: b)))
  exact (IndexPort.encode_decode (b := c :: b) (Fin.last (IndexPort.count b))).trans
    (IndexPort.encode_last c b).symm

theorem sumC_real (b : TreeN) (f : Child b → QStar) :
    rationalValue (sumC b f) = ∑ i : Fin (IndexPort.count b), rationalValue (f (IndexPort.decode i)) := by
  induction b with
  | nil =>
    rw [sumC_nil, rational_zero]
    change 0 = ∑ i : Fin 0, _
    rw [Fin.sum_univ_zero]
  | cons c b ih =>
    rw [sumC_cons, rational_add, ih]
    change _ = ∑ i : Fin (IndexPort.count b + 1), _
    rw [Fin.sum_univ_castSucc]
    congr 1
    exact congrArg (fun u => rationalValue (f u)) (decode_last c b).symm

theorem sumV_real (f : LV four → QStar) :
    rationalValue (sumV four f) = ∑ i : Fin 5, rationalValue (f (vertex i)) := by
  rw [sumV, rational_add, sumC_real, Fin.sum_univ_succ]
  rfl

def realOp (X : Op four) : Mat5 := fun i j => rationalValue (X (vertex i) (vertex j))

theorem realOp_injective : Function.Injective realOp := by
  intro X Y h
  funext u v
  apply rational_injective
  have he := congrFun (congrFun h (vertexIndex u)) (vertexIndex v)
  change rationalValue (X (vertex (vertexIndex u)) (vertex (vertexIndex v))) =
    rationalValue (Y (vertex (vertexIndex u)) (vertex (vertexIndex v))) at he
  rw [vertex_index, vertex_index] at he
  exact he

theorem realOp_mul (X Y : Op four) : realOp (opMul X Y) = realOp X * realOp Y := by
  ext i j
  change rationalValue (sumV four (fun x => X (vertex i) x * Y x (vertex j))) =
    (realOp X * realOp Y) i j
  rw [sumV_real, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact rational_mul _ _

theorem realOp_comm (X Y : Op four) : realOp (comm X Y) = ⁅realOp X, realOp Y⁆ := by
  change realOp (comm X Y) = realOp X * realOp Y - realOp Y * realOp X
  rw [← realOp_mul, ← realOp_mul]
  ext i j
  exact (rational_add _ _).trans (congrArg (fun z : ℝ => rationalValue (opMul X Y (vertex i) (vertex j)) + z) (rational_neg _))

theorem realOp_mem_iff (X : Op four) : realOp X ∈ Gauge5 ↔ b23aj2SkewGauge X := by
  rw [mem_Gauge5]
  constructor
  · intro ⟨hs, hr⟩
    constructor
    · intro u v
      apply rational_injective
      have hh := congrFun (congrFun hs (vertexIndex v)) (vertexIndex u)
      change rationalValue (X (vertex (vertexIndex u)) (vertex (vertexIndex v))) =
        -rationalValue (X (vertex (vertexIndex v)) (vertex (vertexIndex u))) at hh
      rw [vertex_index, vertex_index] at hh
      exact hh.trans (rational_neg _).symm
    · intro u
      apply rational_injective
      rw [sumV_real, rational_zero]
      have h := hr (vertexIndex u)
      change ∑ j : Fin 5, rationalValue (X (vertex (vertexIndex u)) (vertex j)) = 0 at h
      rw [vertex_index] at h
      exact h
  · intro ⟨hs, hr⟩
    constructor
    · ext i j
      change rationalValue (X (vertex j) (vertex i)) = -rationalValue (X (vertex i) (vertex j))
      rw [hs (vertex j) (vertex i), rational_neg]
    · intro i
      change (∑ j : Fin 5, rationalValue (X (vertex i) (vertex j))) = 0
      rw [← sumV_real, hr (vertex i), rational_zero]

theorem generated_real_gauge (X : Op four) :
    LieGen b23aj20LongFam X ↔ realOp X ∈ Gauge5 :=
  b23aj20_lieGen_iff_skewGauge X |>.trans (realOp_mem_iff X).symm

def nativeSo4 (X : Op four) (hX : b23aj2SkewGauge X) : So4 :=
  gaugeEquiv ⟨realOp X, (realOp_mem_iff X).mpr hX⟩

theorem nativeSo4_comm (X Y : Op four) (hX : b23aj2SkewGauge X) (hY : b23aj2SkewGauge Y) :
    nativeSo4 (comm X Y) (b23aj2_carrier_bracket hX hY) =
      ⁅nativeSo4 X hX, nativeSo4 Y hY⁆ := by
  unfold nativeSo4
  rw [← gaugeEquiv.map_lie]
  apply congrArg gaugeEquiv
  apply Subtype.ext
  exact realOp_comm X Y

theorem stage_reflection_square_real (B : Child four → Bool) :
    realOp (r160StageReflection B) * realOp (r160StageReflection B) =
      realOp (r160StageUnit B) := by
  rw [← realOp_mul, r160StageReflection_square]

theorem stage_unit_not_ambient (B : Child four → Bool) : realOp (r160StageUnit B) ≠ 1 := by
  intro h
  have hr (u : LV four) : sumV four (fun w => r160StageUnit B u w) = 𝟘 := by
    change sumV four (fun w => b23aaStageQCandidate B u w + respP B u w) = 𝟘
    rw [sumV_add, b23aj2_Q_rowZero B u, respP_row_sum B u, CSR.add_zero]
  have he := congrArg (fun A : Mat5 => ∑ j : Fin 5, A 0 j) h
  have h0 : ∑ j : Fin 5, realOp (r160StageUnit B) 0 j = 0 := by
    change (∑ j : Fin 5, rationalValue (r160StageUnit B (vertex 0) (vertex j))) = 0
    rw [← sumV_real, hr, rational_zero]
  rw [h0] at he
  have h1 : (∑ j : Fin 5, (1 : Mat5) 0 j) = 1 := by
    norm_num [Fin.sum_univ_succ, Matrix.one_apply]
  rw [h1] at he
  exact zero_ne_one he

theorem stage_unit_not_centered_of_absent (B : Child four → Bool) (a : Child four) (ha : B a = false) :
    realOp (r160StageUnit B) ≠ centered := by
  intro h
  let i := vertexIndex (LV.leaf a)
  have he := congrFun (congrFun h i) i
  change rationalValue (r160StageUnit B (vertex (vertexIndex (LV.leaf a)))
      (vertex (vertexIndex (LV.leaf a)))) = centered i i at he
  rw [vertex_index] at he
  have hn : r160StageUnit B (LV.leaf a) (LV.leaf a) = (𝟘 : QStar) := by
    change inv (card (K := QStar) four B + 𝟙) *
      (respR B (LV.leaf a) (LV.leaf a) + -respP B (LV.leaf a) (LV.leaf a)) +
      respP B (LV.leaf a) (LV.leaf a) = 𝟘
    simp only [respR_absent' ha, respP_absent' ha, CRing.neg_zero, CSR.add_zero, CSR.mul_zero]
  rw [hn, rational_zero] at he
  norm_num [centered, meanPart, Matrix.one_apply] at he

end

end CNNAComparison.SkewGauge5
