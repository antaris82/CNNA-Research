module

public import LocalStar.Census
public import LocalStar.TwoStarComm

@[expose] public section

/-!
# Nontriviality and edge-case tests (Lean-checked)

Concrete instances at arities `b = 1, 2, 4`, root and nonroot centers, zero / one / multiple
retained ports, grounded and ungrounded operators, the `b = 4` counts `31 / 27` and
`490 / 471`, the pivots `1/4` (isolated four-star) versus `1/5` (shared vertex of two adjacent
four-stars), and the exceptional commuting pair `C₁₂ = 0` at `b = 1`.

Every statement here is a theorem checked by the Lean kernel; nothing is a printout.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar.Tests

open LocalStar

/-! ## Concrete arities and children -/

theorem lt01 : TreeN.PathLT TreeN.zero TreeN.one := TreeN.zero_lt_succ TreeN.zero
theorem lt12 : TreeN.PathLT TreeN.one TreeN.two := TreeN.lt_succ_self TreeN.one
theorem lt02 : TreeN.PathLT TreeN.zero TreeN.two := TreeN.zero_lt_succ TreeN.one
theorem lt04 : TreeN.PathLT TreeN.zero four := TreeN.zero_lt_succ three
theorem lt14 : TreeN.PathLT TreeN.one four :=
  TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ TreeN.two)

/-- The unique child at `b = 1`. -/
def c1 : Child TreeN.one := Child.first lt01
/-- Two distinct children at `b = 2`. -/
def c2a : Child TreeN.two := Child.first lt02
def c2b : Child TreeN.two := Child.second lt12
/-- Two distinct children at `b = 4`. -/
def c4a : Child four := Child.first lt04
def c4b : Child four := Child.second lt14

theorem c2_ne : c2b ≠ c2a := fun e => Child.first_ne_second lt02 lt12 e.symm
theorem c4_ne : c4b ≠ c4a := fun e => Child.first_ne_second lt04 lt14 e.symm

/-- A nonroot center at `b = 4`. -/
def v4 : Word (Child four) := [c4a]

/-! ## A. Embedding: root / nonroot centers, arity one -/

theorem test_root_star_b2 : InStar (Word.root : Word (Child TreeN.two)) [c2b] :=
  (inStar_iff_embed _ _).mpr ⟨LV.leaf c2b, rfl⟩

theorem test_nonroot_overlap_b4 (u : Word (Child four)) :
    (InStar v4 u ∧ InStar (c4b :: v4) u) ↔ u = c4b :: v4 := adjacent_overlap v4 c4b u

theorem test_incoming_not_owned_b4 : ¬ StarEdge (c4b :: v4) (Word.edgeTo v4 c4b) :=
  incoming_not_starEdge v4 c4b

theorem test_arity_one (x : LV TreeN.one) : x = LV.center ∨ x = LV.leaf c1 := arity_one_vertices x

/-! ## A. Resistances and Gram matrices -/

theorem test_R_center_leaf_b1 : resistance (LV.leaf c1) LV.center = 𝟙 := resistance_center_leaf c1
theorem test_R_leaf_leaf_b2 : resistance (LV.leaf c2a) (LV.leaf c2b) = 𝟙 + 𝟙 :=
  resistance_leaf_leaf (fun e => c2_ne e.symm)
theorem test_R_self_b4 : resistance (LV.leaf c4a) (LV.leaf c4a) = 𝟘 := resistance_self _
theorem test_gramRes_b4 : gramRes c4a c4b = 𝟘 := by
  rw [gramRes_eq_delta, delta_ne 𝟙 (fun e => c4_ne e.symm)]
theorem test_gramCoord_b4 : gramCoord c4a c4a = 𝟙 + 𝟙 := by
  rw [gramCoord_eq, delta_self]

/-! ## A. Grounded versus ungrounded energy -/

/-- Ungrounded (b = 2): the constant potential has zero energy. -/
theorem test_ungrounded_b2 : energy (b := TreeN.two) (fun _ => 𝟙) = 𝟘 := ungauged_not_definite.1

/-- Grounded (b = 1): a nonzero potential with `U_r = 0` has positive energy. -/
theorem test_grounded_b1 :
    𝟘 < energy (b := TreeN.one) (fun x => match x with | LV.center => 𝟘 | LV.leaf _ => 𝟙) :=
  grounded_energy_pos _ rfl ⟨LV.leaf c1, one_ne_zero'⟩

/-! ## B/C. Zero, one and multiple retained ports -/

/-- Zero retained children, center retained: `R_∅ = 0`. -/
theorem test_R_empty_b4 : IsZeroOp (respR (b := four) (fun _ => false)) :=
  respR_empty _ (fun _ => rfl)

/-- One retained child, center eliminated: `P_{c} = 0`. -/
theorem test_P_singleton_b2 :
    IsZeroOp (respP (b := TreeN.two) (fun i => match Child.decEq i c2a with
      | isTrue _ => true | isFalse _ => false)) := by
  apply respP_singleton
  rfl

/-- All four children retained, center eliminated: pair conductance `1/4`. -/
theorem test_P_all_b4 : respP (b := four) (fun _ => true) (LV.leaf c4a) (LV.leaf c4b) =
    -inv (natCast four) :=
  respP_offdiag _ rfl rfl (fun e => c4_ne e.symm)

/-- Center retained with one child (b = 1): `R_{c}` is the single edge Laplacian. -/
theorem test_R_one_b1 : respR (b := TreeN.one) (fun _ => true) LV.center (LV.leaf c1) = -𝟙 := rfl

/-! ## C. The `b = 4` endpoints -/

theorem test_31 : countL (configs four) = n31 := configs_count_four
theorem test_27 : countL (reps four) = n27 := reps_count_four
theorem test_961 : countL (prodL (configs four) (configs four)) = n961 := pairs_count_four
theorem test_490 : countP nonzeroCommB (prodL (configs four) (configs four)) = n490 :=
  census_nonzero_four
theorem test_471 : countP (fun p => !nonzeroCommB p) (prodL (configs four) (configs four)) = n471 :=
  census_zero_four

/-! ## D. Two adjacent stars -/

/-- Root center (b = 2): the overlap of the stars at `[]` and `[c2a]` is exactly `[c2a]`. -/
theorem test_union_overlap_root_b2 (z : UV TreeN.two) :
    (InStar Word.root (uembed Word.root c2a z) ∧ InStar [c2a] (uembed Word.root c2a z)) ↔
      z = shared c2a := union_overlap Word.root c2a z

/-- Nonroot center (b = 4): the union edge list has no repetitions. -/
theorem test_union_nodup_b4 : ListOps.NodupL (unionEdges v4 c4b) := unionEdges_nodup v4 c4b

/-- Pivot at the shared vertex for `b = 4` is `5`. -/
theorem test_pivot_b4 : pivot c4a = natCast five := pivot_eq c4a

/-- Shared-vertex elimination for `b = 4`: induced clique `K₅` with conductance `1/5`. -/
theorem test_clique_b4 : K2 c4a UV.left (UV.right c4b) = -inv (natCast five) :=
  clique_conductance c4a UV.left (UV.right c4b) trivial trivial (fun e => nomatch e)

theorem test_clique_rr_b4 : K2 c4a (UV.right c4a) (UV.right c4b) = -inv (natCast five) :=
  clique_conductance c4a _ _ trivial trivial (fun e => c4_ne (by injection e with h; exact h.symm))

/-- Isolated four-star center elimination: conductance `1/4`. -/
theorem test_isolated_b4 :
    pivotElim lapMat LV.center (LV.leaf c4a) (LV.leaf c4b) = -inv (natCast (K := QStar) four) :=
  isolated_clique (fun e => c4_ne e.symm)

/-- `1/5 ≠ 1/4`. -/
theorem test_pivots_differ_b4 : inv (natCast (K := QStar) five) ≠ inv (natCast four) :=
  pivot_conductances_differ (natCast_succ_ne_zero three)

/-- `b = 1`: `C₁₀ ≠ 0`, `C₂₀ ≠ 0`, and the exceptional `C₁₂ = 0`. -/
theorem test_growth_b1 : (∃ x y, C10 c1 x y ≠ 𝟘) ∧ (∃ x y, C20 c1 x y ≠ 𝟘) ∧ UIsZero (C12 c1) :=
  growth_comm_one c1

/-- `b = 2`: all three commutators nonzero. -/
theorem test_growth_b2 :
    (∃ x y, C10 c2a x y ≠ 𝟘) ∧ (∃ x y, C20 c2a x y ≠ 𝟘) ∧ (∃ x y, C12 c2a x y ≠ 𝟘) :=
  growth_comm_ge_two c2a lt12

/-- `b = 4`: all three commutators nonzero. -/
theorem test_growth_b4 :
    (∃ x y, C10 c4a x y ≠ 𝟘) ∧ (∃ x y, C20 c4a x y ≠ 𝟘) ∧ (∃ x y, C12 c4a x y ≠ 𝟘) :=
  growth_comm_ge_two c4a lt14

/-- Explicit `b = 2` entry: `C₁₂(c::c::v, e::v) = −1/3`. -/
theorem test_C12_entry_b2 :
    C12 c2a (UV.right c2a) (UV.mid c2b) = -inv (natCast (K := QStar) (TreeN.succ TreeN.two)) :=
  C12_entry c2_ne

/-- Explicit `b = 4` entry: `C₂₀(c::c::v, v) = −(1/5)·4`. -/
theorem test_C20_entry_b4 :
    C20 c4a (UV.right c4a) UV.left = -(inv (natCast five) * natCast four) := C20_entry c4a

end LocalStar.Tests
end
