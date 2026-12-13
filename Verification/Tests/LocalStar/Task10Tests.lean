module

public import LocalStar.ComplexStructure
public import LocalStar.DepthBoundary
public import LocalStar.Geometry
public import LocalStar.ResponseAtlas
public import LocalStar.FiniteTreeCertificatesAndExamples

@[expose] public section

/-!
# Task 10 — regression instances at `b = 1, 2, 4`

All instances are kernel-checked specializations of the general theorems (or kernel evaluations
of decidable Boolean data); they supplement and do not replace the general theorems.

* `b = 2` / `b = 4`: the mandatory two-child construction example — the entry
  `[R_{i,j}, R_i](j, i) = 1`, its sign reversal `−1`, and `[P_{i,j}, P_i] = 0`;
  the invariant-plane complex structure of `[R_{i,j}, R_i]` at `b = 2`.
* `b = 1`: all center-retaining responses commute (only one child), and the two-star
  exceptional commuting pair `C₁₂ = 0`.
* `b = 4`: the class table rows `1,4,6,4,1` / `0,4,6,4,1`, measured resistances
  `R(i,r) = 1`, `R(i,j) = 2` (center retained) and `R(i,j) = 2` (center eliminated).
* `b = 4` depth boundaries at depths one, two and three, inside one concrete finite subtree:
  resistances `2` (siblings), `4`, `6` according to the depth of the lowest common ancestor.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task10Tests

open LocalStar LocalStar.FTree LocalStar.Tests LocalStar.FiniteTreeCertificatesAndExamples

/-! ## The mandatory two-child example -/

theorem c2_ne' : c2a ≠ c2b := fun e => c2_ne e.symm
theorem c4_ne' : c4a ≠ c4b := fun e => c4_ne e.symm

theorem b2_RR_entry :
    comm (respR (pairSel c2a c2b)) (respR (single c2a)) (LV.leaf c2b) (LV.leaf c2a) = 𝟙 :=
  mandatory_RR_entry c2_ne'

theorem b2_RR_entry_rev :
    comm (respR (single c2a)) (respR (pairSel c2a c2b)) (LV.leaf c2b) (LV.leaf c2a) = -𝟙 :=
  mandatory_RR_entry_rev c2_ne'

theorem b2_PP_zero : IsZeroOp (comm (respP (pairSel c2a c2b)) (respP (single c2a))) :=
  mandatory_PP_zero c2a c2b

theorem b2_complex_plane (x : CV TreeN.two) (l : Child TreeN.two) :
    cact (comp (comm (respR (pairSel c2a c2b)) (respR (single c2a))))
      (cact (comp (comm (respR (pairSel c2a c2b)) (respR (single c2a)))) x) l = -x l :=
  mandatory_complex_b2 c2_ne' x l

theorem b4_RR_entry :
    comm (respR (pairSel c4a c4b)) (respR (single c4a)) (LV.leaf c4b) (LV.leaf c4a) = 𝟙 :=
  mandatory_RR_entry c4_ne'

theorem b4_RR_entry_rev :
    comm (respR (single c4a)) (respR (pairSel c4a c4b)) (LV.leaf c4b) (LV.leaf c4a) = -𝟙 :=
  mandatory_RR_entry_rev c4_ne'

theorem b4_PP_zero : IsZeroOp (comm (respP (pairSel c4a c4b)) (respP (single c4a))) :=
  mandatory_PP_zero c4a c4b

/-! ## `b = 1` -/

/-- At `b = 1` every pair of center-retaining responses commutes. -/
theorem b1_RR_commute (A A' : Child TreeN.one → Bool) : IsZeroOp (comm (respR A) (respR A')) := by
  refine (commRR_zero_iff_class A A').mpr ?_
  cases hA : A c1 with
  | false => exact Or.inl (fun i => by rw [show i = c1 from Child.one_unique i]; exact hA)
  | true =>
    cases hA' : A' c1 with
    | false => exact Or.inr (Or.inl (fun i => by rw [show i = c1 from Child.one_unique i]; exact hA'))
    | true =>
      exact Or.inr (Or.inr (funext fun i => by rw [show i = c1 from Child.one_unique i, hA, hA']))

theorem b1_C12_zero : UIsZero (C12 c1) := C12_zero_one c1

/-! ## `b = 4`: class table and measured resistances -/

theorem b4_class_retained :
    [classCount true TreeN.zero, classCount true TreeN.one, classCount true TreeN.two,
      classCount true three, classCount true four] = [TreeN.one, four, six, four, TreeN.one] :=
  class_table_retained

theorem b4_class_eliminated :
    [classCount false TreeN.zero, classCount false TreeN.one, classCount false TreeN.two,
      classCount false three, classCount false four] = [TreeN.zero, four, six, four, TreeN.one] :=
  class_table_eliminated

theorem b4_R_leaf_center : MeasuredR (respR (fun _ : Child four => true)) (LV.leaf c4a) LV.center 𝟙 :=
  measured_R_leaf_center rfl

theorem b4_R_leaf_leaf :
    MeasuredR (respR (fun _ : Child four => true)) (LV.leaf c4a) (LV.leaf c4b) (𝟙 + 𝟙) :=
  measured_R_leaf_leaf rfl rfl c4_ne'

theorem b4_P_leaf_leaf :
    MeasuredR (respP (fun _ : Child four => true)) (LV.leaf c4a) (LV.leaf c4b) (𝟙 + 𝟙) :=
  measured_P_leaf_leaf rfl rfl c4_ne'

/-! ## `b = 4`: depth boundaries at depths one, two and three -/

/-- A concrete finite subtree of the `4`-ary tree containing vertices of depths `1, 2, 3` with
lowest common ancestors at every smaller depth. -/
def depthT : FTree four := ofCheck []
  [[], [c4a], [c4b], [c4a, c4a], [c4b, c4a], [c4a, c4b],
    [c4a, c4a, c4a], [c4b, c4a, c4a], [c4a, c4b, c4a], [c4a, c4a, c4b]] rfl

/-- Depth one, siblings: `R = 2 (1 − 0) = 2`. -/
theorem depth1_siblings : effR depthT [c4a] [c4b] = 𝟙 + 𝟙 :=
  (effR_lca depthT (a := [c4a]) (a' := [c4b]) (m := []) ((memB_iff _ _).mp rfl) ((memB_iff _ _).mp rfl)
    (fun e => c4_ne' (List.cons.inj e).1) (diverge_last (p := []) (p' := []) c4_ne')).trans
    (by show (𝟙 + 𝟘) + (𝟙 + 𝟘) = (𝟙 : QStar) + 𝟙; rw [add_zero])

/-- Depth two, common parent: `R = 2 (2 − 1) = 2`. -/
theorem depth2_lca1 : effR depthT [c4a, c4a] [c4b, c4a] = 𝟙 + 𝟙 :=
  (effR_lca depthT (a := [c4a]) (a' := [c4b]) (m := [c4a]) ((memB_iff _ _).mp rfl)
    ((memB_iff _ _).mp rfl) (fun e => c4_ne' (List.cons.inj e).1)
    (diverge_last (p := []) (p' := []) c4_ne')).trans
    (by show (𝟙 + 𝟘) + (𝟙 + 𝟘) = (𝟙 : QStar) + 𝟙; rw [add_zero])

/-- Depth two, common ancestor the root: `R = 2 (2 − 0) = 4`. -/
theorem depth2_lca0 : effR depthT [c4a, c4a] [c4a, c4b] = (𝟙 + 𝟙) + (𝟙 + 𝟙) :=
  (effR_lca depthT (a := [c4a, c4a]) (a' := [c4a, c4b]) (m := []) ((memB_iff _ _).mp rfl)
    ((memB_iff _ _).mp rfl) (fun e => c4_ne' (List.cons.inj (List.cons.inj e).2).1)
    (diverge_last (p := [c4a]) (p' := [c4a]) c4_ne')).trans
    (by show (𝟙 + (𝟙 + 𝟘)) + (𝟙 + (𝟙 + 𝟘)) = ((𝟙 : QStar) + 𝟙) + (𝟙 + 𝟙); rw [add_zero])

/-- Depth three, common parent: `R = 2 (3 − 2) = 2`. -/
theorem depth3_lca2 : effR depthT [c4a, c4a, c4a] [c4b, c4a, c4a] = 𝟙 + 𝟙 :=
  (effR_lca depthT (a := [c4a]) (a' := [c4b]) (m := [c4a, c4a]) ((memB_iff _ _).mp rfl)
    ((memB_iff _ _).mp rfl) (fun e => c4_ne' (List.cons.inj e).1)
    (diverge_last (p := []) (p' := []) c4_ne')).trans
    (by show (𝟙 + 𝟘) + (𝟙 + 𝟘) = (𝟙 : QStar) + 𝟙; rw [add_zero])

/-- Depth three, common ancestor at depth one: `R = 2 (3 − 1) = 4`. -/
theorem depth3_lca1 : effR depthT [c4a, c4a, c4a] [c4a, c4b, c4a] = (𝟙 + 𝟙) + (𝟙 + 𝟙) :=
  (effR_lca depthT (a := [c4a, c4a]) (a' := [c4a, c4b]) (m := [c4a]) ((memB_iff _ _).mp rfl)
    ((memB_iff _ _).mp rfl) (fun e => c4_ne' (List.cons.inj (List.cons.inj e).2).1)
    (diverge_last (p := [c4a]) (p' := [c4a]) c4_ne')).trans
    (by show (𝟙 + (𝟙 + 𝟘)) + (𝟙 + (𝟙 + 𝟘)) = ((𝟙 : QStar) + 𝟙) + (𝟙 + 𝟙); rw [add_zero])

/-- Depth three, common ancestor the root: `R = 2 (3 − 0) = 6`. -/
theorem depth3_lca0 :
    effR depthT [c4a, c4a, c4a] [c4a, c4a, c4b] = (𝟙 + 𝟙 + 𝟙) + (𝟙 + 𝟙 + 𝟙) :=
  (effR_lca depthT (a := [c4a, c4a, c4a]) (a' := [c4a, c4a, c4b]) (m := []) ((memB_iff _ _).mp rfl)
    ((memB_iff _ _).mp rfl)
    (fun e => c4_ne' (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1)
    (diverge_last (p := [c4a, c4a]) (p' := [c4a, c4a]) c4_ne')).trans
    (by
      show (𝟙 + (𝟙 + (𝟙 + 𝟘))) + (𝟙 + (𝟙 + (𝟙 + 𝟘))) = ((𝟙 : QStar) + 𝟙 + 𝟙) + (𝟙 + 𝟙 + 𝟙)
      rw [add_zero, ← add_assoc 𝟙 𝟙 𝟙])

end LocalStar.Task10Tests
end
