module

public import LocalStar.AbstractTerminalComplex

@[expose] public section

/-!
# Task 23 — Coherence of the canonical free-response family and algebraic tests of Schur reduction

Carrier: the ambient word carrier `Word (Child b)` for an arbitrary arity `b : TreeN`; operators
are the existing `FTree.WOp b = Word (Child b) → Word (Child b) → QStar`; faces are the existing
`SComplex.SimplicialFace b`; the canonical family is `S ↦ faceResp S hS` (Task 22); the connecting
operation is the existing valid terminal Schur reduction `schurSeq K (refList S C)` (a nonlinear
reduction, **not** principal restriction).

**Coherence (M3).**  `reduce_coherent`: for nonempty faces `D ⊆ C ⊆ S`,
`Reduce(C,D,Reduce(S,C,Λ_S)) = Reduce(S,D,Λ_S) = Λ_D` entrywise on the common ambient carrier;
`reduce_coherent_sched` is the same statement for arbitrary valid schedules, and
`schurSeq_append` / `reduce_stepwise_concat` identify the stepwise schedule with the concatenated
one.  `reduce_id` is the identity law of the canonical family.

**Overlap compatibility (M4).**  `overlap_diagram`: for nonempty faces `S, T` with nonempty
intersection, the diagram `Λ_{S∪T} → Λ_S → Λ_{S∩T}`, `Λ_{S∪T} → Λ_T → Λ_{S∩T}` commutes and both
paths equal the direct reduction and `Λ_{S∩T}`.  `faceResp_tree_indep` (any finite containing
subtree) and the existing `faceResp_enum_indep` (any enumeration) give independence of the
auxiliary choices.

**Algebraic tests of a single Schur step (§11).**  On the ambient carrier, with a nonzero pivot:
`schurStep_homogeneous` — degree-one homogeneity under nonzero scalars (PROVED);
`schurStep_not_additive` — for any two distinct addresses there are operators with nonzero pivots
(`𝟙`, `𝟙`, `𝟙 + 𝟙`) such that `Schur(A+B) ≠ Schur(A)+Schur(B)` (REFUTES additivity);
`schurStep_not_additive_child` instantiates it at the root and a child address for every `b`
with a child; `schurStep_id` — the ambient identity is not preserved (it becomes the zero-extended
identity of the retained carrier).  `schurStep_zero_scalar` shows that the zero scalar is not preserved in the pivot
sense (the zero operator has zero pivot), so homogeneity genuinely needs `s ≠ 𝟘`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace Coherence

open FTree Ground SComplex

variable {b : TreeN}

/-! ## The connecting operation -/

/-- The canonical valid terminal Schur reduction from face `S` to face `C` (eliminating the
members of `S` not in `C`, in the enumeration order of `S`). -/
def faceReduce (S C : SimplicialFace b) (K : WOp b) : WOp b := schurSeq K (refList S C)

theorem faceIncl_trans {D C S : SimplicialFace b} (hDC : FaceIncl D C) (hCS : FaceIncl C S) :
    FaceIncl D S := fun x h => hCS x (hDC x h)

theorem faceIncl_refl (S : SimplicialFace b) : FaceIncl S S := fun _ h => h

/-- **Identity law** of the canonical family: reducing a face response to the same face is the
identity (entrywise). -/
theorem reduce_id {S : SimplicialFace b} (hS : FaceNonempty S) (x y : Word (Child b)) :
    faceReduce S S (faceResp S hS) x y = faceResp S hS x y :=
  faceResp_schur_canonical hS hS (faceIncl_refl S) x y

/-- Successive Schur elimination along a concatenated schedule is stepwise elimination. -/
theorem schurSeq_append : ∀ (l₁ l₂ : List (Word (Child b))) (K : WOp b),
    schurSeq K (l₁ ++ l₂) = schurSeq (schurSeq K l₁) l₂
  | [], _, _ => rfl
  | v :: l₁, l₂, K => schurSeq_append l₁ l₂ (schurStep K v)

/-! ## M3: coherence under successive reductions -/

/-- **M3 (coherence, canonical schedules).**  For nonempty faces `D ⊆ C ⊆ S`:
`Reduce(C,D,Reduce(S,C,Λ_S)) = Reduce(S,D,Λ_S)` and `Reduce(S,D,Λ_S) = Λ_D`, entrywise on the
common ambient word carrier. -/
theorem reduce_coherent {S C D : SimplicialFace b} (hS : FaceNonempty S) (hC : FaceNonempty C)
    (hD : FaceNonempty D) (hCS : FaceIncl C S) (hDC : FaceIncl D C) (x y : Word (Child b)) :
    faceReduce C D (faceReduce S C (faceResp S hS)) x y = faceReduce S D (faceResp S hS) x y ∧
      faceReduce S D (faceResp S hS) x y = faceResp D hD x y := by
  have hdirect : faceReduce S D (faceResp S hS) x y = faceResp D hD x y :=
    faceResp_schur_canonical hS hD (faceIncl_trans hDC hCS) x y
  refine ⟨?_, hdirect⟩
  rw [hdirect]
  unfold faceReduce
  rw [schurSeq_congr (refList C D) (K' := faceResp C hC) (faceResp_schur_canonical hS hC hCS) x y]
  exact faceResp_schur_canonical hC hD hDC x y

/-- **M3 (coherence, arbitrary valid schedules).**  For nonempty faces `D ⊆ C ⊆ S` and any valid
duplicate-free schedules `l₁ : S ↘ C`, `l₂ : C ↘ D`, `l₃ : S ↘ D`, the stepwise reduction, the
direct reduction and `Λ_D` agree entrywise. -/
theorem reduce_coherent_sched {S C D : SimplicialFace b} (hS : FaceNonempty S)
    (hC : FaceNonempty C) (hD : FaceNonempty D) (hCS : FaceIncl C S) (hDC : FaceIncl D C)
    {l₁ l₂ l₃ : List (Word (Child b))} (h₁ : RefSchedule (toTerm S hS) (toTerm C hC) l₁)
    (h₂ : RefSchedule (toTerm C hC) (toTerm D hD) l₂)
    (h₃ : RefSchedule (toTerm S hS) (toTerm D hD) l₃) (x y : Word (Child b)) :
    schurSeq (schurSeq (faceResp S hS) l₁) l₂ x y = schurSeq (faceResp S hS) l₃ x y ∧
      schurSeq (faceResp S hS) l₃ x y = faceResp D hD x y := by
  have hdirect := faceResp_schur hS hD (faceIncl_trans hDC hCS) h₃ x y
  refine ⟨?_, hdirect⟩
  rw [hdirect, schurSeq_congr l₂ (K' := faceResp C hC) (faceResp_schur hS hC hCS h₁) x y]
  exact faceResp_schur hC hD hDC h₂ x y

/-- The stepwise canonical reduction is the reduction along the concatenated schedule
`refList S C ++ refList C D`, and it equals `Λ_D`. -/
theorem reduce_stepwise_concat {S C D : SimplicialFace b} (hS : FaceNonempty S)
    (hC : FaceNonempty C) (hD : FaceNonempty D) (hCS : FaceIncl C S) (hDC : FaceIncl D C)
    (x y : Word (Child b)) :
    schurSeq (faceResp S hS) (refList S C ++ refList C D) x y = faceResp D hD x y := by
  rw [schurSeq_append]
  exact (reduce_coherent hS hC hD hCS hDC x y).1.trans (reduce_coherent hS hC hD hCS hDC x y).2

/-! ## M4: compatibility across overlapping faces -/

theorem union_nonempty {S T : SimplicialFace b} (hS : FaceNonempty S) :
    FaceNonempty (union S T) :=
  match hS with | ⟨z, hz⟩ => ⟨z, mem_union.mpr (Or.inl hz)⟩

/-- **M4 (overlap diagram).**  Let `S, T` be nonempty faces whose intersection `S ∩ T` is
nonempty, and `U = S ∪ T`.  Then the two reduction paths `Λ_U → Λ_S → Λ_{S∩T}` and
`Λ_U → Λ_T → Λ_{S∩T}` agree, they agree with the direct reduction `Λ_U → Λ_{S∩T}`, and all equal
the canonical response `Λ_{S∩T}`, entrywise on the common ambient carrier. -/
theorem overlap_diagram {S T : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    (hI : FaceNonempty (inter S T)) (x y : Word (Child b)) :
    faceReduce S (inter S T) (faceReduce (union S T) S (faceResp (union S T) (union_nonempty hS))) x y =
        faceReduce T (inter S T) (faceReduce (union S T) T (faceResp (union S T) (union_nonempty hS))) x y ∧
      faceReduce T (inter S T) (faceReduce (union S T) T (faceResp (union S T) (union_nonempty hS))) x y =
        faceReduce (union S T) (inter S T) (faceResp (union S T) (union_nonempty hS)) x y ∧
      faceReduce (union S T) (inter S T) (faceResp (union S T) (union_nonempty hS)) x y =
        faceResp (inter S T) hI x y := by
  have hU := union_nonempty (T := T) hS
  have pS := reduce_coherent hU hS hI (union_incl_left S T) (inter_incl_left S T) x y
  have pT := reduce_coherent hU hT hI (union_incl_right S T) (inter_incl_right S T) x y
  exact ⟨pS.1.trans pT.1.symm, pT.1, pT.2⟩

/-- **M4 (general overlap, any common nonempty subface).**  If `C` is a nonempty subface of both
`S` and `T`, every face `U` containing both reduces to `Λ_C` along either path. -/
theorem overlap_general {S T U C : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    (hU : FaceNonempty U) (hC : FaceNonempty C) (hSU : FaceIncl S U) (hTU : FaceIncl T U)
    (hCS : FaceIncl C S) (hCT : FaceIncl C T) (x y : Word (Child b)) :
    faceReduce S C (faceReduce U S (faceResp U hU)) x y =
        faceReduce T C (faceReduce U T (faceResp U hU)) x y ∧
      faceReduce T C (faceReduce U T (faceResp U hU)) x y = faceResp C hC x y := by
  have pS := reduce_coherent hU hS hC hSU hCS x y
  have pT := reduce_coherent hU hT hC hTU hCT x y
  exact ⟨pS.1.trans pT.1.symm, pT.1.trans pT.2⟩

/-- **Independence of the containing subtree**: the DtN response of *any* finite addressed
subtree containing the face equals the canonical face response. -/
theorem faceResp_tree_indep {S : SimplicialFace b} (hS : FaceNonempty S) (T : FTree b)
    (hT : ∀ x, InL x S.verts → InL x T.verts) (x y : Word (Child b)) :
    FTree.dtnMat T (toTerm S hS).memB x y = faceResp S hS x y :=
  dtnMat_eq_freeResp (toTerm S hS) hT x y

/-! ## Algebraic tests of a single Schur step -/

/-- Pointwise sum and scalar multiple of ambient operators. -/
def addW (A B : WOp b) : WOp b := fun x y => A x y + B x y

def smulW (s : QStar) (A : WOp b) : WOp b := fun x y => s * A x y

/-- **Degree-one homogeneity** (PROVED): for a nonzero scalar `s` and a nonzero pivot,
`Schur(s·K) = s·Schur(K)` entrywise. -/
theorem schurStep_homogeneous {s : QStar} (hs : s ≠ 𝟘) (K : WOp b) {v : Word (Child b)}
    (hp : K v v ≠ 𝟘) (x y : Word (Child b)) :
    schurStep (smulW s K) v x y = s * schurStep K v x y := by
  unfold schurStep smulW
  rw [inv_mul_distrib hs hp, left_distrib, mul_neg]
  have e : s * K x v * (s * K v y) * (inv s * inv (K v v)) =
      s * (K x v * K v y * inv (K v v)) := by
    rw [mul_mul_mul_comm s (K x v) s (K v y), mul_mul_mul_comm (s * s) (K x v * K v y),
      mul_assoc s s, mul_inv_self hs, mul_one]
  rw [e]

/-- The zero scalar destroys the pivot: `0·K` has zero pivot, so homogeneity is a statement
about nonzero scalars only. -/
theorem schurStep_zero_scalar (K : WOp b) (v : Word (Child b)) : smulW 𝟘 K v v = 𝟘 :=
  zero_mul (K v v)

/-- The operator with a single entry `𝟙` at `(v, v)`. -/
def unitAt (v : Word (Child b)) : WOp b :=
  fun x y => if x = v then (if y = v then 𝟙 else 𝟘) else 𝟘

/-- The all-ones operator. -/
def onesW : WOp b := fun _ _ => 𝟙

theorem unitAt_vv (v : Word (Child b)) : unitAt v v v = 𝟙 := by
  unfold unitAt
  rw [ite_eq_left rfl, ite_eq_left rfl]

theorem unitAt_left {v x : Word (Child b)} (h : x ≠ v) (y : Word (Child b)) : unitAt v x y = 𝟘 := by
  unfold unitAt
  rw [ite_eq_right h]

theorem unitAt_right {v y : Word (Child b)} (h : y ≠ v) (x : Word (Child b)) : unitAt v x y = 𝟘 := by
  unfold unitAt
  match decEq x v with
  | isTrue e => rw [ite_eq_left e, ite_eq_right h]
  | isFalse ne => rw [ite_eq_right ne]

theorem inv_two_ne_one : inv (𝟙 + 𝟙 : QStar) ≠ 𝟙 := fun e => by
  have h := mul_inv_self (two_ne_zero' (K := QStar))
  rw [e, mul_one] at h
  have h2 : (𝟙 : QStar) + 𝟙 + -𝟙 = 𝟙 + -𝟙 := by rw [h]
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact one_ne_zero' h2

/-- **Schur reduction is not additive** (REFUTED additivity; optional target of §11/§23).
For any two distinct addresses `x ≠ v` of the ambient carrier, the all-ones operator `A` and the
unit operator `B = e_v e_vᵀ` have nonzero pivots at `v` (`𝟙`, `𝟙`, and `𝟙 + 𝟙` for `A + B`), but
`Schur_v(A + B)(x,x) = 𝟙 − 1/2` while `Schur_v(A)(x,x) + Schur_v(B)(x,x) = 𝟘`. -/
theorem schurStep_not_additive {v x : Word (Child b)} (hxv : x ≠ v) :
    onesW v v ≠ 𝟘 ∧ unitAt v v v ≠ 𝟘 ∧ addW onesW (unitAt v) v v ≠ 𝟘 ∧
      schurStep (addW onesW (unitAt v)) v x x ≠
        schurStep onesW v x x + schurStep (unitAt v) v x x := by
  have hvv : addW onesW (unitAt v) v v = 𝟙 + 𝟙 := by
    unfold addW onesW
    rw [unitAt_vv]
  refine ⟨one_ne_zero', by rw [unitAt_vv]; exact one_ne_zero', by rw [hvv]; exact two_ne_zero', ?_⟩
  unfold schurStep
  rw [hvv]
  unfold addW onesW
  have hinv1 : inv (𝟙 : QStar) = 𝟙 := by
    have h := mul_inv_self (one_ne_zero' (K := QStar))
    rw [one_mul] at h
    exact h
  rw [unitAt_left hxv, unitAt_left hxv, unitAt_right hxv, unitAt_vv, add_zero, one_mul, one_mul,
    hinv1, one_mul, add_neg_cancel, zero_add, zero_mul, zero_mul, neg_zero, add_zero]
  intro e
  have e' := add_eq_zero_iff_eq_neg e
  rw [neg_neg] at e'
  exact inv_two_ne_one e'.symm

/-- Instance at the root and a child address: for every arity with a child `c`, Schur
reduction at the root is not additive. -/
theorem schurStep_not_additive_child (c : Child b) :
    schurStep (addW onesW (unitAt Word.root)) Word.root [c] [c] ≠
      schurStep onesW Word.root [c] [c] + schurStep (unitAt Word.root) Word.root [c] [c] :=
  (schurStep_not_additive (v := Word.root) (x := [c]) (fun e => nomatch (show ([c] : List (Child b)) = [] from e))).2.2.2

/-- The identity operator of the ambient carrier. -/
def idW : WOp b := fun x y => if x = y then 𝟙 else 𝟘

/-- **Identity is not preserved on the ambient carrier**: one Schur step of the identity at `v`
(pivot `𝟙`) zeroes the `(v, v)` entry and leaves every row other than `v` unchanged, i.e. it
gives the identity of the *retained* carrier, zero-extended — not the ambient identity. -/
theorem schurStep_id (v : Word (Child b)) :
    schurStep idW v v v = 𝟘 ∧ idW v v = 𝟙 ∧
      ∀ x y, x ≠ v → schurStep idW v x y = idW x y := by
  have hvv : idW v v = 𝟙 := by
    unfold idW
    rw [ite_eq_left rfl]
  refine ⟨?_, hvv, fun x y hx => ?_⟩
  · unfold schurStep
    rw [hvv, one_mul, mul_inv_self one_ne_zero', add_neg_cancel]
  · unfold schurStep
    have hxv : idW x v = 𝟘 := by
      unfold idW
      rw [ite_eq_right hx]
    rw [hxv, zero_mul, zero_mul, neg_zero, add_zero]

end Coherence

end LocalStar
end
