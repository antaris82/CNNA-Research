module

public import LocalStar.GlobalLocalOperators
public import LocalStar.ResponseCoherence

@[expose] public section

/-!
# Task 24 — A4, M11, M12 (§18–§20). Canonical finite responses inside the global algebra

The canonical free response `Λ_S = faceResp S hS` of a nonempty face `S` (Task 22/23) is a matrix on
the finite address list `S.verts`; its zero extension `respG S hS = matExt S.verts Λ_S` is a global
finite-support operator.

* **A** `respG` is a member of `GEnd b` (by construction, with explicit finite carrier `S.verts`).
* **B** `respG_fn`, `respG_entry` — on the retained coordinates it acts by the existing finite
  response; it vanishes off `S`.
* **C** `respG_reduce` — valid terminal Schur reductions recover the smaller canonical responses
  (from `Coherence.reduce_coherent`).
* **D** `respG_coherent`, `respG_overlap` — the Task 23 coherence and overlap diagrams hold verbatim
  for the zero-extended operators.

These responses are *not* obtained from one fixed global operator by a linear operation: the
reduction is Schur elimination, which is not additive (`Coherence.schurStep_not_additive_child`).
Consequently **no additive operator-level map** — in particular no compression `P_C (·) P_C` —
implements one Schur step on zero-extended operators (`schur_not_global_additive`,
`schur_ne_compress`).  The response family requires the finite carrier, the terminal selection
and the elimination procedure as additional data (RESULT D).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd SComplex Coherence

variable {b : TreeN}

theorem matExt_congr (S : List (Word (Child b))) {M N : Word (Child b) → Word (Child b) → QStar}
    (h : ∀ x y, InL x S → InL y S → M x y = N x y) : Eqv (matExt S M) (matExt S N) := fun f x => by
  rw [matExt_fn, matExt_fn]
  cases hx : memB x S with
  | false => rw [ind_false, zero_mul, zero_mul]
  | true =>
    exact congrArg (ind true * ·) (sumL_congr fun y hy => by rw [h x y ((memB_iff x S).mp hx) hy])

/-- **A.** The canonical response of a nonempty face as a global finite-support operator. -/
def respG (S : SimplicialFace b) (hS : FaceNonempty S) : GEnd b := matExt S.verts (faceResp S hS)

/-- **B.** Action on the retained coordinates is the finite response; zero off the face. -/
theorem respG_fn (S : SimplicialFace b) (hS : FaceNonempty S) (f : FinPot b) (x : Word (Child b)) :
    ((respG S hS).app f).fn x = ind (memB x S.verts) * sumL S.verts (fun y => faceResp S hS x y * f.fn y) :=
  rfl

/-- **B.** Entries on the retained coordinates are the entries of `Λ_S`. -/
theorem respG_entry (S : SimplicialFace b) (hS : FaceNonempty S) {x y : Word (Child b)}
    (hx : InL x S.verts) (hy : InL y S.verts) : ent (respG S hS) x y = faceResp S hS x y :=
  matExt_entry S.nodup _ hx hy

/-- **C.** The valid terminal Schur reduction of `Λ_S` to a nonempty subface `C`, zero-extended,
is the global response of `C`. -/
theorem respG_reduce {S C : SimplicialFace b} (hS : FaceNonempty S) (hC : FaceNonempty C)
    (hCS : FaceIncl C S) : Eqv (matExt C.verts (faceReduce S C (faceResp S hS))) (respG C hC) :=
  matExt_congr _ fun x y _ _ => faceResp_schur_canonical hS hC hCS x y

/-- **D.** Coherence of successive reductions in the global algebra (from `reduce_coherent`). -/
theorem respG_coherent {S C D : SimplicialFace b} (hS : FaceNonempty S) (hC : FaceNonempty C)
    (hD : FaceNonempty D) (hCS : FaceIncl C S) (hDC : FaceIncl D C) :
    Eqv (matExt D.verts (faceReduce C D (faceReduce S C (faceResp S hS))))
        (matExt D.verts (faceReduce S D (faceResp S hS))) ∧
      Eqv (matExt D.verts (faceReduce S D (faceResp S hS))) (respG D hD) :=
  ⟨matExt_congr _ fun x y _ _ => (reduce_coherent hS hC hD hCS hDC x y).1,
   matExt_congr _ fun x y _ _ => (reduce_coherent hS hC hD hCS hDC x y).2⟩

/-- **D.** The overlap diagram in the global algebra (from `overlap_diagram`). -/
theorem respG_overlap {S T : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    (hI : FaceNonempty (inter S T)) :
    Eqv (matExt (inter S T).verts (faceReduce S (inter S T)
          (faceReduce (union S T) S (faceResp (union S T) (union_nonempty hS)))))
        (matExt (inter S T).verts (faceReduce T (inter S T)
          (faceReduce (union S T) T (faceResp (union S T) (union_nonempty hS))))) ∧
      Eqv (matExt (inter S T).verts (faceReduce T (inter S T)
          (faceReduce (union S T) T (faceResp (union S T) (union_nonempty hS)))))
        (respG (inter S T) hI) :=
  ⟨matExt_congr _ fun x y _ _ => (overlap_diagram hS hT hI x y).1,
   matExt_congr _ fun x y _ _ =>
    (overlap_diagram hS hT hI x y).2.1.trans (overlap_diagram hS hT hI x y).2.2⟩

/-- **Schur elimination is not an additive operator-level map** (`b ≥ 1`): no map
`Φ : GEnd b → GEnd b` respecting operator equality and addition sends the zero extension of every
matrix `K` on `{root, [c]}` to the zero extension on `{[c]}` of its Schur reduction at the root. -/
theorem schur_not_global_additive (c : Child b) (Φ : GEnd b → GEnd b)
    (hcongr : ∀ A B, Eqv A B → Eqv (Φ A) (Φ B)) (hadd : ∀ A B, Eqv (Φ (add A B)) (add (Φ A) (Φ B)))
    (hschur : ∀ K : WOp b, Eqv (Φ (matExt [[], [c]] K)) (matExt [[c]] (schurStep K []))) : False := by
  have hnd : NodupL ([[c]] : List (Word (Child b))) := ⟨fun h => h, trivial⟩
  have hm : InL ([c] : Word (Child b)) [[c]] := Or.inl rfl
  have e1 : Eqv (matExt [[c]] (schurStep (addW onesW (unitAt [])) []))
      (add (matExt [[c]] (schurStep onesW [])) (matExt [[c]] (schurStep (unitAt []) []))) :=
    Eqv.trans (hschur _).symm (Eqv.trans (hcongr _ _ (matExt_add _ onesW (unitAt [])))
      (Eqv.trans (hadd _ _) (add_congr (hschur _) (hschur _))))
  have e2 := Eqv.trans e1 (matExt_add _ (schurStep onesW []) (schurStep (unitAt []) [])).symm
  have e3 := matExt_injective hnd e2 [c] [c] hm hm
  exact schurStep_not_additive_child c e3

/-- In particular compression `P_{[c]} (·) P_{[c]}` (a linear map) does not implement Schur
elimination of the root. -/
theorem schur_ne_compress (c : Child b) :
    ¬ ∀ K : WOp b, Eqv (compress [[c]] (matExt [[], [c]] K)) (matExt [[c]] (schurStep K [])) :=
  fun h => schur_not_global_additive c (compress [[c]])
    (fun _ _ hAB => comp_congr (Eqv.refl _) (comp_congr hAB (Eqv.refl _)))
    (fun A B => compress_add [[c]] A B) h

end GlobalOp

end LocalStar
end
