module

public import LocalStar.TwoStarFreeResp

@[expose] public section

/-!
# Task 22 — the full abstract simplicial complex of finite terminal faces

For an arbitrary arity `b : TreeN` the ambient vertex carrier is `Word (Child b)`.

**Faces (S1–S9, M1–M5).**  A `SimplicialFace b` is a duplicate-free finite list of word addresses
(an *enumeration*); the empty list is admitted.  Faces are compared **extensionally**: `FaceEq S T`
(same members) and `FaceIncl S T` (membership inclusion) depend only on membership, never on the
enumeration order.  `IsFaceSet P` says that the predicate `P` on addresses is the member predicate of
some face; `isFaceSet_iff_finite` identifies the faces **exactly** with the finite subsets of
`Word (Child b)` (a predicate enumerated by some finite list).  So the complex is the *full* abstract
simplicial complex on the addressed vertices: closure under subsets (`subFace`, decidable
predicates), unions (`union`) and intersections (`inter`), with `inter`/`union` the greatest lower /
least upper bounds for `FaceIncl`.

**Terminals (S10, S11, M6).**  `toTerm` turns a nonempty face into the existing
`Ground.Terminals` record (same list); `ofTerm` is the converse; they are mutually inverse on the
nose.  The empty face is a face but not an electrical terminal family (`Terminals` requires
nonemptiness and is left unchanged).

**Responses (§5).**  `faceResp S h := freeResp (toTerm S h)` (the canonical free DtN response).  It
lives on the ambient word carrier, so the explicit index relabelling between two enumerations of the
same face is the identity on addresses, and `freeResp_enum_indep` / `faceResp_enum_indep` prove
equality entrywise.  `faceResp_schur` is the valid Schur reduction (existing `freeResp_refine`) of a
face response to a nonempty subface; `refSchedule_exists` constructs a valid schedule.

**Resistance geometry (G1–G6, M7).**  Small bridges to `globalR`, `gramG`, `termR`, `termGram`,
`recover_resistance`, `gramG_change_ref`.

**Edge-coordinate realization (R1–R7).**  `xcoord u` is the existing root-path indicator `ecoord u`
packaged as a finitely supported potential (`Energy.FinPot`, support witness `sufs u`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace SComplex

open FTree Ground

variable {b : TreeN}

/-! ## Canonical free responses of nonempty faces -/

/-- **Enumeration independence of the free response**: two terminal families with the same members
have the same free DtN response, entrywise on the ambient word carrier (the index relabelling
between the two enumerations is the identity on addresses). -/
theorem freeResp_enum_indep {B B' : Terminals b} (h : ∀ x, InL x B.list ↔ InL x B'.list)
    (x y : Word (Child b)) : freeResp B x y = freeResp B' x y := by
  rw [← dtnMat_eq_freeResp B' (T := hull B) (fun z hz => hull_contains B ((h z).mpr hz))]
  show FTree.dtnMat (hull B) B.memB x y = _
  exact dtnMat_congr_B (hull B) (bnonempty_terminals B (fun z hz => hull_contains B hz))
    (fun z _ => memB_congr h z) x y

/-- The canonical free response of a nonempty face. -/
def faceResp (S : SimplicialFace b) (h : FaceNonempty S) (x y : Word (Child b)) : QStar :=
  freeResp (toTerm S h) x y

/-- **The face response does not depend on the enumeration** of the face. -/
theorem faceResp_enum_indep {S T : SimplicialFace b} (hST : FaceEq S T) (hS : FaceNonempty S)
    (hT : FaceNonempty T) (x y : Word (Child b)) : faceResp S hS x y = faceResp T hT x y :=
  freeResp_enum_indep (B := toTerm S hS) (B' := toTerm T hT) hST x y

/-- The canonical schedule eliminating `S ∖ C`: the members of `S` not in `C`, in the order of
the enumeration of `S`. -/
def refList (S C : SimplicialFace b) : List (Word (Child b)) :=
  filterL (fun x => !memB x C.verts) S.verts

theorem refSchedule_exists (S C : SimplicialFace b) (hS : FaceNonempty S) (hC : FaceNonempty C) :
    RefSchedule (toTerm S hS) (toTerm C hC) (refList S C) := by
  refine ⟨nodup_filterL _ S.nodup, fun x => ?_⟩
  refine Iff.trans (inL_filterL_iff _ x S.verts) ⟨fun h => ⟨h.1, fun hc => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have e := h.2
    rw [memB_true (l := C.verts) hc] at e
    exact nomatch e
  · show (!memB x C.verts) = true
    rw [memB_false (l := C.verts) h.2]
    rfl

/-- **Valid Schur reduction of face responses**: for a nonempty subface `C ⊆ S`, Schur-eliminating
`S ∖ C` (any valid duplicate-free schedule) from the free response of `S` gives the free response
of `C` (existing `freeResp_refine`; this is **not** principal restriction). -/
theorem faceResp_schur {S C : SimplicialFace b} (hS : FaceNonempty S) (hC : FaceNonempty C)
    (hCS : FaceIncl C S) {l : List (Word (Child b))} (hl : RefSchedule (toTerm S hS) (toTerm C hC) l)
    (x y : Word (Child b)) : schurSeq (faceResp S hS) l x y = faceResp C hC x y :=
  freeResp_refine (C := toTerm C hC) (B := toTerm S hS) hCS hl x y

/-- The same with the canonical schedule `refList S C`. -/
theorem faceResp_schur_canonical {S C : SimplicialFace b} (hS : FaceNonempty S)
    (hC : FaceNonempty C) (hCS : FaceIncl C S) (x y : Word (Child b)) :
    schurSeq (faceResp S hS) (refList S C) x y = faceResp C hC x y :=
  faceResp_schur hS hC hCS (refSchedule_exists S C hS hC) x y

/-- Two faces sharing a nonempty face `C` reduce to the same response on `C`. -/
theorem faceResp_overlap {S T C : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    (hC : FaceNonempty C) (hCS : FaceIncl C S) (hCT : FaceIncl C T) (x y : Word (Child b)) :
    schurSeq (faceResp S hS) (refList S C) x y = schurSeq (faceResp T hT) (refList T C) x y := by
  rw [faceResp_schur_canonical hS hC hCS, faceResp_schur_canonical hT hC hCT]

/-! ## Canonical resistance geometry of faces (G1–G6) -/

/-- **G1.** The terminal resistance geometry of a nonempty face does not depend on the enumeration
(equal faces, same addresses). -/
theorem face_termR_enum_indep {S T : SimplicialFace b} (hST : FaceEq S T) (hS : FaceNonempty S)
    (hT : FaceNonempty T) {u v : Word (Child b)} (hu : InL u S.verts) (hv : InL v S.verts) :
    termR (toTerm S hS) ⟨u, hu⟩ ⟨v, hv⟩ = termR (toTerm T hT) ⟨u, (hST u).mp hu⟩ ⟨v, (hST v).mp hv⟩ :=
  termR_overlap _ _ hu hv _ _

/-- The canonical schedule leaving exactly `p, q`. -/
def pairList (S : SimplicialFace b) (p q : Word (Child b)) : List (Word (Child b)) :=
  filterL (fun x => !memB x [p, q]) S.verts

theorem pairSchedule_exists (S : SimplicialFace b) (hS : FaceNonempty S) (p q : Word (Child b)) :
    PairSchedule (toTerm S hS) p q (pairList S p q) := by
  refine ⟨nodup_filterL _ S.nodup, fun x => ?_⟩
  refine Iff.trans (inL_filterL_iff _ x S.verts) ⟨fun h => ⟨h.1, fun hp => ?_, fun hq => ?_⟩,
    fun h => ⟨h.1, ?_⟩⟩
  · have e := h.2
    rw [memB_true (show InL x [p, q] from Or.inl hp)] at e
    exact nomatch e
  · have e := h.2
    rw [memB_true (show InL x [p, q] from Or.inr (Or.inl hq))] at e
    exact nomatch e
  · show (!memB x [p, q]) = true
    rw [memB_false (fun (hm : InL x [p, q]) => Or.elim hm h.2.1 (fun hm' => Or.elim hm' h.2.2 False.elim))]
    rfl

/-- **G2.** The pairwise resistance of a nonempty face is measured by its canonical free response:
Schur-eliminating all other vertices of the face leaves the effective conductance between `p, q`,
whose inverse is `globalR p q`. -/
theorem face_recover_resistance {S : SimplicialFace b} (hS : FaceNonempty S) {p q : Word (Child b)}
    (hp : InL p S.verts) (hq : InL q S.verts) :
    inv (schurSeq (faceResp S hS) (pairList S p q) p p) = globalR p q :=
  recover_resistance (B := toTerm S hS) hp hq (pairSchedule_exists S hS p q)

/-- **G2 (Gram)**: the Gram form assembled from the response measurements is `gramG`. -/
theorem face_recover_gram {S : SimplicialFace b} (hS : FaceNonempty S) {o u v : Word (Child b)}
    (ho : InL o S.verts) (hu : InL u S.verts) (hv : InL v S.verts) :
    inv (𝟙 + 𝟙) * (inv (schurSeq (faceResp S hS) (pairList S o u) o o) +
      inv (schurSeq (faceResp S hS) (pairList S o v) o o) +
      -inv (schurSeq (faceResp S hS) (pairList S u v) u u)) = gramG o u v :=
  recover_gram (B := toTerm S hS) ho hu hv (pairSchedule_exists S hS o u)
    (pairSchedule_exists S hS o v) (pairSchedule_exists S hS u v)

/-- **G3.** The pairwise resistances induced on a nonempty subface agree with its own canonical
resistance geometry. -/
theorem face_termR_restrict {S C : SimplicialFace b} (hS : FaceNonempty S) (hC : FaceNonempty C)
    (hCS : FaceIncl C S) (u v : TermPt (toTerm C hC)) :
    termR (toTerm S hS) (inclPt (C := toTerm C hC) (B := toTerm S hS) hCS u)
      (inclPt (C := toTerm C hC) (B := toTerm S hS) hCS v) = termR (toTerm C hC) u v :=
  termR_restrict (C := toTerm C hC) (B := toTerm S hS) hCS u v

/-- **G4.** Shared nonempty faces carry the same resistance data. -/
theorem face_termR_overlap {S T : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    {u v : Word (Child b)} (huS : InL u S.verts) (hvS : InL v S.verts) (huT : InL u T.verts)
    (hvT : InL v T.verts) :
    termR (toTerm S hS) ⟨u, huS⟩ ⟨v, hvS⟩ = termR (toTerm T hT) ⟨u, huT⟩ ⟨v, hvT⟩ :=
  termR_overlap _ _ huS hvS huT hvT

/-- **G5.** The reference Gram forms agree on shared addresses for a common reference. -/
theorem face_termGram_overlap {S T : SimplicialFace b} (hS : FaceNonempty S) (hT : FaceNonempty T)
    {o u v : Word (Child b)} (hoS : InL o S.verts) (huS : InL u S.verts) (hvS : InL v S.verts)
    (hoT : InL o T.verts) (huT : InL u T.verts) (hvT : InL v T.verts) :
    termGram (toTerm S hS) ⟨o, hoS⟩ ⟨u, huS⟩ ⟨v, hvS⟩ =
      termGram (toTerm T hT) ⟨o, hoT⟩ ⟨u, huT⟩ ⟨v, hvT⟩ :=
  termGram_overlap _ _ hoS huS hvS hoT huT hvT

/-- **G6.** Changing the reference changes the Gram description by the explicit affine change of
origin, while the encoded squared distances (`globalR`) are unchanged. -/
theorem face_change_ref (o o' u v : Word (Child b)) :
    gramG o' u v = gramG o u v + -gramG o u o' + -gramG o o' v + gramG o o' o' ∧
      gramG o u u + gramG o v v + -((𝟙 + 𝟙) * gramG o u v) = globalR u v ∧
      gramG o' u u + gramG o' v v + -((𝟙 + 𝟙) * gramG o' u v) = globalR u v :=
  ⟨gramG_change_ref o o' u v, (globalR_gram o u v).symm, (globalR_gram o' u v).symm⟩

end SComplex

end LocalStar
end
