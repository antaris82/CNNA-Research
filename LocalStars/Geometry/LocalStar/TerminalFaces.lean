module

public import LocalStar.ResponseCoordGeometry
public import LocalStar.FinEnergy
public import LocalStar.Classification

@[expose] public section

/-!
# Finite simplicial faces, vertex edge coordinates and chain words (base layer)

Task 31 relocation module (no new mathematics, no changed declaration).  To keep the barycentric
geometry within the import-depth budget, the response-free part of the Task 22 module
`LocalStar.AbstractTerminalComplex` (faces `SimplicialFace`, `FaceIncl`, `FaceEq`, unions,
intersections, `toTerm` / `ofTerm`, and the vertex edge-coordinate realization `xcoord`, R1–R7) and
the chain-word section of the Task 21 module `LocalStar.TwoStarFreeResp` (`chainW`, `chainL`,
`chain_dcoord_indep`) were moved here verbatim.  Every declaration keeps its name, type and value;
only its defining module changed.  `AbstractTerminalComplex` and `TwoStarFreeResp` import this
module, so every former import path still provides all relocated declarations.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
open FTree Ground

variable {b : TreeN}

/-! ## Boundary to global simplicial geometry: unbounded finite dimension -/

/-- The chain words `c^n` (`n` repetitions of the child symbol `c`). -/
def chainW (c : Child b) : TreeN → Word (Child b)
  | [] => []
  | _ :: n => c :: chainW c n

/-- The list `[c^n, c^(n-1), …, c, []]` of the `n + 1` chain words up to `c^n`. -/
def chainL (c : Child b) : TreeN → List (Word (Child b))
  | [] => [[]]
  | u :: n => chainW c (u :: n) :: chainL c n

theorem chainW_injective (c : Child b) : ∀ m n : TreeN, chainW c m = chainW c n → m = n
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | u :: m, u' :: n, h => by
    cases u
    cases u'
    rw [chainW_injective c m n (List.cons.inj h).2]

theorem chainL_desc (c : Child b) : ∀ n x, InL x (chainL c n) → Word.IsDesc x (chainW c n)
  | [], x, h => by
    cases h with
    | inl e => rw [e]; exact Word.isDesc_refl _
    | inr h => exact h.elim
  | u :: n, x, h => by
    cases h with
    | inl e => rw [e]; exact Word.isDesc_refl _
    | inr h => exact isDesc_trans (chainL_desc c n x h) (Word.isDesc_cons c (Word.isDesc_refl _))

/-- The chain list is duplicate-free. -/
theorem chainL_nodup (c : Child b) : ∀ n, NodupL (chainL c n)
  | [] => ⟨fun h => h.elim, trivial⟩
  | _ :: n => ⟨fun h => not_isDesc_child c (chainW c n) (chainL_desc c n _ h), chainL_nodup c n⟩

theorem chainL_head_mem (c : Child b) : ∀ k, InL (chainW c k) (chainL c k)
  | [] => Or.inl rfl
  | _ :: _ => Or.inl rfl

/-- The chain list up to `c^(m+k)` contains `c^k` for every `k` (hence `n + 1` distinct words up
to `c^n`). -/
theorem mem_chainL (c : Child b) : ∀ m k : TreeN, InL (chainW c k) (chainL c (appL m k))
  | [], k => chainL_head_mem c k
  | _ :: m, k => Or.inr (mem_chainL c m k)

theorem chainL_root_mem (c : Child b) : ∀ n, InL ([] : Word (Child b)) (chainL c n)
  | [] => Or.inl rfl
  | _ :: n => Or.inr (chainL_root_mem c n)

/-- **Unbounded dimension of the unrestricted terminal-simplex family**: for every `n`, the
`n + 1` distinct chain words up to `c^n` have linearly independent edge-coordinate directions
relative to the reference `[]` (affine dimension `n`).  In particular the family of all finite
terminal simplices of the word tree (`b ≥ 1`) is not uniformly three-dimensional. -/
theorem chain_dcoord_indep (c : Child b) (n : TreeN) (lam : Word (Child b) → QStar)
    (h0 : lam [] = 𝟘) (h : ∀ e, sumL (chainL c n) (fun u => lam u * dcoord [] u e) = 𝟘) :
    ∀ u, InL u (chainL c n) → lam u = 𝟘 :=
  dcoord_lin_indep (chainL_nodup c n) (chainL_root_mem c n) lam h0 h


namespace SComplex

open FTree Ground

variable {b : TreeN}


/-! ## Faces -/

/-- **A finite simplicial face**: a duplicate-free enumeration of finitely many word addresses.
The empty face is admitted.  Face identity is extensional (`FaceEq`). -/
structure SimplicialFace (b : TreeN) where
  verts : List (Word (Child b))
  nodup : NodupL verts

/-- The vertex predicate of a face. -/
def vertices (S : SimplicialFace b) (x : Word (Child b)) : Prop := InL x S.verts

/-- Face inclusion (membership inclusion). -/
def FaceIncl (S T : SimplicialFace b) : Prop := ∀ x, InL x S.verts → InL x T.verts

/-- Extensional face equality (same members, any enumeration). -/
def FaceEq (S T : SimplicialFace b) : Prop := ∀ x, InL x S.verts ↔ InL x T.verts

/-- A face is nonempty when it has a vertex. -/
def FaceNonempty (S : SimplicialFace b) : Prop := ∃ x, InL x S.verts

/-- A predicate on addresses is (the vertex predicate of) a face. -/
def IsFaceSet (P : Word (Child b) → Prop) : Prop :=
  ∃ S : SimplicialFace b, ∀ x, P x ↔ InL x S.verts

/-- A predicate on addresses is finite: it is enumerated by some finite list. -/
def FiniteSet (P : Word (Child b) → Prop) : Prop :=
  ∃ l : List (Word (Child b)), ∀ x, P x ↔ InL x l

/-- **S1.** The empty face. -/
def emptyFace : SimplicialFace b := ⟨[], trivial⟩

/-- **S2.** The singleton face of a vertex. -/
def vertexFace (u : Word (Child b)) : SimplicialFace b := ⟨[u], ⟨fun h => h, trivial⟩⟩

/-- **S3.** The face spanned by an arbitrary finite list (duplicates removed). -/
def ofList (l : List (Word (Child b))) : SimplicialFace b := ⟨dedupL l, nodup_dedupL l⟩

/-- **S4.** The subface cut out by a Boolean test. -/
def subFace (p : Word (Child b) → Bool) (S : SimplicialFace b) : SimplicialFace b :=
  ⟨filterL p S.verts, nodup_filterL p S.nodup⟩

/-- **S5.** Union of faces. -/
def union (S T : SimplicialFace b) : SimplicialFace b := ofList (appL S.verts T.verts)

/-- **S6.** Intersection of faces. -/
def inter (S T : SimplicialFace b) : SimplicialFace b := subFace (fun x => memB x T.verts) S

theorem not_mem_emptyFace (x : Word (Child b)) : ¬ InL x (emptyFace (b := b)).verts := fun h => h

theorem mem_vertexFace {u x : Word (Child b)} : InL x (vertexFace u).verts ↔ x = u :=
  ⟨fun h => h.elim id False.elim, fun h => Or.inl h⟩

theorem mem_ofList {l : List (Word (Child b))} {x : Word (Child b)} :
    InL x (ofList l).verts ↔ InL x l := mem_dedupL l x

theorem mem_subFace {p : Word (Child b) → Bool} {S : SimplicialFace b} {x : Word (Child b)} :
    InL x (subFace p S).verts ↔ InL x S.verts ∧ p x = true := inL_filterL_iff p x S.verts

theorem mem_union {S T : SimplicialFace b} {x : Word (Child b)} :
    InL x (union S T).verts ↔ InL x S.verts ∨ InL x T.verts := by
  refine Iff.trans mem_ofList ⟨inL_appL_cases S.verts T.verts, fun h => ?_⟩
  cases h with
  | inl h => exact inL_appL_left _ h
  | inr h => exact inL_appL_right _ h

theorem mem_inter {S T : SimplicialFace b} {x : Word (Child b)} :
    InL x (inter S T).verts ↔ InL x S.verts ∧ InL x T.verts := by
  refine Iff.trans mem_subFace ⟨fun h => ⟨h.1, (memB_iff _ _).mp h.2⟩, fun h => ⟨h.1, ?_⟩⟩
  exact memB_true h.2

/-! ### The full complex: faces are exactly the finite subsets (M2) -/

/-- **M2. Faces are exactly the finite subsets** of `Word (Child b)`. -/
theorem isFaceSet_iff_finite (P : Word (Child b) → Prop) : IsFaceSet P ↔ FiniteSet P :=
  ⟨fun ⟨S, h⟩ => ⟨S.verts, h⟩,
   fun ⟨l, h⟩ => ⟨ofList l, fun x => Iff.trans (h x) mem_ofList.symm⟩⟩

/-- **S1** as a face predicate: the empty set is a face. -/
theorem empty_isFace : IsFaceSet (fun _ : Word (Child b) => False) :=
  ⟨emptyFace, fun _ => ⟨False.elim, fun h => h⟩⟩

/-- **S2.** Every singleton is a face. -/
theorem singleton_isFace (u : Word (Child b)) : IsFaceSet (fun x => x = u) :=
  ⟨vertexFace u, fun _ => mem_vertexFace.symm⟩

/-- **S3.** Every finite family of distinct vertices is a face, enumerated by itself. -/
theorem nodup_list_face {l : List (Word (Child b))} (hl : NodupL l) :
    ∃ S : SimplicialFace b, S.verts = l := ⟨⟨l, hl⟩, rfl⟩

/-- **S3** for arbitrary finite lists (repetitions allowed): the list spans a face. -/
theorem list_isFace (l : List (Word (Child b))) : IsFaceSet (fun x => InL x l) :=
  ⟨ofList l, fun _ => mem_ofList.symm⟩

/-- **S4. Every (decidable) subset of a face is a face.**  Without choice principles, a subset of
a finite set given by an arbitrary undecidable proposition need not be enumerable; with a decision
procedure it is cut out by `subFace`. -/
theorem subset_isFace (S : SimplicialFace b) (P : Word (Child b) → Prop) [DecidablePred P]
    (h : ∀ x, P x → InL x S.verts) : IsFaceSet P := by
  refine ⟨subFace (fun x => decide (P x)) S, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact mem_subFace.mpr ⟨h x hx, decide_eq_true_iff.mpr hx⟩
  · exact decide_eq_true_iff.mp (mem_subFace.mp hx).2

/-- **S5.** The union of two faces is a face. -/
theorem union_isFace (S T : SimplicialFace b) :
    IsFaceSet (fun x => InL x S.verts ∨ InL x T.verts) :=
  ⟨union S T, fun _ => mem_union.symm⟩

/-- **S6.** The intersection of two faces is a face. -/
theorem inter_isFace (S T : SimplicialFace b) :
    IsFaceSet (fun x => InL x S.verts ∧ InL x T.verts) :=
  ⟨inter S T, fun _ => mem_inter.symm⟩

/-! ### Order structure (S7–S9) and lattice operations (M5) -/

/-- **S7.** -/
theorem faceIncl_refl (S : SimplicialFace b) : FaceIncl S S := fun _ h => h

/-- **S8.** -/
theorem faceIncl_trans {S T U : SimplicialFace b} (h₁ : FaceIncl S T) (h₂ : FaceIncl T U) :
    FaceIncl S U := fun x h => h₂ x (h₁ x h)

/-- **S9.** Antisymmetry up to extensional face equality. -/
theorem faceIncl_antisymm {S T : SimplicialFace b} (h₁ : FaceIncl S T) (h₂ : FaceIncl T S) :
    FaceEq S T := fun x => ⟨h₁ x, h₂ x⟩

theorem faceEq_iff_incl {S T : SimplicialFace b} : FaceEq S T ↔ FaceIncl S T ∧ FaceIncl T S :=
  ⟨fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩, fun h => faceIncl_antisymm h.1 h.2⟩

theorem faceEq_refl (S : SimplicialFace b) : FaceEq S S := fun _ => Iff.rfl

theorem faceEq_symm {S T : SimplicialFace b} (h : FaceEq S T) : FaceEq T S := fun x => (h x).symm

theorem faceEq_trans {S T U : SimplicialFace b} (h₁ : FaceEq S T) (h₂ : FaceEq T U) :
    FaceEq S U := fun x => Iff.trans (h₁ x) (h₂ x)

/-- **Enumeration invariance**: two lists with the same members (in any order, with any
repetitions) span the same face. -/
theorem ofList_perm {l m : List (Word (Child b))} (h : ∀ x, InL x l ↔ InL x m) :
    FaceEq (ofList l) (ofList m) := fun x => Iff.trans mem_ofList (Iff.trans (h x) mem_ofList.symm)

/-- A duplicate-free enumeration spans the face it enumerates. -/
theorem ofList_self (S : SimplicialFace b) : FaceEq (ofList S.verts) S := fun _ => mem_ofList

theorem emptyFace_incl (S : SimplicialFace b) : FaceIncl emptyFace S := fun _ h => False.elim h

theorem vertexFace_incl {u : Word (Child b)} {S : SimplicialFace b} :
    FaceIncl (vertexFace u) S ↔ InL u S.verts :=
  ⟨fun h => h u (Or.inl rfl), fun hu x hx => by rw [mem_vertexFace.mp hx]; exact hu⟩

theorem subFace_incl (p : Word (Child b) → Bool) (S : SimplicialFace b) : FaceIncl (subFace p S) S :=
  fun _ h => (mem_subFace.mp h).1

theorem union_incl_left (S T : SimplicialFace b) : FaceIncl S (union S T) :=
  fun _ h => mem_union.mpr (Or.inl h)

theorem union_incl_right (S T : SimplicialFace b) : FaceIncl T (union S T) :=
  fun _ h => mem_union.mpr (Or.inr h)

/-- The union is the least upper bound for face inclusion. -/
theorem union_least {S T U : SimplicialFace b} (hS : FaceIncl S U) (hT : FaceIncl T U) :
    FaceIncl (union S T) U := fun x h => (mem_union.mp h).elim (hS x) (hT x)

theorem inter_incl_left (S T : SimplicialFace b) : FaceIncl (inter S T) S :=
  fun _ h => (mem_inter.mp h).1

theorem inter_incl_right (S T : SimplicialFace b) : FaceIncl (inter S T) T :=
  fun _ h => (mem_inter.mp h).2

/-- The intersection is the greatest lower bound for face inclusion. -/
theorem inter_greatest {S T U : SimplicialFace b} (hS : FaceIncl U S) (hT : FaceIncl U T) :
    FaceIncl U (inter S T) := fun x h => mem_inter.mpr ⟨hS x h, hT x h⟩

theorem union_congr {S S' T T' : SimplicialFace b} (h₁ : FaceEq S S') (h₂ : FaceEq T T') :
    FaceEq (union S T) (union S' T') := fun x =>
  Iff.trans mem_union (Iff.trans (or_congr (h₁ x) (h₂ x)) mem_union.symm)

theorem inter_congr {S S' T T' : SimplicialFace b} (h₁ : FaceEq S S') (h₂ : FaceEq T T') :
    FaceEq (inter S T) (inter S' T') := fun x =>
  Iff.trans mem_inter (Iff.trans (and_congr (h₁ x) (h₂ x)) mem_inter.symm)

/-! ## Nonempty faces and the existing electrical terminal families (S10, S11, M6) -/

/-- **S10.** A nonempty face as an existing `Ground.Terminals` family (same enumeration). -/
def toTerm (S : SimplicialFace b) (h : FaceNonempty S) : Terminals b := ⟨S.verts, S.nodup, h⟩

/-- **S11.** The face of an existing terminal family. -/
def ofTerm (B : Terminals b) : SimplicialFace b := ⟨B.list, B.nodup⟩

theorem ofTerm_nonempty (B : Terminals b) : FaceNonempty (ofTerm B) := B.nonempty

theorem toTerm_ofTerm (B : Terminals b) : toTerm (ofTerm B) (ofTerm_nonempty B) = B := rfl

theorem ofTerm_toTerm (S : SimplicialFace b) (h : FaceNonempty S) : ofTerm (toTerm S h) = S := rfl

theorem mem_toTerm {S : SimplicialFace b} {h : FaceNonempty S} {x : Word (Child b)} :
    InL x (toTerm S h).list ↔ InL x S.verts := Iff.rfl

/-- **S10/S11 up to enumeration**: a face is nonempty iff some existing terminal family has exactly
its members. -/
theorem nonempty_iff_terminals (S : SimplicialFace b) :
    FaceNonempty S ↔ ∃ B : Terminals b, ∀ x, InL x B.list ↔ InL x S.verts :=
  ⟨fun h => ⟨toTerm S h, fun _ => Iff.rfl⟩,
   fun ⟨B, hB⟩ => match B.nonempty with | ⟨z, hz⟩ => ⟨z, (hB z).mp hz⟩⟩

theorem faceEq_nonempty {S T : SimplicialFace b} (h : FaceEq S T) (hS : FaceNonempty S) :
    FaceNonempty T := match hS with | ⟨z, hz⟩ => ⟨z, (h z).mp hz⟩

theorem emptyFace_not_nonempty : ¬ FaceNonempty (emptyFace (b := b)) := fun ⟨_, h⟩ => h

theorem vertexFace_nonempty (u : Word (Child b)) : FaceNonempty (vertexFace u) := ⟨u, Or.inl rfl⟩

/-! ## The canonical edge-coordinate realization of vertices (R1–R7) -/

/-- **R1.** The edge coordinates `x_u = ecoord u` of a vertex, as a finitely supported function
on `Word (Child b)` with explicit support witness `sufs u` (the edges of the root path). -/
def xcoord (u : Word (Child b)) : Energy.FinPot b :=
  ⟨ecoord u, sufs u, fun _ he => ecoord_not_mem he⟩

theorem xcoord_fn (u e : Word (Child b)) : (xcoord u).fn e = ecoord u e := rfl

/-- **R2.** The coordinate inner products do not depend on the finite edge carrier used to
compute them (any two finite lists containing `u` give the same value, `gcoord u v`). -/
theorem xcoord_carrier_indep {L₁ L₂ : List (Word (Child b))} {u : Word (Child b)}
    (h₁ : InL u L₁) (h₂ : InL u L₂) (v : Word (Child b)) :
    sumL (edgeCarrier L₁) (fun e => ecoord u e * ecoord v e) =
      sumL (edgeCarrier L₂) (fun e => ecoord u e * ecoord v e) := by
  rw [← gcoord_eq_carrier h₁ v, gcoord_eq_carrier h₂ v]

/-- **R3.** Squared coordinate distance = `globalR`. -/
theorem xcoord_dist {L : List (Word (Child b))} {u v : Word (Child b)} (hu : InL u L)
    (hv : InL v L) :
    globalR u v = sumL (edgeCarrier L)
      (fun e => (ecoord u e + -ecoord v e) * (ecoord u e + -ecoord v e)) :=
  globalR_coord_sum hu hv

/-- **R4.** The reference Gram is the coordinate Gram of the difference vectors. -/
theorem xcoord_gram {L : List (Word (Child b))} {o u : Word (Child b)} (ho : InL o L)
    (hu : InL u L) (v : Word (Child b)) :
    gramG o u v = sumL (edgeCarrier L)
      (fun e => (ecoord u e + -ecoord o e) * (ecoord v e + -ecoord o e)) :=
  gramG_coord ho hu v

/-- **R5.** Every finite face has an affinely independent coordinate realization. -/
theorem face_affine_indep (S : SimplicialFace b) (lam : Word (Child b) → QStar)
    (hsum : sumL S.verts lam = 𝟘) (h : ∀ e, sumL S.verts (fun u => lam u * ecoord u e) = 𝟘) :
    ∀ u, InL u S.verts → lam u = 𝟘 :=
  affine_indep_general S.nodup lam hsum h

/-- The coordinate realization of a face: its addressed vertices mapped to their edge coordinates. -/
def faceCoord (S : SimplicialFace b) (u : {x : Word (Child b) // InL x S.verts}) :
    Energy.FinPot b := xcoord u.1

/-- **R6.** The realization of a subface is the restriction of the realization of the parent. -/
theorem faceCoord_restrict {C S : SimplicialFace b} (h : FaceIncl C S)
    (u : {x : Word (Child b) // InL x C.verts}) : faceCoord C u = faceCoord S ⟨u.1, h u.1 u.2⟩ :=
  rfl

/-- **R7.** Overlapping faces use the same coordinates on common addressed vertices. -/
theorem faceCoord_overlap {S T : SimplicialFace b} {u : Word (Child b)} (hS : InL u S.verts)
    (hT : InL u T.verts) : faceCoord S ⟨u, hS⟩ = faceCoord T ⟨u, hT⟩ := rfl

end SComplex

end LocalStar
end
