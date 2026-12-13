module

public import LocalStar.ResponseCoherence
public import LocalStar.ZornObstruction
public import LocalStar.InformationDescent

@[expose] public section

/-!
# Task 23 — kernel-checked controls for coherence, nonadditivity and the obstructions

Concrete instances at arities one, two and four (root and nonroot addresses; singleton and
multi-vertex faces).  They are regression evidence and do not replace the universal theorems of
`ResponseCoherence`, `InformationDescent` and `ZornObstruction`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task23Tests

open FTree SComplex Coherence Origin

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

theorem pair_nodup {b : TreeN} {u v : Word (Child b)} (huv : u ≠ v) : NodupL [u, v] :=
  ⟨fun h => Or.elim h (fun e => huv e) False.elim, fun h => h, trivial⟩

theorem triple_nodup {b : TreeN} {u v w : Word (Child b)} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : NodupL [u, v, w] :=
  ⟨fun h => Or.elim h (fun e => huv e) (fun h' => Or.elim h' (fun e => huw e) False.elim),
   pair_nodup hvw⟩

def single {b : TreeN} (u : Word (Child b)) : SimplicialFace b := ⟨[u], fun h => h, trivial⟩

def pairF {b : TreeN} (u v : Word (Child b)) (h : u ≠ v) : SimplicialFace b := ⟨[u, v], pair_nodup h⟩

def tripleF {b : TreeN} (u v w : Word (Child b)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    SimplicialFace b := ⟨[u, v, w], triple_nodup huv huw hvw⟩

/-! ## Arity one: nonadditivity of Schur reduction at the root -/

theorem test_nonadditive_b1 :
    schurStep (addW onesW (unitAt Word.root)) Word.root [u1] [u1] ≠
      schurStep onesW Word.root [u1] [u1] + schurStep (unitAt Word.root) Word.root [u1] [u1] :=
  schurStep_not_additive_child u1

theorem r1 : (Word.root : Word (Child TreeN.one)) ≠ [u1] := fun e => nomatch e
theorem r11 : (Word.root : Word (Child TreeN.one)) ≠ [u1, u1] := fun e => nomatch e
theorem r1_11 : ([u1] : Word (Child TreeN.one)) ≠ [u1, u1] := fun e => nomatch e

/-- Arity one, nonroot terminal: the chain `{[u1,u1]} ⊆ {root,[u1,u1]} ⊆ {root,[u1],[u1,u1]}`. -/
theorem test_coherent_b1 (x y : Word (Child TreeN.one)) :
    faceReduce (pairF Word.root [u1, u1] r11) (single [u1, u1])
        (faceReduce (tripleF Word.root [u1] [u1, u1] r1 r11 r1_11) (pairF Word.root [u1, u1] r11)
          (faceResp (tripleF Word.root [u1] [u1, u1] r1 r11 r1_11) ⟨Word.root, Or.inl rfl⟩)) x y =
      faceResp (single [u1, u1]) ⟨[u1, u1], Or.inl rfl⟩ x y :=
  let p := reduce_coherent (S := tripleF Word.root [u1] [u1, u1] r1 r11 r1_11)
    (C := pairF Word.root [u1, u1] r11) (D := single [u1, u1]) ⟨Word.root, Or.inl rfl⟩
    ⟨Word.root, Or.inl rfl⟩ ⟨[u1, u1], Or.inl rfl⟩
    (fun _ h => Or.elim h (fun e => Or.inl e) (fun h' => Or.inr (Or.inr h')))
    (fun _ h => Or.inr h) x y
  p.1.trans p.2

/-! ## Arity two: the overlap diagram for `{root,[d0]}` and `{root,[d1]}` -/

theorem r2a : (Word.root : Word (Child TreeN.two)) ≠ [d0] := fun e => nomatch e
theorem r2b : (Word.root : Word (Child TreeN.two)) ≠ [d1] := fun e => nomatch e

theorem test_overlap_b2 (x y : Word (Child TreeN.two)) :
    faceReduce (pairF Word.root [d0] r2a) (inter (pairF Word.root [d0] r2a) (pairF Word.root [d1] r2b))
        (faceReduce (union (pairF Word.root [d0] r2a) (pairF Word.root [d1] r2b)) (pairF Word.root [d0] r2a)
          (faceResp (union (pairF Word.root [d0] r2a) (pairF Word.root [d1] r2b))
            (union_nonempty ⟨Word.root, Or.inl rfl⟩))) x y =
      faceResp (inter (pairF Word.root [d0] r2a) (pairF Word.root [d1] r2b))
        (⟨Word.root, mem_inter.mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩) x y :=
  let p := overlap_diagram (S := pairF Word.root [d0] r2a) (T := pairF Word.root [d1] r2b)
    ⟨Word.root, Or.inl rfl⟩ ⟨Word.root, Or.inl rfl⟩ ⟨Word.root, mem_inter.mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩ x y
  p.1.trans (p.2.1.trans p.2.2)

/-- Arity two, history obstruction at the root: the final response itself, used as a source,
does not recover `Ω`. -/
theorem test_history_b2 :
    ¬ Info.Factors (HistInfo.respMap (b := TreeN.two)) HistInfo.omegaObs :=
  static_source_no_omega Word.root (i := d0) (j := d1) (fun e => nomatch e) HistInfo.respMap
    (fun _ _ e => e)

/-- Arity two: the path length, used as a source, does not recover the address. -/
theorem test_address_b2 : ¬ Info.Factors (Word.pathSum (α := Child TreeN.two)) (fun w => w) :=
  length_source_no_address (a := d0) (c := d1) (fun e => nomatch e) Word.pathSum (fun _ _ e => e)

/-! ## Arity four: coherence with a nonroot vertex, and the Zorn obstructions -/

theorem r4a : (Word.root : Word (Child four)) ≠ [h0] := fun e => nomatch e
theorem r4b : (Word.root : Word (Child four)) ≠ [h1] := fun e => nomatch e
theorem r4ab : ([h0] : Word (Child four)) ≠ [h1] := fun e => nomatch e

theorem test_coherent_b4 (x y : Word (Child four)) :
    faceReduce (pairF [h0] [h1] r4ab) (single [h1])
        (faceReduce (tripleF Word.root [h0] [h1] r4a r4b r4ab) (pairF [h0] [h1] r4ab)
          (faceResp (tripleF Word.root [h0] [h1] r4a r4b r4ab) ⟨Word.root, Or.inl rfl⟩)) x y =
      faceReduce (tripleF Word.root [h0] [h1] r4a r4b r4ab) (single [h1])
          (faceResp (tripleF Word.root [h0] [h1] r4a r4b r4ab) ⟨Word.root, Or.inl rfl⟩) x y ∧
      faceReduce (tripleF Word.root [h0] [h1] r4a r4b r4ab) (single [h1])
          (faceResp (tripleF Word.root [h0] [h1] r4a r4b r4ab) ⟨Word.root, Or.inl rfl⟩) x y =
        faceResp (single [h1]) ⟨[h1], Or.inl rfl⟩ x y :=
  reduce_coherent (S := tripleF Word.root [h0] [h1] r4a r4b r4ab) (C := pairF [h0] [h1] r4ab)
    (D := single [h1]) ⟨Word.root, Or.inl rfl⟩ ⟨[h0], Or.inl rfl⟩ ⟨[h1], Or.inl rfl⟩
    (fun _ h => Or.inr h) (fun _ h => Or.inr h) x y

/-- The constant map to `Unit` is multiplicative into an associative target, so it is not
injective on `Z4`. -/
theorem test_zorn_unit_not_injective :
    ¬ (∀ x y : Zorn.Z4, (fun _ => ()) x = (fun _ => ()) y → x = y) :=
  zorn_no_faithful_assoc (fun (_ _ : Unit) => ()) (fun _ _ _ => rfl) (fun _ => ()) (fun _ _ => rfl)

/-- Arity two: no faithful multiplicative representation of `Z4` on the local operator carrier. -/
theorem test_zorn_op_b2 (F : Zorn.Z4 → Op TreeN.two)
    (hF : ∀ x y, F (Zorn.zmul x y) = opMul (F x) (F y)) : ¬ (∀ x y, F x = F y → x = y) :=
  zorn_no_faithful_op_rep TreeN.two F hF

theorem test_schurZ : ¬ ∃ m : Zorn.Z4 → Zorn.Z4 → Zorn.Z4,
    ∀ z w, Zorn.schurZ (Zorn.zmul z w) = m (Zorn.schurZ z) (Zorn.schurZ w) :=
  schurZ_no_induced_product

end LocalStar.Task23Tests
end
