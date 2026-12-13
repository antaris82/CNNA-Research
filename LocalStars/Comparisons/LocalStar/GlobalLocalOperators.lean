module

public import LocalStar.GlobalFiniteEnd
public import LocalStar.Operators

@[expose] public section

/-!
# Task 24 — M10, M11 (§11–§13, §19). Local operator embeddings, zero extension and compression

**Local stars (§11).**  The existing local operators `Op b = LV b → LV b → QStar` with product
`opMul` are carried into the global operator carrier by the existing address embedding `embed v`:

`(EmbedStar_v X f)(embed v u) = Σ_w X(u, w) f(embed v w)`, and `𝟘` off the star at `v`.

* L1 `embed_injective` (existing); L2 `embStar_entry`; L3–L5 `embStar_add`, `embStar_smul`;
  L6 `embStar_mul` (a **multiplicative** embedding for every fixed center); L7 `embStar_injective`.
* Identity: `embStar_one` — the local identity goes to the coordinate projection onto the star
  coordinates, **not** to the global identity when `b ≥ 1` (`embStar_one_not_id`); for `b = 0` the
  star at the root is the whole carrier and the embedding is unital (`arity_zero_embStar_one`).
* Commutators: `embStar_comm` and `emb_comm_zero_iff` transport every local commutator statement
  (in particular the Task 01 criteria) to the global algebra.

**Different stars (§12).**  Sibling stars have disjoint supports (`sibling_stars_disjoint`) and
their embedded operators annihilate each other (`embStar_disjoint`); the embedded Kirchhoff
operators of a parent–child pair do **not** commute (`parent_child_comm_entry`,
`parent_child_comm_ne`), for every `b ≥ 1` (a witnessed child).

**Finite coordinate sets (§13).**  `matExt S M` is the zero extension of a matrix on a finite address
list `S`: F1 `matExt_add`, F2 `matExt_mul`, F3 `matExt_entry` / `matExt_injective`, F4
`matExt_enlarge` (compatibility under enlargement), F5 `matExt_one` (the local identity goes to the
coordinate projection `projS S`).

**Compression versus zero extension (§19).**  `compress S A = P_S A P_S`.  Compression is a left
inverse of zero extension (`compress_matExt`) and is linear (`compress_add`), but it is **not**
multiplicative: the exact defect is the transition through the complementary coordinates
(`compress_defect`), and an explicit witness on the two adjacent addresses `[]` and `[c]`
(`compress_not_mul`) shows the defect is nonzero.  Harmonic Schur elimination is a different,
nonlinear operation (Task 23, `Coherence.schurStep_not_additive`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd

variable {b : TreeN}

/-! ## The star coordinates -/

/-- The explicit finite coordinate list of the star at `v`: the center and its `b` children. -/
def starList (v : Word (Child b)) : List (Word (Child b)) := v :: mapL (fun c => c :: v) (Child.enum b)

theorem embed_mem_starList (v : Word (Child b)) : (u : LV b) → InL (embed v u) (starList v)
  | LV.center => Or.inl rfl
  | LV.leaf c => Or.inr (inL_mapL (fun c => c :: v) (Child.mem_enum b c))

theorem mem_starList {v x : Word (Child b)} (h : InL x (starList v)) : ∃ u, embed v u = x := by
  cases h with
  | inl e => exact ⟨LV.center, e.symm⟩
  | inr h =>
    obtain ⟨c, _, e⟩ := inL_mapL_inv h
    exact ⟨LV.leaf c, e.symm⟩

theorem off_of_not_mem {v x : Word (Child b)} (h : ¬ InL x (starList v)) : ∀ u, embed v u ≠ x :=
  fun u e => h (e ▸ embed_mem_starList v u)

theorem pt_embed (v : Word (Child b)) (u' u : LV b) : pt (embed v u') (embed v u) = dV u u' :=
  match LV.decEq u u' with
  | isTrue h => by rw [h, pt_self, dV_self]
  | isFalse h => by rw [pt_ne (fun e => h (embed_injective v e)), dV_ne (fun e => h e.symm)]

theorem sumV_pt_embed (v : Word (Child b)) (u : LV b) (G : LV b → QStar) :
    sumV b (fun u' => pt (embed v u') (embed v u) * G u') = G u := by
  rw [sumV_congr (g := fun u' => dV u u' * G u') (fun u' => by rw [pt_embed])]
  exact sumV_dV u G

theorem sumV_mul_pt_embed (v : Word (Child b)) (w : LV b) (G : LV b → QStar) :
    sumV b (fun w' => G w' * pt (embed v w) (embed v w')) = G w := by
  rw [sumV_congr (g := fun w' => dV w w' * G w') (fun w' => by rw [pt_embed, dV_symm, mul_comm])]
  exact sumV_dV w G

/-! ## The embedding `EmbedStar_v : Op b → GEnd b` -/

/-- The function-level action of the star operator `X` placed at `v`. -/
def embFn (v : Word (Child b)) (X : Op b) (f : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  sumV b (fun u => pt (embed v u) x * sumV b (fun w => X u w * f (embed v w)))

theorem embFn_embed (v : Word (Child b)) (X : Op b) (f : Word (Child b) → QStar) (u : LV b) :
    embFn v X f (embed v u) = sumV b (fun w => X u w * f (embed v w)) :=
  sumV_pt_embed v u _

theorem embFn_off {v x : Word (Child b)} (X : Op b) (f : Word (Child b) → QStar)
    (h : ∀ u, embed v u ≠ x) : embFn v X f x = 𝟘 :=
  sumV_eq_zero fun u => by rw [pt_ne (fun e => h u e.symm), zero_mul]

theorem embFn_congr (v : Word (Child b)) (X : Op b) {f g : Word (Child b) → QStar}
    (h : ∀ u, f (embed v u) = g (embed v u)) (x : Word (Child b)) : embFn v X f x = embFn v X g x :=
  sumV_congr fun u => congrArg (pt (embed v u) x * ·) (sumV_congr fun w => congrArg (X u w * ·) (h w))

theorem embFn_add (v : Word (Child b)) (X : Op b) (f g : Word (Child b) → QStar) (x : Word (Child b)) :
    embFn v X (fun z => f z + g z) x = embFn v X f x + embFn v X g x := by
  unfold embFn
  rw [← sumV_add]
  refine sumV_congr fun u => ?_
  rw [← left_distrib, ← sumV_add]
  exact congrArg (pt (embed v u) x * ·) (sumV_congr fun w => left_distrib _ _ _)

theorem embFn_smul (v : Word (Child b)) (X : Op b) (a : QStar) (f : Word (Child b) → QStar)
    (x : Word (Child b)) : embFn v X (fun z => a * f z) x = a * embFn v X f x := by
  unfold embFn
  rw [← sumV_mul_left]
  refine sumV_congr fun u => ?_
  rw [mul_left_comm a, ← sumV_mul_left a]
  exact congrArg (pt (embed v u) x * ·) (sumV_congr fun w => mul_left_comm _ _ _)

/-- **`EmbedStar_v X`**: the global operator acting by `X` on the star coordinates at `v` and by
`𝟘` on the complementary coordinates. -/
def embStar (v : Word (Child b)) (X : Op b) : GEnd b where
  app := fun f => ⟨embFn v X f.fn, starList v, fun _ hx => embFn_off X f.fn (off_of_not_mem hx)⟩
  congr := fun _ _ h x => embFn_congr v X (fun u => h (embed v u)) x
  map_add := fun f g x => embFn_add v X f.fn g.fn x
  map_smul := fun a f x => embFn_smul v X a f.fn x

theorem embStar_fn (v : Word (Child b)) (X : Op b) (f : FinPot b) (x : Word (Child b)) :
    ((embStar v X).app f).fn x = embFn v X f.fn x := rfl

/-- The operator vanishes on potentials supported off the star. -/
theorem embStar_off_input (v : Word (Child b)) (X : Op b) (f : FinPot b)
    (h : ∀ u, f.fn (embed v u) = 𝟘) : FinPot.Eqv ((embStar v X).app f) FinPot.zero := fun x =>
  show embFn v X f.fn x = 𝟘 from sumV_eq_zero fun u => by
    rw [sumV_eq_zero (fun w => by rw [h w, mul_zero]), mul_zero]

/-- **L2.** Local matrix entries are preserved: `EmbedStar_v X (embed v u, embed v w) = X(u, w)`. -/
theorem embStar_entry (v : Word (Child b)) (X : Op b) (u w : LV b) :
    ent (embStar v X) (embed v u) (embed v w) = X u w := by
  show embFn v X (pt (embed v w)) (embed v u) = X u w
  rw [embFn_embed]
  exact sumV_mul_pt_embed v w (X u)

/-- Off-star rows vanish. -/
theorem embStar_entry_off (v : Word (Child b)) (X : Op b) {x : Word (Child b)}
    (hx : ∀ u, embed v u ≠ x) (y : Word (Child b)) : ent (embStar v X) x y = 𝟘 :=
  embFn_off X _ hx

/-- **L7.** The embedding is injective (local matrices compared entrywise). -/
theorem embStar_injective {v : Word (Child b)} {X Y : Op b} (h : Eqv (embStar v X) (embStar v Y)) :
    ∀ u w, X u w = Y u w := fun u w => by
  rw [← embStar_entry v X u w, ← embStar_entry v Y u w]
  exact h _ _

/-- Entrywise sum and scalar multiple of local operators. -/
def opAddL (X Y : Op b) : Op b := fun u w => X u w + Y u w

def opSmulL (a : QStar) (X : Op b) : Op b := fun u w => a * X u w

def opNegL (X : Op b) : Op b := fun u w => -X u w

/-- **L3/L4.** The extension preserves addition. -/
theorem embStar_add (v : Word (Child b)) (X Y : Op b) :
    Eqv (embStar v (opAddL X Y)) (add (embStar v X) (embStar v Y)) := fun f x => by
  show embFn v (opAddL X Y) f.fn x = embFn v X f.fn x + embFn v Y f.fn x
  unfold embFn
  rw [← sumV_add]
  refine sumV_congr fun u => ?_
  rw [← left_distrib, ← sumV_add]
  exact congrArg (pt (embed v u) x * ·) (sumV_congr fun w => right_distrib _ _ _)

/-- **L5.** The extension preserves scalar multiplication. -/
theorem embStar_smul (v : Word (Child b)) (a : QStar) (X : Op b) :
    Eqv (embStar v (opSmulL a X)) (smul a (embStar v X)) := fun f x => by
  show embFn v (opSmulL a X) f.fn x = a * embFn v X f.fn x
  unfold embFn
  rw [← sumV_mul_left]
  refine sumV_congr fun u => ?_
  rw [mul_left_comm a, ← sumV_mul_left a]
  exact congrArg (pt (embed v u) x * ·) (sumV_congr fun w => mul_assoc _ _ _)

theorem embStar_neg (v : Word (Child b)) (X : Op b) :
    Eqv (embStar v (opNegL X)) (neg (embStar v X)) := fun f x => by
  show embFn v (opNegL X) f.fn x = -embFn v X f.fn x
  unfold embFn
  rw [← sumV_neg]
  refine sumV_congr fun u => ?_
  rw [← mul_neg, ← sumV_neg]
  exact congrArg (pt (embed v u) x * ·) (sumV_congr fun w => neg_mul _ _)

/-- Matrix product against a vector, reassociated. -/
theorem opMul_sum (X Y : Op b) (g : LV b → QStar) (u : LV b) :
    sumV b (fun w => opMul X Y u w * g w) = sumV b (fun z => X u z * sumV b (fun w => Y z w * g w)) := by
  unfold opMul
  rw [sumV_congr (fun w => (sumV_mul_right (g w) (fun z => X u z * Y z w)).symm), sumV_swap]
  refine sumV_congr fun z => ?_
  rw [← sumV_mul_left]
  exact sumV_congr fun w => mul_assoc _ _ _

/-- **L6.** For a fixed center the extension is multiplicative:
`EmbedStar_v (opMul X Y) = EmbedStar_v X ∘ EmbedStar_v Y`. -/
theorem embStar_mul (v : Word (Child b)) (X Y : Op b) :
    Eqv (embStar v (opMul X Y)) (comp (embStar v X) (embStar v Y)) := fun f x => by
  show embFn v (opMul X Y) f.fn x = embFn v X (embFn v Y f.fn) x
  refine sumV_congr fun u => congrArg (pt (embed v u) x * ·) ?_
  rw [opMul_sum]
  exact sumV_congr fun z => congrArg (X u z * ·) (embFn_embed v Y f.fn z).symm

/-- Commutators are carried to commutators. -/
theorem embStar_comm (v : Word (Child b)) (X Y : Op b) :
    Eqv (embStar v (comm X Y)) (GEnd.comm (embStar v X) (embStar v Y)) :=
  Eqv.trans (embStar_add v (opMul X Y) (opNegL (opMul Y X)))
    (add_congr (embStar_mul v X Y) (Eqv.trans (embStar_neg v _) (neg_congr (embStar_mul v Y X))))

/-- A local operator embeds to zero iff it is the zero matrix. -/
theorem emb_zero_iff (v : Word (Child b)) (Z : Op b) : Eqv (embStar v Z) zero ↔ IsZeroOp Z :=
  ⟨fun h u w => by rw [← embStar_entry v Z u w]; exact h _ _,
   fun h f x => show embFn v Z f.fn x = 𝟘 from sumV_eq_zero fun u => by
     rw [sumV_eq_zero (fun w => by rw [h u w, zero_mul]), mul_zero]⟩

/-- **Transport of commutator criteria**: the embedded commutator vanishes iff the local
commutator vanishes (every Task 01 commutator statement holds verbatim in the global algebra). -/
theorem emb_comm_zero_iff (v : Word (Child b)) (X Y : Op b) :
    Eqv (GEnd.comm (embStar v X) (embStar v Y)) zero ↔ IsZeroOp (comm X Y) :=
  ⟨fun h => (emb_zero_iff v _).mp (Eqv.trans (embStar_comm v X Y) h),
   fun h => Eqv.trans (embStar_comm v X Y).symm ((emb_zero_iff v _).mpr h)⟩

/-! ## The local identity and the star projection -/

/-- The identity of the local operator algebra. -/
def opOne : Op b := fun u w => dV u w

theorem opMul_one_left (X : Op b) (u w : LV b) : opMul opOne X u w = X u w :=
  sumV_dV u (fun x => X x w)

theorem opMul_one_right (X : Op b) (u w : LV b) : opMul X opOne u w = X u w := by
  show sumV b (fun x => X u x * dV x w) = X u w
  rw [sumV_congr (g := fun x => dV w x * X u x) (fun x => by rw [dV_symm, mul_comm])]
  exact sumV_dV w (X u)

/-- The coordinate projection `P_S` onto a finite address list `S`. -/
def projS (S : List (Word (Child b))) : GEnd b where
  app := fun f => ⟨fun x => ind (memB x S) * f.fn x, f.supp, fun x hx => by
    show ind (memB x S) * f.fn x = 𝟘
    rw [f.vanish x hx, mul_zero]⟩
  congr := fun f g h x => by
    show ind (memB x S) * f.fn x = ind (memB x S) * g.fn x
    rw [h x]
  map_add := fun _ _ _ => left_distrib _ _ _
  map_smul := fun _ _ _ => mul_left_comm _ _ _

theorem projS_fn (S : List (Word (Child b))) (f : FinPot b) (x : Word (Child b)) :
    ((projS S).app f).fn x = ind (memB x S) * f.fn x := rfl

theorem projS_idem (S : List (Word (Child b))) : Eqv (comp (projS S) (projS S)) (projS S) :=
  fun f x => by
    show ind (memB x S) * (ind (memB x S) * f.fn x) = ind (memB x S) * f.fn x
    rw [← mul_assoc, ind_mul_self]

/-- **Image of the local identity**: `EmbedStar_v 1 = P_{star(v)}`. -/
theorem embStar_one (v : Word (Child b)) : Eqv (embStar v opOne) (projS (starList v)) := fun f x => by
  show embFn v opOne f.fn x = ind (memB x (starList v)) * f.fn x
  cases h : memB x (starList v) with
  | true =>
    obtain ⟨u, rfl⟩ := mem_starList ((memB_iff _ _).mp h)
    rw [embFn_embed, ind_true, one_mul]
    exact sumV_dV u (fun w => f.fn (embed v w))
  | false =>
    rw [embFn_off _ _ (off_of_not_mem ((memB_false_iff _ _).mp h)), ind_false, zero_mul]

/-- The grandchild `c :: c :: v` is not a star coordinate of `v`. -/
theorem grandchild_not_mem (v : Word (Child b)) (c : Child b) : ¬ InL (c :: c :: v) (starList v) :=
  fun h => match mem_starList h with
  | ⟨LV.center, e⟩ => word_ne_grandchild v c c e
  | ⟨LV.leaf _, e⟩ => word_ne_child v c (List.cons.inj e).2

/-- **The embedding is multiplicative but not unital** for `b ≥ 1`: the image of the local identity
is a proper projection, not the global identity. -/
theorem embStar_one_not_id (v : Word (Child b)) (c : Child b) : ¬ Eqv (embStar v opOne) id := fun h => by
  have e := ((embStar_one v).symm.trans h) (pointPot (c :: c :: v)) (c :: c :: v)
  rw [projS_fn, memB_false (grandchild_not_mem v c), ind_false, zero_mul] at e
  exact one_ne_zero' (e.trans (pointPot_self _)).symm

/-- **`b = 0`:** the star at the root is the whole carrier, and the embedding is unital. -/
theorem arity_zero_embStar_one : Eqv (embStar ([] : Word (Child TreeN.zero)) opOne) id :=
  Eqv.trans (embStar_one []) fun f x => by
    have hm : InL ([] : Word (Child TreeN.zero)) (starList []) := Or.inl rfl
    rw [projS_fn, arity_zero_word x, memB_true hm, ind_true, one_mul]
    rfl

/-! ## §12: different stars -/

/-- Embedded operators at stars with disjoint coordinates annihilate each other. -/
theorem embStar_disjoint {v w : Word (Child b)} (h : ∀ u u', embed v u ≠ embed w u') (X Y : Op b) :
    Eqv (comp (embStar v X) (embStar w Y)) zero := fun f x =>
  show embFn v X (embFn w Y f.fn) x = 𝟘 from sumV_eq_zero fun u => by
    rw [sumV_eq_zero (fun z => by rw [embFn_off Y f.fn (fun u' e => h z u' e.symm), mul_zero]),
      mul_zero]

/-- The stars of two distinct siblings `c :: v`, `d :: v` have disjoint coordinates. -/
theorem sibling_stars_disjoint (v : Word (Child b)) {c d : Child b} (hcd : c ≠ d) :
    ∀ u u', embed (c :: v) u ≠ embed (d :: v) u'
  | LV.center, LV.center => fun e => hcd (List.cons.inj e).1
  | LV.center, LV.leaf _ => fun e => word_ne_child v d (List.cons.inj e).2
  | LV.leaf _, LV.center => fun e => word_ne_child v c (List.cons.inj e).2.symm
  | LV.leaf _, LV.leaf _ => fun e => hcd (List.cons.inj (List.cons.inj e).2).1

/-- Sibling star operators commute (both products vanish). -/
theorem sibling_comm_zero (v : Word (Child b)) {c d : Child b} (hcd : c ≠ d) (X Y : Op b) :
    Eqv (GEnd.comm (embStar (c :: v) X) (embStar (d :: v) Y)) zero := fun f x => by
  show ((comp (embStar (c :: v) X) (embStar (d :: v) Y)).app f).fn x +
      -((comp (embStar (d :: v) Y) (embStar (c :: v) X)).app f).fn x = 𝟘
  rw [embStar_disjoint (sibling_stars_disjoint v hcd) X Y f x,
    embStar_disjoint (sibling_stars_disjoint v (fun e => hcd e.symm)) Y X f x]
  exact add_neg_cancel _

/-- The parent `v` is not a coordinate of the star at `c :: v`. -/
theorem parent_off_child_star (v : Word (Child b)) (c : Child b) : ∀ u, embed (c :: v) u ≠ v
  | LV.center => fun e => word_ne_child v c e.symm
  | LV.leaf e' => fun e => word_ne_grandchild v e' c e.symm

/-- A sibling `e :: v` (`e ≠ c`) is not a coordinate of the star at `c :: v`. -/
theorem sibling_off_child_star (v : Word (Child b)) {c e : Child b} (h : e ≠ c) :
    ∀ u, embed (c :: v) u ≠ e :: v
  | LV.center => fun e' => h (List.cons.inj e').1.symm
  | LV.leaf _ => fun e' => word_ne_child v c (List.cons.inj e').2.symm

/-- **Parent–child interaction**: the embedded Kirchhoff operators of the star at `v` and of the
star at its child `w = c :: v` have commutator entry `[L_v, L_w](v, d :: w) = 1` for every child
`d` of `w`. -/
theorem parent_child_comm_entry (v : Word (Child b)) (c d : Child b) :
    ((GEnd.comm (embStar v lapMat) (embStar (c :: v) lapMat)).app (pointPot (d :: c :: v))).fn v = 𝟙 := by
  have hg : ∀ z : LV b, embFn (c :: v) lapMat (pt (d :: c :: v)) (embed v z) = dV (LV.leaf c) z * -𝟙 := by
    intro z
    cases z with
    | center =>
      show embFn (c :: v) lapMat (pt (d :: c :: v)) v = _
      rw [embFn_off _ _ (parent_off_child_star v c), dV_leaf_center, zero_mul]
    | leaf e =>
      match Child.decEq e c with
      | isTrue h =>
        rw [h, dV_self, one_mul]
        show embFn (c :: v) lapMat (pt (embed (c :: v) (LV.leaf d))) (embed (c :: v) LV.center) = -𝟙
        rw [embFn_embed, sumV_mul_pt_embed]
        exact lapMat_center_leaf d
      | isFalse h =>
        show embFn (c :: v) lapMat (pt (d :: c :: v)) (e :: v) = _
        rw [embFn_off _ _ (sibling_off_child_star v h), dV_ne (fun e' => h (LV.leaf_injective e')),
          zero_mul]
  show embFn v lapMat (embFn (c :: v) lapMat (pt (d :: c :: v))) (embed v LV.center) +
      -embFn (c :: v) lapMat (embFn v lapMat (pt (d :: c :: v))) v = 𝟙
  rw [embFn_off (x := v) _ _ (parent_off_child_star v c), neg_zero, add_zero, embFn_embed,
    sumV_congr (g := fun z => dV (LV.leaf c) z * (lapMat LV.center z * -𝟙)) (fun z => by
      rw [hg z, mul_left_comm]), sumV_dV, lapMat_center_leaf, neg_mul_neg, one_mul]

/-- **The global algebra contains nontrivial interactions of distinct local regions**: for every
arity with a child `c` (`b ≥ 1`) the embedded Kirchhoff operators of adjacent stars do not
commute. -/
theorem parent_child_comm_ne (v : Word (Child b)) (c : Child b) :
    ¬ Eqv (GEnd.comm (embStar v lapMat) (embStar (c :: v) lapMat)) zero := fun h =>
  one_ne_zero' ((parent_child_comm_entry v c c).symm.trans (h _ v))

/-! ## §13: finite coordinate sets and zero extension -/

/-- **Zero extension** of a matrix `M` on the finite address list `S`:
`(matExt S M f)(x) = [x ∈ S] Σ_{y ∈ S} M(x, y) f(y)`. -/
def matExt (S : List (Word (Child b))) (M : Word (Child b) → Word (Child b) → QStar) : GEnd b where
  app := fun f => ⟨fun x => ind (memB x S) * sumL S (fun y => M x y * f.fn y), S,
    fun x hx => by
      show ind (memB x S) * sumL S (fun y => M x y * f.fn y) = 𝟘
      rw [memB_false hx, ind_false, zero_mul]⟩
  congr := fun f g h x => congrArg (ind (memB x S) * ·) (sumL_congr fun y _ => by rw [h y])
  map_add := fun f g x => by
    show ind (memB x S) * sumL S (fun y => M x y * (f.fn y + g.fn y)) =
      ind (memB x S) * sumL S (fun y => M x y * f.fn y) + ind (memB x S) * sumL S (fun y => M x y * g.fn y)
    rw [← left_distrib, ← sumL_add]
    exact congrArg (ind (memB x S) * ·) (sumL_congr fun y _ => left_distrib _ _ _)
  map_smul := fun a f x => by
    show ind (memB x S) * sumL S (fun y => M x y * (a * f.fn y)) =
      a * (ind (memB x S) * sumL S (fun y => M x y * f.fn y))
    rw [mul_left_comm a, ← sumL_mul_left S a]
    exact congrArg (ind (memB x S) * ·) (sumL_congr fun y _ => mul_left_comm _ _ _)

theorem matExt_fn (S : List (Word (Child b))) (M : Word (Child b) → Word (Child b) → QStar)
    (f : FinPot b) (x : Word (Child b)) :
    ((matExt S M).app f).fn x = ind (memB x S) * sumL S (fun y => M x y * f.fn y) := rfl

/-- **F1.** Zero extension preserves addition. -/
theorem matExt_add (S : List (Word (Child b))) (M N : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt S (fun x y => M x y + N x y)) (add (matExt S M) (matExt S N)) := fun f x => by
  show ind (memB x S) * sumL S (fun y => (M x y + N x y) * f.fn y) =
    ind (memB x S) * sumL S (fun y => M x y * f.fn y) + ind (memB x S) * sumL S (fun y => N x y * f.fn y)
  rw [← left_distrib, ← sumL_add]
  exact congrArg (ind (memB x S) * ·) (sumL_congr fun y _ => right_distrib _ _ _)

theorem matExt_smul (S : List (Word (Child b))) (a : QStar) (M : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt S (fun x y => a * M x y)) (smul a (matExt S M)) := fun f x => by
  show ind (memB x S) * sumL S (fun y => a * M x y * f.fn y) =
    a * (ind (memB x S) * sumL S (fun y => M x y * f.fn y))
  rw [mul_left_comm a, ← sumL_mul_left S a]
  exact congrArg (ind (memB x S) * ·) (sumL_congr fun y _ => mul_assoc _ _ _)

/-- The matrix product over the finite list `S`. -/
def matMulL (S : List (Word (Child b))) (M N : Word (Child b) → Word (Child b) → QStar)
    (x y : Word (Child b)) : QStar := sumL S (fun z => M x z * N z y)

/-- **F2.** Zero extension preserves multiplication. -/
theorem matExt_mul (S : List (Word (Child b))) (M N : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt S (matMulL S M N)) (comp (matExt S M) (matExt S N)) := fun f x => by
  show ind (memB x S) * sumL S (fun y => matMulL S M N x y * f.fn y) =
    ind (memB x S) * sumL S (fun z => M x z * (ind (memB z S) * sumL S (fun y => N z y * f.fn y)))
  refine congrArg (ind (memB x S) * ·) ?_
  rw [sumL_congr (f := fun z => M x z * (ind (memB z S) * sumL S (fun y => N z y * f.fn y)))
    (g := fun z => sumL S (fun y => M x z * (N z y * f.fn y))) (fun z hz => by
    show M x z * (ind (memB z S) * sumL S (fun y => N z y * f.fn y)) = sumL S (fun y => M x z * (N z y * f.fn y))
    rw [memB_true hz, ind_true, one_mul, ← sumL_mul_left]), sumL_swap]
  refine sumL_congr fun y _ => ?_
  unfold matMulL
  rw [← sumL_mul_right]
  exact sumL_congr fun z _ => mul_assoc _ _ _

/-- **F3.** Matrix entries on `S` are preserved. -/
theorem matExt_entry {S : List (Word (Child b))} (hS : NodupL S) (M : Word (Child b) → Word (Child b) → QStar)
    {x y : Word (Child b)} (hx : InL x S) (hy : InL y S) : ent (matExt S M) x y = M x y := by
  show ind (memB x S) * sumL S (fun y' => M x y' * pt y y') = M x y
  rw [memB_true hx, ind_true, one_mul]
  exact sumL_mul_pt hS hy (M x)

/-- **F3.** Zero extension is injective on matrices over `S`. -/
theorem matExt_injective {S : List (Word (Child b))} (hS : NodupL S)
    {M N : Word (Child b) → Word (Child b) → QStar} (h : Eqv (matExt S M) (matExt S N)) :
    ∀ x y, InL x S → InL y S → M x y = N x y := fun x y hx hy => by
  rw [← matExt_entry hS M hx hy, ← matExt_entry hS N hx hy]
  exact h _ _

/-- The restriction of a matrix to `S × S` (zero elsewhere). -/
def restr (S : List (Word (Child b))) (M : Word (Child b) → Word (Child b) → QStar)
    (x y : Word (Child b)) : QStar := ind (memB x S) * (ind (memB y S) * M x y)

/-- **F4.** Compatibility under enlargement: for `S ⊆ T`, the zero extension over `T` of the
restriction to `S` is the zero extension over `S`. -/
theorem matExt_enlarge {S T : List (Word (Child b))} (hS : NodupL S) (hT : NodupL T)
    (hST : ∀ x, InL x S → InL x T) (M : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt T (restr S M)) (matExt S M) := fun f x => by
  show ind (memB x T) * sumL T (fun y => restr S M x y * f.fn y) =
    ind (memB x S) * sumL S (fun y => M x y * f.fn y)
  have e1 : sumL T (fun y => restr S M x y * f.fn y) =
      ind (memB x S) * sumL T (fun y => ind (memB y S) * (M x y * f.fn y)) := by
    rw [← sumL_mul_left]
    refine sumL_congr fun y _ => ?_
    unfold restr
    rw [mul_assoc, mul_assoc]
  have e2 : sumL T (fun y => ind (memB y S) * (M x y * f.fn y)) = sumL S (fun y => M x y * f.fn y) := by
    rw [← sumL_sub_carrier hS hT hST (fun y _ hy => by rw [memB_false hy, ind_false, zero_mul])]
    exact sumL_congr fun y hy => by rw [memB_true hy, ind_true, one_mul]
  rw [e1, e2]
  cases h : memB x S with
  | true => rw [memB_true (hST x ((memB_iff x S).mp h)), ind_true, one_mul]
  | false => rw [ind_false, zero_mul, mul_zero]

/-- **Direct system (§14)**: the connecting maps (zero extension of the restriction to a smaller
coordinate list) preserve multiplication: for `S ⊆ T`,
`ext_T(restr_S(M ·_S N)) = ext_T(restr_S M) ∘ ext_T(restr_S N)`. -/
theorem direct_system_mul {S T : List (Word (Child b))} (hS : NodupL S) (hT : NodupL T)
    (hST : ∀ x, InL x S → InL x T) (M N : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt T (restr S (matMulL S M N))) (comp (matExt T (restr S M)) (matExt T (restr S N))) :=
  Eqv.trans (matExt_enlarge hS hT hST _) (Eqv.trans (matExt_mul S M N)
    (comp_congr (matExt_enlarge hS hT hST M).symm (matExt_enlarge hS hT hST N).symm))

theorem direct_system_add {S T : List (Word (Child b))} (hS : NodupL S) (hT : NodupL T)
    (hST : ∀ x, InL x S → InL x T) (M N : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt T (restr S (fun x y => M x y + N x y))) (add (matExt T (restr S M)) (matExt T (restr S N))) :=
  Eqv.trans (matExt_enlarge hS hT hST _) (Eqv.trans (matExt_add S M N)
    (add_congr (matExt_enlarge hS hT hST M).symm (matExt_enlarge hS hT hST N).symm))

/-- The identity matrix on addresses. -/
def idM (x y : Word (Child b)) : QStar := pt x y

/-- **F5.** The image of the local identity is the coordinate projection `P_S`. -/
theorem matExt_one {S : List (Word (Child b))} (hS : NodupL S) : Eqv (matExt S idM) (projS S) :=
  fun f x => by
    show ind (memB x S) * sumL S (fun y => pt x y * f.fn y) = ind (memB x S) * f.fn x
    rw [sumL_pt hS x f.fn, ← mul_assoc, ind_mul_self]

/-! ## §19: compression versus zero extension -/

/-- **Compression** `P_S A P_S`. -/
def compress (S : List (Word (Child b))) (A : GEnd b) : GEnd b := comp (projS S) (comp A (projS S))

/-- The complementary projection `1 − P_S`. -/
def coproj (S : List (Word (Child b))) : GEnd b := sub id (projS S)

theorem id_split (S : List (Word (Child b))) : Eqv id (add (projS S) (coproj S)) := fun f x => by
  show f.fn x = ind (memB x S) * f.fn x + (f.fn x + -(ind (memB x S) * f.fn x))
  rw [add_left_comm, add_neg_cancel, add_zero]

/-- Compression is linear. -/
theorem compress_add (S : List (Word (Child b))) (A B : GEnd b) :
    Eqv (compress S (add A B)) (add (compress S A) (compress S B)) := fun _ _ => left_distrib _ _ _

/-- **Compression is a left inverse of zero extension**. -/
theorem compress_matExt (S : List (Word (Child b))) (M : Word (Child b) → Word (Child b) → QStar) :
    Eqv (compress S (matExt S M)) (matExt S M) := fun f x => by
  show ind (memB x S) * (ind (memB x S) * sumL S (fun y => M x y * (ind (memB y S) * f.fn y))) =
    ind (memB x S) * sumL S (fun y => M x y * f.fn y)
  rw [← mul_assoc, ind_mul_self]
  exact congrArg (ind (memB x S) * ·) (sumL_congr fun y hy => by rw [memB_true hy, ind_true, one_mul])

/-- **Exact compression defect**: `P(AB)P = (PAP)(PBP) + P A (1 − P) B P` — the difference is the
transition through the complementary coordinates. -/
theorem compress_defect (S : List (Word (Child b))) (A B : GEnd b) :
    Eqv (compress S (comp A B))
      (add (comp (compress S A) (compress S B)) (comp (projS S) (comp A (comp (coproj S) (comp B (projS S)))))) := by
  have h1 : Eqv (comp (projS S) (comp A (comp id (comp B (projS S)))))
      (comp (projS S) (comp A (comp (add (projS S) (coproj S)) (comp B (projS S))))) :=
    comp_congr (Eqv.refl _) (comp_congr (Eqv.refl A) (comp_congr (id_split S) (Eqv.refl _)))
  have h2 : Eqv (comp A (comp (add (projS S) (coproj S)) (comp B (projS S))))
      (add (comp A (comp (projS S) (comp B (projS S)))) (comp A (comp (coproj S) (comp B (projS S))))) :=
    Eqv.trans (comp_congr (Eqv.refl A) (add_comp _ _ _)) (comp_add A _ _)
  have h3 := comp_add (projS S) (comp A (comp (projS S) (comp B (projS S))))
    (comp A (comp (coproj S) (comp B (projS S))))
  refine Eqv.trans (fun u x => h1 u x) (Eqv.trans (comp_congr (Eqv.refl (projS S)) h2)
    (Eqv.trans h3 (add_congr (fun u x => ?_) (Eqv.refl _))))
  exact (projS S).congr _ _ (A.congr _ _ (fun y => (projS_idem S _ y).symm)) x

/-- The local matrix unit `E_{p q}`. -/
def unitM (p q : LV b) : Op b := fun u w => dV p u * dV q w

theorem embFn_unit (v : Word (Child b)) (p q : LV b) (f : Word (Child b) → QStar) (u : LV b) :
    embFn v (unitM p q) f (embed v u) = dV p u * f (embed v q) := by
  rw [embFn_embed, sumV_congr (f := fun w => unitM p q u w * f (embed v w))
    (g := fun w => dV p u * (dV q w * f (embed v w))) (fun w => mul_assoc _ _ _),
    sumV_mul_left, sumV_dV]

/-- **Compression is not multiplicative** (`b ≥ 1`): with `S = {root}`, `A = E_{[c],root}` and
`B = E_{root,[c]}` (embedded at the root star, on the two adjacent addresses `[]`, `[c]`),
`P(BA)P δ_root = δ_root` whereas `(PBP)(PAP) δ_root = 0`. -/
theorem compress_not_mul (c : Child b) :
    ¬ Eqv (compress [[]] (comp (embStar [] (unitM LV.center (LV.leaf c))) (embStar [] (unitM (LV.leaf c) LV.center))))
      (comp (compress [[]] (embStar [] (unitM LV.center (LV.leaf c))))
        (compress [[]] (embStar [] (unitM (LV.leaf c) LV.center)))) := fun h => by
  have hr : memB ([] : Word (Child b)) [[]] = true := memB_true (Or.inl rfl)
  have hc : memB ([c] : Word (Child b)) [[]] = false :=
    memB_false (fun h' => match h' with | Or.inl e => nomatch e | Or.inr f => f)
  have e := h (pointPot []) []
  have hl : ((compress [[]] (comp (embStar [] (unitM LV.center (LV.leaf c)))
      (embStar [] (unitM (LV.leaf c) LV.center)))).app (pointPot [])).fn [] = 𝟙 := by
    show ind (memB [] [[]]) * embFn [] (unitM LV.center (LV.leaf c))
      (embFn [] (unitM (LV.leaf c) LV.center) (fun y => ind (memB y [[]]) * pt [] y)) (embed [] LV.center) = 𝟙
    rw [embFn_unit, dV_self]
    show ind (memB [] [[]]) * (𝟙 * embFn [] (unitM (LV.leaf c) LV.center)
      (fun y => ind (memB y [[]]) * pt [] y) (embed [] (LV.leaf c))) = 𝟙
    rw [embFn_unit, dV_self]
    show ind (memB [] [[]]) * (𝟙 * (𝟙 * (ind (memB [] [[]]) * pt [] []))) = 𝟙
    rw [hr, ind_true, pt_self, one_mul, one_mul, one_mul, one_mul]
  have hrr : ((comp (compress [[]] (embStar [] (unitM LV.center (LV.leaf c))))
      (compress [[]] (embStar [] (unitM (LV.leaf c) LV.center)))).app (pointPot [])).fn [] = 𝟘 := by
    show ind (memB [] [[]]) * embFn [] (unitM LV.center (LV.leaf c))
      (fun x => ind (memB x [[]]) * (ind (memB x [[]]) * embFn [] (unitM (LV.leaf c) LV.center)
        (fun y => ind (memB y [[]]) * pt [] y) x)) (embed [] LV.center) = 𝟘
    rw [embFn_unit]
    show ind (memB [] [[]]) * (dV LV.center LV.center * (ind (memB [c] [[]]) * (ind (memB [c] [[]]) *
      embFn [] (unitM (LV.leaf c) LV.center) (fun y => ind (memB y [[]]) * pt [] y) [c]))) = 𝟘
    rw [hc, ind_false, zero_mul, mul_zero, mul_zero]
  exact one_ne_zero' (hl.symm.trans (e.trans hrr))

end GlobalOp

end LocalStar
end
