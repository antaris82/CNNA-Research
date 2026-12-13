module

public import LocalStar.TreeSchur
public import LocalStar.TwoStarSchur

@[expose] public section

/-!
# Task 03 — B6. Specialization to the Task 01 one-star and two-star constructions

* `starTree v` — the outward star at `v` as a finite addressed subtree (anchor `v`, any `b`).
  `lapT_starTree` — via the assembly theorem, its Kirchhoff operator is the single restricted
  star; `lapT_starTree_embed` — on the local addresses it is the Task 01 matrix `lapMat`.
* `twoStarTree v c` — the union of the outward stars at `v` and `w = c :: v` as a finite
  addressed subtree.  `twoStar_edges_iff` — its inherited edges are exactly the union edges of
  `LocalStar.TwoStar`; `lapT_twoStar_eq_K1` — **entrywise correspondence** `L_T = K₁` on the
  union addresses (`uembed`), proved through the edge lists (no competing two-star Laplacian);
  `lapT_twoStar_assembly` — the assembly theorem reduces to the two stars;
  `starT_twoStar_left/right` — the restricted stars are `L_left` and `L_right`.
  `K1_eq_add_via_assembly` — **`K₁ = L_left + L_right` recovered** from the general assembly.
* `twoStar_pivot` — the shared-vertex pivot of `L_T` is `b + 1`;
  `twoStar_shared_elim` — the DtN response after eliminating `w` is `K₂`;
  `twoStar_clique` — induced pair conductance `1/(b+1)`; `starTree_center_elim` — eliminating the
  center of an isolated star (`b ≥ 1`) gives pair conductance `1/b`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

theorem sumL_mapL {α β : Type} (f : α → β) (l : List α) (g : β → QStar) :
    sumL (mapL f l) g = sumL l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show g (f a) + sumL (mapL f l) g = g (f a) + sumL l (fun a => g (f a))
    rw [ih]

theorem inL_children (v x : Word (Child b)) :
    InL x (mapL (fun c => c :: v) (Child.enum b)) ↔ ∃ c, x = c :: v := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := inL_mapL_inv h
    exact ⟨c, hc⟩
  · intro ⟨c, hc⟩
    rw [hc]
    exact inL_mapL (fun c => c :: v) (Child.mem_enum b c)

theorem nodup_children (v : Word (Child b)) : NodupL (mapL (fun c => c :: v) (Child.enum b)) :=
  nodup_mapL_inj _ (fun _ _ h => (List.cons.inj h).1) _ (Child.nodup_enum b)

theorem pt_eq_delta (d e : Child b) : pt d e = delta d 𝟙 e := by
  match Child.decEq e d with
  | isTrue h => rw [h, pt_self, delta_self]
  | isFalse h => rw [pt_ne h, delta_ne 𝟙 h]

theorem word_ne_ggchild (v : Word (Child b)) (d e c : Child b) : v ≠ d :: e :: c :: v :=
  fun h => appL_cons_ne [d, e] c v h.symm

/-! ## The one-star subtree -/

/-- The outward star at `v` as a finite addressed subtree (anchor `v`). -/
def starTree (v : Word (Child b)) : FTree b where
  anchor := v
  verts := v :: mapL (fun c => c :: v) (Child.enum b)
  nodup := ⟨fun h => by
    obtain ⟨c, hc⟩ := (inL_children v v).mp h
    exact word_ne_child v c hc, nodup_children v⟩
  anchor_mem := Or.inl rfl
  desc := fun x hx => by
    cases hx with
    | inl e => rw [e]; exact Word.isDesc_refl v
    | inr h =>
      obtain ⟨c, hc⟩ := (inL_children v x).mp h
      rw [hc]; exact Word.isDesc_cons c (Word.isDesc_refl v)
  closed := fun c p hx hne => by
    cases hx with
    | inl e => exact absurd e hne
    | inr h =>
      obtain ⟨d, hd⟩ := (inL_children v _).mp h
      rw [(List.cons.inj hd).2]
      exact Or.inl rfl

theorem starTree_no_grandchild (v : Word (Child b)) (c d : Child b) :
    ¬ InL (d :: c :: v) (starTree v).verts := by
  intro h
  cases h with
  | inl e => exact word_ne_grandchild v d c e.symm
  | inr h =>
    obtain ⟨f, hf⟩ := (inL_children v _).mp h
    exact word_ne_child v c (List.cons.inj hf).2.symm

/-- **One-star assembly**: the Kirchhoff operator of the star subtree is the single restricted
outward star at its center (the leaf stars contribute nothing). -/
theorem lapT_starTree (v x y : Word (Child b)) :
    lapT (starTree v) x y = starT (starTree v) v x y := by
  rw [lapT_assembly]
  show starT (starTree v) v x y + sumL (mapL (fun c => c :: v) (Child.enum b))
    (fun z => starT (starTree v) z x y) = _
  rw [sumL_mapL, sumL_eq_zero (fun c _ => starT_leaf (starTree v)
    (fun d => starTree_no_grandchild v c d) x y), add_zero]

theorem inc_edgeTo_embed (v : Word (Child b)) (c : Child b) (u : LV b) :
    FTree.inc (Word.edgeTo v c) (embed v u) = incVec c u := by
  cases u with
  | center =>
    show pt (c :: v) v + -pt v v = _
    rw [pt_ne (word_ne_child v c), pt_self, zero_add, incVec_center]
  | leaf j =>
    show pt (c :: v) (j :: v) + -pt v (j :: v) = _
    rw [pt_cons_cons, pt_self, one_mul, pt_ne (fun h => word_ne_child v j h.symm), neg_zero, add_zero,
      incVec_leaf, pt_eq_delta]

theorem respR_true_eq_lapMat (u w : LV b) : respR (fun _ => true) u w = lapMat u w := by
  cases u with
  | center =>
    cases w with
    | center =>
      show card b (fun _ => true) = _
      rw [card_eq_sum, lapMat_center_center]
      exact sumC_one b
    | leaf j => rw [lapMat_center_leaf]; rfl
  | leaf i =>
    cases w with
    | center => rw [lapMat_leaf_center]; rfl
    | leaf j => rw [lapMat_leaf_leaf]; exact one_mul _

/-- **One-star correspondence**: on the local addresses the subtree Kirchhoff operator is the
Task 01 star matrix `lapMat`. -/
theorem lapT_starTree_embed (v : Word (Child b)) (u w : LV b) :
    lapT (starTree v) (embed v u) (embed v w) = lapMat u w := by
  rw [lapT_starTree, ← respR_true_eq_lapMat, respR_outer]
  refine sumC_congr fun c => ?_
  show ind (memB (c :: v) (starTree v).verts) * (𝟙 * (FTree.inc (Word.edgeTo v c) (embed v u) *
    FTree.inc (Word.edgeTo v c) (embed v w))) = _
  rw [memB_true (a := c :: v) (l := (starTree v).verts) (Or.inr ((inL_children v _).mpr ⟨c, rfl⟩)),
    one_mul, inc_edgeTo_embed,
    inc_edgeTo_embed]

/-! ## The two-star subtree -/

/-- The union of the outward stars at `v` and `c :: v` as a finite addressed subtree. -/
def twoStarTree (v : Word (Child b)) (c : Child b) : FTree b where
  anchor := v
  verts := v :: appL (mapL (fun d => d :: v) (Child.enum b)) (mapL (fun e => e :: c :: v) (Child.enum b))
  nodup := by
    refine ⟨fun h => ?_, nodup_appL_of_disj _ _ (nodup_children v) (nodup_children (c :: v))
      (fun x h1 h2 => ?_)⟩
    · cases inL_appL_cases _ _ h with
      | inl h1 =>
        obtain ⟨d, hd⟩ := (inL_children v v).mp h1
        exact word_ne_child v d hd
      | inr h2 =>
        obtain ⟨e, he⟩ := (inL_children (c :: v) v).mp h2
        exact word_ne_grandchild v e c he
    · obtain ⟨d, hd⟩ := (inL_children v x).mp h1
      obtain ⟨e, he⟩ := (inL_children (c :: v) x).mp h2
      rw [hd] at he
      exact word_ne_child v c (List.cons.inj he).2
  anchor_mem := Or.inl rfl
  desc := fun x hx => by
    cases hx with
    | inl e => rw [e]; exact Word.isDesc_refl v
    | inr h =>
      cases inL_appL_cases _ _ h with
      | inl h1 =>
        obtain ⟨d, hd⟩ := (inL_children v x).mp h1
        rw [hd]; exact Word.isDesc_cons d (Word.isDesc_refl v)
      | inr h2 =>
        obtain ⟨e, he⟩ := (inL_children (c :: v) x).mp h2
        rw [he]; exact Word.isDesc_cons e (Word.isDesc_cons c (Word.isDesc_refl v))
  closed := fun c' p hx hne => by
    cases hx with
    | inl e => exact absurd e hne
    | inr h =>
      cases inL_appL_cases _ _ h with
      | inl h1 =>
        obtain ⟨d, hd⟩ := (inL_children v _).mp h1
        rw [(List.cons.inj hd).2]
        exact Or.inl rfl
      | inr h2 =>
        obtain ⟨e, he⟩ := (inL_children (c :: v) _).mp h2
        rw [(List.cons.inj he).2]
        exact Or.inr (inL_appL_left _ ((inL_children v _).mpr ⟨c, rfl⟩))

theorem twoStar_mem_iff (v : Word (Child b)) (c : Child b) (x : Word (Child b)) :
    InL x (twoStarTree v c).verts ↔ x = v ∨ (∃ d, x = d :: v) ∨ (∃ e, x = e :: c :: v) := by
  constructor
  · intro hx
    cases hx with
    | inl e => exact Or.inl e
    | inr h =>
      cases inL_appL_cases _ _ h with
      | inl h1 => exact Or.inr (Or.inl ((inL_children v x).mp h1))
      | inr h2 => exact Or.inr (Or.inr ((inL_children (c :: v) x).mp h2))
  · intro h
    cases h with
    | inl e => exact Or.inl e
    | inr h =>
      cases h with
      | inl h1 => exact Or.inr (inL_appL_left _ ((inL_children v x).mpr h1))
      | inr h2 => exact Or.inr (inL_appL_right _ ((inL_children (c :: v) x).mpr h2))

/-- The union addresses are exactly the vertices of the two-star subtree. -/
theorem twoStar_uembed_mem (v : Word (Child b)) (c : Child b) (z : UV b) :
    InL (uembed v c z) (twoStarTree v c).verts := by
  rw [twoStar_mem_iff]
  cases z with
  | left => exact Or.inl rfl
  | mid d => exact Or.inr (Or.inl ⟨d, rfl⟩)
  | right e => exact Or.inr (Or.inr ⟨e, rfl⟩)

theorem twoStar_mem_uembed (v : Word (Child b)) (c : Child b) {x : Word (Child b)}
    (hx : InL x (twoStarTree v c).verts) : ∃ z, uembed v c z = x := by
  cases (twoStar_mem_iff v c x).mp hx with
  | inl e => exact ⟨UV.left, e.symm⟩
  | inr h =>
    cases h with
    | inl h1 => obtain ⟨d, hd⟩ := h1; exact ⟨UV.mid d, hd.symm⟩
    | inr h2 => obtain ⟨e, he⟩ := h2; exact ⟨UV.right e, he.symm⟩

/-- **The inherited edges of the two-star subtree are exactly the union edges** of the two
stars (`LocalStar.TwoStar.unionEdges`). -/
theorem twoStar_edges_iff (v : Word (Child b)) (c : Child b) (e : Word.Edge (Child b)) :
    InL e (twoStarTree v c).edges ↔ InL e (unionEdges v c) := by
  rw [mem_edges_iff, mem_unionEdges_iff]
  constructor
  · intro ⟨hp, hc⟩
    rw [e.incid] at hc
    cases (twoStar_mem_iff v c _).mp hp with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h1 =>
        obtain ⟨d, hd⟩ := h1
        rw [hd] at hc
        cases (twoStar_mem_iff v c _).mp hc with
        | inl h' => exact absurd h'.symm (word_ne_grandchild v e.sym d)
        | inr h' =>
          cases h' with
          | inl h'' =>
            obtain ⟨f, hf⟩ := h''
            exact absurd (List.cons.inj hf).2 (fun h => word_ne_child v d h.symm)
          | inr h'' =>
            obtain ⟨f, hf⟩ := h''
            have hdc : d :: v = c :: v := (List.cons.inj hf).2
            exact Or.inr (hd.trans hdc)
      | inr h2 =>
        obtain ⟨f, hf⟩ := h2
        rw [hf] at hc
        cases (twoStar_mem_iff v c _).mp hc with
        | inl h' => exact absurd h'.symm (word_ne_ggchild v e.sym f c)
        | inr h' =>
          cases h' with
          | inl h'' =>
            obtain ⟨g, hg⟩ := h''
            exact absurd (List.cons.inj hg).2.symm (word_ne_grandchild v f c)
          | inr h'' =>
            obtain ⟨g, hg⟩ := h''
            exact absurd (List.cons.inj hg).2.symm (word_ne_child (c :: v) f)
  · intro h
    cases h with
    | inl h1 =>
      have hp : e.parent = v := h1
      refine ⟨by rw [hp]; exact Or.inl rfl, ?_⟩
      rw [e.incid, hp]
      exact (twoStar_mem_iff v c _).mpr (Or.inr (Or.inl ⟨e.sym, rfl⟩))
    | inr h2 =>
      have hp : e.parent = c :: v := h2
      refine ⟨by rw [hp]; exact (twoStar_mem_iff v c _).mpr (Or.inr (Or.inl ⟨c, rfl⟩)), ?_⟩
      rw [e.incid, hp]
      exact (twoStar_mem_iff v c _).mpr (Or.inr (Or.inr ⟨e.sym, rfl⟩))

/-- Ambient incidence of a union edge, read on union addresses, is the union incidence. -/
theorem inc_uedge (v : Word (Child b)) (c : Child b) (e : UE b) (x : UV b) :
    FTree.inc (uedge v c e) (uembed v c x) = LocalStar.inc c e x := by
  cases e with
  | l d =>
    cases x with
    | left =>
      show pt (d :: v) v + -pt v v = -𝟙
      rw [pt_ne (word_ne_child v d), pt_self, zero_add]
    | mid f =>
      show pt (d :: v) (f :: v) + -pt v (f :: v) = delta d 𝟙 f
      rw [pt_cons_cons, pt_self, one_mul, pt_ne (fun h => word_ne_child v f h.symm), neg_zero,
        add_zero, pt_eq_delta]
    | right f =>
      show pt (d :: v) (f :: c :: v) + -pt v (f :: c :: v) = 𝟘
      rw [pt_cons_cons, pt_ne (fun h => word_ne_child v c h.symm), zero_mul,
        pt_ne (fun h => word_ne_grandchild v f c h.symm), neg_zero, add_zero]
  | r d =>
    cases x with
    | left =>
      show pt (d :: c :: v) v + -pt (c :: v) v = 𝟘
      rw [pt_ne (word_ne_grandchild v d c), pt_ne (word_ne_child v c), neg_zero, add_zero]
    | mid f =>
      show pt (d :: c :: v) (f :: v) + -pt (c :: v) (f :: v) = -delta c 𝟙 f
      rw [pt_cons_cons, pt_ne (word_ne_child v c), zero_mul, zero_add, pt_cons_cons, pt_self, one_mul,
        pt_eq_delta]
    | right f =>
      show pt (d :: c :: v) (f :: c :: v) + -pt (c :: v) (f :: c :: v) = delta d 𝟙 f
      rw [pt_cons_cons, pt_self, one_mul, pt_ne (fun h => word_ne_child (c :: v) f h.symm), neg_zero,
        add_zero, pt_eq_delta]

/-- **Entrywise correspondence `L_T = K₁`** between the general subtree Kirchhoff operator of the
two-star subtree and the Task 01 two-star Laplacian, on the union addresses. -/
theorem lapT_twoStar_eq_K1 (v : Word (Child b)) (c : Child b) (x y : UV b) :
    lapT (twoStarTree v c) (uembed v c x) (uembed v c y) = K1 c x y := by
  unfold lapT
  rw [sumL_perm (edges_nodup _) (unionEdges_nodup v c) (twoStar_edges_iff v c), ← mapL_uedge_ueEnum,
    sumL_mapL]
  unfold ueEnum
  rw [sumL_appL, sumL_mapL, sumL_mapL, ← sumC_eq_sumL, ← sumC_eq_sumL]
  have hl : ∀ d, conductance * (FTree.inc (uedge v c (UE.l d)) (uembed v c x) *
      FTree.inc (uedge v c (UE.l d)) (uembed v c y)) =
      ind true * (conductance * (LocalStar.inc c (UE.l d) x * LocalStar.inc c (UE.l d) y)) :=
    fun d => by rw [inc_uedge, inc_uedge]; exact (one_mul _).symm
  have hr : ∀ d, conductance * (FTree.inc (uedge v c (UE.r d)) (uembed v c x) *
      FTree.inc (uedge v c (UE.r d)) (uembed v c y)) =
      ind true * (conductance * (LocalStar.inc c (UE.r d) x * LocalStar.inc c (UE.r d) y)) :=
    fun d => by rw [inc_uedge, inc_uedge]; exact (one_mul _).symm
  have add_congr : ∀ {a a' c c' : QStar}, a = a' → c = c' → a + c = a' + c' :=
    fun h1 h2 => by rw [h1, h2]
  exact add_congr (sumC_congr hl) (sumC_congr hr)

theorem twoStar_leaf_star (v : Word (Child b)) (c e : Child b) :
    ∀ f, ¬ InL (f :: e :: c :: v) (twoStarTree v c).verts := by
  intro f h
  cases (twoStar_mem_iff v c _).mp h with
  | inl h' => exact word_ne_ggchild v f e c h'.symm
  | inr h' =>
    cases h' with
    | inl h'' =>
      obtain ⟨g, hg⟩ := h''
      exact word_ne_grandchild v e c (List.cons.inj hg).2.symm
    | inr h'' =>
      obtain ⟨g, hg⟩ := h''
      exact word_ne_child (c :: v) e (List.cons.inj hg).2.symm

theorem twoStar_mid_star (v : Word (Child b)) {c d : Child b} (hd : d ≠ c) :
    ∀ f, ¬ InL (f :: d :: v) (twoStarTree v c).verts := by
  intro f h
  cases (twoStar_mem_iff v c _).mp h with
  | inl h' => exact word_ne_grandchild v f d h'.symm
  | inr h' =>
    cases h' with
    | inl h'' =>
      obtain ⟨g, hg⟩ := h''
      exact word_ne_child v d (List.cons.inj hg).2.symm
    | inr h'' =>
      obtain ⟨g, hg⟩ := h''
      exact hd (List.cons.inj (List.cons.inj hg).2).1

/-- **Two-star assembly**: only the stars centered at `v` and at `w = c :: v` contribute. -/
theorem lapT_twoStar_assembly (v : Word (Child b)) (c : Child b) (x y : Word (Child b)) :
    lapT (twoStarTree v c) x y = starT (twoStarTree v c) v x y + starT (twoStarTree v c) (c :: v) x y := by
  rw [lapT_assembly]
  show starT (twoStarTree v c) v x y + sumL (appL (mapL (fun d => d :: v) (Child.enum b))
    (mapL (fun e => e :: c :: v) (Child.enum b))) (fun z => starT (twoStarTree v c) z x y) = _
  rw [sumL_appL, sumL_mapL, sumL_mapL, sumL_eq_zero (fun e _ => starT_leaf _ (twoStar_leaf_star v c e) x y),
    add_zero, ← sumC_eq_sumL, sumC_single c (fun d hd => starT_leaf _ (twoStar_mid_star v hd) x y)]

/-- The restricted star at `v` is `L_left` on the union addresses. -/
theorem starT_twoStar_left (v : Word (Child b)) (c : Child b) (x y : UV b) :
    starT (twoStarTree v c) v (uembed v c x) (uembed v c y) = Lleft c x y := by
  have e : Lleft c x y = sumC b (fun d => ind true * (conductance * (LocalStar.inc c (UE.l d) x *
      LocalStar.inc c (UE.l d) y))) + sumC b (fun d => ind false * (conductance *
      (LocalStar.inc c (UE.r d) x * LocalStar.inc c (UE.r d) y))) := rfl
  rw [e, sumC_eq_zero (f := fun d => ind false * (conductance *
      (LocalStar.inc c (UE.r d) x * LocalStar.inc c (UE.r d) y))) (fun d => zero_mul _), add_zero]
  unfold starT
  refine sumC_congr fun d => ?_
  show ind (memB (d :: v) (twoStarTree v c).verts) * (conductance *
    (FTree.inc (uedge v c (UE.l d)) (uembed v c x) * FTree.inc (uedge v c (UE.l d)) (uembed v c y))) = _
  rw [memB_true ((twoStar_mem_iff v c _).mpr (Or.inr (Or.inl ⟨d, rfl⟩))), inc_uedge, inc_uedge]

/-- The restricted star at `w = c :: v` is `L_right` on the union addresses. -/
theorem starT_twoStar_right (v : Word (Child b)) (c : Child b) (x y : UV b) :
    starT (twoStarTree v c) (c :: v) (uembed v c x) (uembed v c y) = Lright c x y := by
  have e : Lright c x y = sumC b (fun d => ind false * (conductance * (LocalStar.inc c (UE.l d) x *
      LocalStar.inc c (UE.l d) y))) + sumC b (fun d => ind true * (conductance *
      (LocalStar.inc c (UE.r d) x * LocalStar.inc c (UE.r d) y))) := rfl
  rw [e, sumC_eq_zero (f := fun d => ind false * (conductance *
      (LocalStar.inc c (UE.l d) x * LocalStar.inc c (UE.l d) y))) (fun d => zero_mul _), zero_add]
  unfold starT
  refine sumC_congr fun d => ?_
  show ind (memB (d :: c :: v) (twoStarTree v c).verts) * (conductance *
    (FTree.inc (uedge v c (UE.r d)) (uembed v c x) * FTree.inc (uedge v c (UE.r d)) (uembed v c y))) = _
  rw [memB_true ((twoStar_mem_iff v c _).mpr (Or.inr (Or.inr ⟨d, rfl⟩))), inc_uedge, inc_uedge]

/-- **`K₁ = L_left + L_right`, recovered from the general assembly theorem** through the proved
carrier/entry correspondence (`lapT_twoStar_eq_K1`). -/
theorem K1_eq_add_via_assembly (v : Word (Child b)) (c : Child b) (x y : UV b) :
    K1 c x y = Lleft c x y + Lright c x y := by
  rw [← lapT_twoStar_eq_K1 v c, lapT_twoStar_assembly, starT_twoStar_left, starT_twoStar_right]

/-! ## Shared-vertex elimination versus isolated-star center elimination -/

/-- **The shared-vertex pivot of the subtree Kirchhoff operator is `b + 1`.** -/
theorem twoStar_pivot (v : Word (Child b)) (c : Child b) :
    lapT (twoStarTree v c) (c :: v) (c :: v) = natCast (TreeN.succ b) := by
  rw [← pivot_eq c]
  exact lapT_twoStar_eq_K1 v c (shared c) (shared c)

/-- The terminal set "every vertex except `w = c :: v`". -/
def dropB (w : Word (Child b)) : Word (Child b) → Bool := fun x => !decide (x = w)

theorem dropB_self (w : Word (Child b)) : dropB w w = false := by
  show (!decide (w = w)) = false
  rw [decide_eq_true rfl]
  rfl

theorem dropB_ne {w x : Word (Child b)} (h : x ≠ w) : dropB w x = true := by
  show (!decide (x = w)) = true
  rw [decide_eq_false h]
  rfl

/-- **Eliminating the shared vertex**: the DtN response of the two-star subtree with terminal
set `V \ {w}` is, on the union addresses, the Task 01 operator `K₂`. -/
theorem twoStar_shared_elim (v : Word (Child b)) (c : Child b) (x y : UV b) :
    dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c x) (uembed v c y) = K2 c x y := by
  have hw : InL (c :: v) (twoStarTree v c).verts := twoStar_uembed_mem v c (shared c)
  rw [dtn_schur_step (twoStarTree v c) (S := fun _ => true) hw rfl (dropB_self _)
    (fun z _ hz => (dropB_ne hz).symm) ⟨v, Or.inl rfl, dropB_ne (word_ne_child v c)⟩]
  unfold schurStep
  rw [dtnMat_full _ (fun _ _ => rfl), dtnMat_full _ (fun _ _ => rfl), dtnMat_full _ (fun _ _ => rfl),
    dtnMat_full _ (fun _ _ => rfl), K2_eq_schur]
  show _ = K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y))
  rw [← uembed_shared v c, lapT_twoStar_eq_K1, lapT_twoStar_eq_K1, lapT_twoStar_eq_K1,
    lapT_twoStar_eq_K1, mul_assoc, mul_comm (K1 c (shared c) y)]
  rfl

/-- **Induced clique `1/(b+1)`** among the `b + 1` neighbours of the eliminated shared vertex. -/
theorem twoStar_clique (v : Word (Child b)) (c : Child b) (x y : UV b) (hx : IsNbr x) (hy : IsNbr y)
    (hxy : x ≠ y) :
    dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c x) (uembed v c y) =
      -inv (natCast (TreeN.succ b)) := by
  rw [twoStar_shared_elim]
  exact clique_conductance c x y hx hy hxy

/-- **Isolated-star center elimination** (`b ≥ 1`): induced pair conductance `1/b`. -/
theorem starTree_center_elim (v : Word (Child b)) (hb : TreeN.PathLT TreeN.zero b) {i j : Child b}
    (hij : i ≠ j) :
    dtnMat (starTree v) (dropB v) (i :: v) (j :: v) = -inv (natCast b) := by
  have hv : InL v (starTree v).verts := Or.inl rfl
  have h1 : InL (Child.first hb :: v) (starTree v).verts :=
    Or.inr ((inL_children v _).mpr ⟨_, rfl⟩)
  rw [dtn_schur_step (starTree v) (S := fun _ => true) hv rfl (dropB_self _)
    (fun z _ hz => (dropB_ne hz).symm) ⟨_, h1, dropB_ne (fun h => word_ne_child v _ h.symm)⟩]
  unfold schurStep
  rw [dtnMat_full _ (fun _ _ => rfl), dtnMat_full _ (fun _ _ => rfl), dtnMat_full _ (fun _ _ => rfl),
    dtnMat_full _ (fun _ _ => rfl), ← isolated_clique hij]
  show _ = lapMat (LV.leaf i) (LV.leaf j) +
    -(lapMat (LV.leaf i) LV.center * inv (lapMat LV.center LV.center) * lapMat LV.center (LV.leaf j))
  rw [← lapT_starTree_embed v, ← lapT_starTree_embed v, ← lapT_starTree_embed v,
    ← lapT_starTree_embed v, mul_right_comm]
  rfl

/-! ## The restricted star as the transported Task 01 response (moved from `TreeLaplacian`, Task 13 import repair) -/

/-- The Task 01 local response `R_A` with `A` = the children of `v` present in `T`, carried to
the ambient words through the local embedding `embed v`. -/
def starOp (T : FTree b) (v x y : Word (Child b)) : QStar :=
  sumV b (fun u => sumV b (fun w => pt (embed v u) x * (pt (embed v w) y * respR (present T v) u w)))

/-- Pairing the local incidence vector with ambient point indicators gives the ambient
incidence of the star edge. -/
theorem sumV_pt_incVec (v x : Word (Child b)) (i : Child b) :
    sumV b (fun u => pt (embed v u) x * incVec i u) = inc (Word.edgeTo v i) x := by
  unfold sumV inc
  show pt v x * incVec i LV.center + sumC b (fun j => pt (j :: v) x * incVec i (LV.leaf j)) =
    pt (i :: v) x + -pt v x
  rw [incVec_center, mul_neg, mul_one, sumC_congr (g := fun j => pt (j :: v) x * delta i 𝟙 j)
    (fun j => by rw [incVec_leaf]), sumC_mul_delta, add_comm]

/-- **The restricted star is the transported Task 01 response `R_A`.** -/
theorem starOp_eq_starT (T : FTree b) (v x y : Word (Child b)) : starOp T v x y = starT T v x y := by
  unfold starOp starT
  have e1 : ∀ u w, pt (embed v u) x * (pt (embed v w) y * respR (present T v) u w) =
      sumC b (fun i => ind (present T v i) * ((pt (embed v u) x * incVec i u) *
        (pt (embed v w) y * incVec i w))) := by
    intro u w
    rw [respR_outer, ← sumC_mul_left, ← sumC_mul_left]
    refine sumC_congr fun i => ?_
    show pt (embed v u) x * (pt (embed v w) y * (ind (present T v i) * (incVec i u * incVec i w))) =
      ind (present T v i) * ((pt (embed v u) x * incVec i u) * (pt (embed v w) y * incVec i w))
    rw [mul_left_comm (pt (embed v w) y), mul_left_comm (pt (embed v u) x), mul_mul_mul_comm,
      ← mul_assoc (pt (embed v u) x) (pt (embed v w) y)]
  rw [sumV_congr (fun u => sumV_congr (fun w => e1 u w))]
  rw [sumV_congr (g := fun u => sumC b (fun i => sumV b (fun w => ind (present T v i) *
    ((pt (embed v u) x * incVec i u) * (pt (embed v w) y * incVec i w))))) (fun u =>
      (sumC_sumV_swap _).symm)]
  rw [← sumC_sumV_swap]
  refine sumC_congr fun i => ?_
  rw [sumV_congr (g := fun u => ind (present T v i) * (pt (embed v u) x * incVec i u) *
    sumV b (fun w => pt (embed v w) y * incVec i w)) (fun u => by
      show sumV b (fun w => ind (present T v i) * ((pt (embed v u) x * incVec i u) *
        (pt (embed v w) y * incVec i w))) = ind (present T v i) * (pt (embed v u) x * incVec i u) *
        sumV b (fun w => pt (embed v w) y * incVec i w)
      rw [← sumV_mul_left]
      exact sumV_congr fun w => (mul_assoc _ _ _).symm),
    sumV_mul_right, sumV_mul_left, sumV_pt_incVec, sumV_pt_incVec, mul_assoc]
  exact congrArg _ (one_mul _).symm


end FTree

end LocalStar
end
