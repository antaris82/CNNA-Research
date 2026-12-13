module

public import LocalStar.GlobalLocalOperators
public import LocalStar.TreeStars

@[expose] public section

/-!
# Task 24 — A1–A3, M12 (§15–§17). The global unit-edge Laplacian and finite-star assembly

**A1 (§15).**  The existing pointwise Kirchhoff operator of the whole regular word tree,
`Wired.infLap U w = Σ_c (U w − U (c :: w)) + [w = e :: p] (U w − U p)` (unit conductances; the
root has `b` neighbours, every other vertex `b + 1`), preserves finite support: the support of
`L∞ f` lies in the union of the support of `f` and its primitive neighbours (`nbhdList`).  This
gives the global operator `lapOp : GEnd b` — no infinite sum over edges is used.

**A2 (§16).**  `lap_eq_actT` — if `f` vanishes from depth `m` (equivalently: `T_m = Tfull b m`
contains the support of `f` **and every primitive edge incident to it**), then the finite-tree
operator action `actT (T_m) f` equals `L∞ f` at **every** address.  The depth bound is necessary:
`support_not_enough` exhibits `f = δ_root`, supported inside `T_0`, with `actT T_0 f ≠ L∞ f`.
Energy compatibility: `pair0_lap` — `⟨f, L∞ f⟩ = E₀(f)` for the existing global pairing and energy.

**A3 (§17).**  For every finite addressed subtree `T`:
`matExt_lapT_act` (the zero extension of `L_T` acts by the existing `actT`),
`lapT_global_assembly` (`Embedded(L_T) = Σ_{v ∈ T} Embedded(S_v)` from `FTree.lapT_assembly`),
`star_bridge` (each restricted star `S_v = starT T v` is the **embedded Task 01 response**
`EmbedStar_v (R_{A_v})`, `A_v` = children of `v` present in `T`, via `FTree.starOp_eq_starT`) and
`lapT_embStar_assembly` (the finite Laplacian is a finite sum of embedded local star operators).

**N6.**  Neither the global identity (`b ≥ 1`) nor `L∞` is a finite-support operator
(`id_not_finite_support`, `lap_not_finite_support`); for `b = 0` the identity is
(`arity_zero_id_finite`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree Ground GEnd

variable {b : TreeN}

/-! ## A1: the global Laplacian on `F₀(b)` -/

/-- The parent of a nonroot word, as a list. -/
def parentL : Word (Child b) → List (Word (Child b))
  | [] => []
  | _ :: p => [p]

/-- The closed primitive neighbourhood of `w`: `w`, its parent (if any) and its `b` children. -/
def nbhd (w : Word (Child b)) : List (Word (Child b)) :=
  w :: appL (parentL w) (mapL (fun c => c :: w) (Child.enum b))

/-- The neighbourhood of a finite list of addresses. -/
def nbhdList (l : List (Word (Child b))) : List (Word (Child b)) := bindL nbhd l

theorem not_mem_nbhd_self {l : List (Word (Child b))} {x : Word (Child b)} (hx : ¬ InL x (nbhdList l)) :
    ¬ InL x l := fun h => hx ((inL_bindL_iff nbhd l x).mpr ⟨x, h, Or.inl rfl⟩)

theorem not_mem_nbhd_child {l : List (Word (Child b))} {x : Word (Child b)} (hx : ¬ InL x (nbhdList l))
    (c : Child b) : ¬ InL (c :: x) l := fun h =>
  hx ((inL_bindL_iff nbhd l x).mpr ⟨c :: x, h, Or.inr (inL_appL_left _ (Or.inl rfl))⟩)

theorem not_mem_nbhd_parent {l : List (Word (Child b))} {e : Child b} {p : Word (Child b)}
    (hx : ¬ InL (e :: p) (nbhdList l)) : ¬ InL p l := fun h =>
  hx ((inL_bindL_iff nbhd l _).mpr ⟨p, h, Or.inr (inL_appL_right _
    (inL_mapL (fun c => c :: p) (Child.mem_enum b e)))⟩)

/-- **Finite support of `L∞ f`**: it vanishes outside the primitive neighbourhood of the support. -/
theorem infLap_vanish (f : FinPot b) (x : Word (Child b)) (hx : ¬ InL x (nbhdList f.supp)) :
    Wired.infLap f.fn x = 𝟘 := by
  have h0 : f.fn x = 𝟘 := f.vanish x (not_mem_nbhd_self hx)
  have hd : Wired.down f.fn x = 𝟘 := sumC_eq_zero fun c => by
    rw [h0, f.vanish _ (not_mem_nbhd_child hx c), neg_zero, add_zero]
  show Wired.down f.fn x + Wired.up f.fn x = 𝟘
  rw [hd, zero_add]
  cases x with
  | nil => rfl
  | cons e p =>
    show f.fn (e :: p) + -f.fn p = 𝟘
    rw [h0, f.vanish p (not_mem_nbhd_parent hx), neg_zero, add_zero]

theorem lin_sub (a c x y : QStar) : a + c + -(x + y) = a + -x + (c + -y) :=
  (sub_add_sub_comm a x c y).symm

theorem smul_sub' (a x y : QStar) : a * x + -(a * y) = a * (x + -y) := by
  rw [left_distrib, mul_neg]

theorem infLap_add (f g : Word (Child b) → QStar) (x : Word (Child b)) :
    Wired.infLap (fun z => f z + g z) x = Wired.infLap f x + Wired.infLap g x := by
  show Wired.down (fun z => f z + g z) x + Wired.up (fun z => f z + g z) x =
    Wired.down f x + Wired.up f x + (Wired.down g x + Wired.up g x)
  have hd : Wired.down (fun z => f z + g z) x = Wired.down f x + Wired.down g x := by
    unfold Wired.down
    rw [← sumC_add]
    exact sumC_congr fun c => lin_sub _ _ _ _
  have hu : Wired.up (fun z => f z + g z) x = Wired.up f x + Wired.up g x := by
    cases x with
    | nil => exact (add_zero _).symm
    | cons e p => exact lin_sub _ _ _ _
  rw [hd, hu, add_add_add_comm]

theorem infLap_smul (a : QStar) (f : Word (Child b) → QStar) (x : Word (Child b)) :
    Wired.infLap (fun z => a * f z) x = a * Wired.infLap f x := by
  show Wired.down (fun z => a * f z) x + Wired.up (fun z => a * f z) x =
    a * (Wired.down f x + Wired.up f x)
  have hd : Wired.down (fun z => a * f z) x = a * Wired.down f x := by
    unfold Wired.down
    rw [← sumC_mul_left]
    exact sumC_congr fun c => smul_sub' _ _ _
  have hu : Wired.up (fun z => a * f z) x = a * Wired.up f x := by
    cases x with
    | nil => exact (mul_zero a).symm
    | cons e p => exact smul_sub' _ _ _
  rw [hd, hu, left_distrib]

theorem infLap_congr {f g : Word (Child b) → QStar} (h : ∀ z, f z = g z) (x : Word (Child b)) :
    Wired.infLap f x = Wired.infLap g x :=
  Wired.infLap_local (h x) (fun c => h (c :: x)) (fun _ p _ => h p)

/-- **The global unit-edge Laplacian** `L∞ : F₀(b) → F₀(b)`. -/
def lapOp : GEnd b where
  app := fun f => ⟨Wired.infLap f.fn, nbhdList f.supp, infLap_vanish f⟩
  congr := fun _ _ h x => infLap_congr h x
  map_add := fun f g x => infLap_add f.fn g.fn x
  map_smul := fun a f x => infLap_smul a f.fn x

theorem lapOp_fn (f : FinPot b) (x : Word (Child b)) :
    (lapOp.app f).fn x = Wired.infLap f.fn x := rfl

/-! ## A2: agreement with sufficiently large finite trees -/

/-- **A2.**  If `f` vanishes from depth `m` (so `T_m` contains the support of `f` and every
primitive edge incident to it), the finite-tree action `actT T_m f` equals `L∞ f` at every
address. -/
theorem lap_eq_actT {m : TreeN} (f : FinPot b) (hf : VanishFrom f.fn m) (x : Word (Child b)) :
    actT (Tfull b m) f.fn x = (lapOp.app f).fn x := by
  show actT (Tfull b m) f.fn x = Wired.down f.fn x + Wired.up f.fn x
  cases TreeN.le_or_lt (depth x) m with
  | inl hle =>
    cases TreeN.eq_or_lt_of_le hle with
    | inr hlt => exact actT_Tfull_interior f.fn hlt
    | inl heq =>
      rw [actT_Tfull_level f.fn heq]
      have hd : Wired.down f.fn x = 𝟘 := sumC_eq_zero fun c => by
        rw [hf x (by rw [heq]; exact TreeN.le_refl m),
          hf (c :: x) (by show PathLE m (succ (depth x)); rw [heq]; exact TreeN.le_of_lt (TreeN.lt_succ_self m)),
          neg_zero, add_zero]
      rw [hd, zero_add]
  | inr hlt =>
    rw [actT_out _ _ (fun h => TreeN.not_lt_of_le ((Tfull_mem m x).mp h) hlt)]
    have h0 : f.fn x = 𝟘 := hf x (TreeN.le_of_lt hlt)
    have hd : Wired.down f.fn x = 𝟘 := sumC_eq_zero fun c => by
      rw [h0, hf (c :: x) (TreeN.le_of_lt (TreeN.lt_trans hlt (TreeN.lt_succ_self _))), neg_zero, add_zero]
    rw [hd, zero_add]
    cases x with
    | nil => rfl
    | cons e p =>
      show 𝟘 = f.fn (e :: p) + -f.fn p
      rw [h0, hf p (TreeN.le_of_lt_succ hlt), neg_zero, add_zero]

/-- **The depth bound cannot be dropped** (`b ≥ 1`): `δ_root` is supported inside `T_0 = {root}`,
but `T_0` does not contain the edge from the root to `[c]`, and `actT T_0 δ_root ≠ L∞ δ_root` at `[c]`. -/
theorem support_not_enough (c : Child b) :
    (∀ x, ¬ InL x (Tfull b TreeN.zero).verts → (pointPot []).fn x = 𝟘) ∧
      actT (Tfull b TreeN.zero) (pointPot []).fn [c] ≠ (lapOp.app (pointPot [])).fn [c] := by
  refine ⟨fun x hx => pointPot_ne (fun e => hx (by rw [e]; exact (Tfull_mem _ _).mpr (TreeN.le_refl _))), ?_⟩
  have hout : ¬ InL [c] (Tfull b TreeN.zero).verts := fun h =>
    TreeN.not_lt_of_le ((Tfull_mem _ _).mp h) (TreeN.lt_succ_self TreeN.zero)
  rw [actT_out _ _ hout]
  intro h
  have hv : (lapOp.app (pointPot [])).fn [c] = -𝟙 := by
    show Wired.down (pt ([] : Word (Child b))) [c] + (pt ([] : Word (Child b)) [c] + -pt ([] : Word (Child b)) []) = -𝟙
    have hd : Wired.down (pt ([] : Word (Child b))) [c] = 𝟘 := sumC_eq_zero fun d => by
      rw [pt_ne (show ([c] : Word (Child b)) ≠ [] from fun e => nomatch e),
        pt_ne (show ([d, c] : Word (Child b)) ≠ [] from fun e => nomatch e), neg_zero, add_zero]
    rw [hd, zero_add, pt_ne (show ([c] : Word (Child b)) ≠ [] from fun e => nomatch e),
      pt_self ([] : Word (Child b)), zero_add]
  rw [hv] at h
  exact one_ne_zero' (by rw [← neg_neg (𝟙 : QStar), ← h, neg_zero])

/-- **Energy compatibility**: `⟨f, L∞ f⟩ = E₀(f)` for the existing global vertex pairing and edge
energy. -/
theorem pair0_lap (f : FinPot b) : pair0 f (lapOp.app f) = energy0 f := by
  have hv : VanishFrom f.fn (succ f.dep) := f.vanishFrom
  have hv' : VanishFrom f.fn (succ (succ f.dep)) :=
    vanishFrom_mono hv (TreeN.le_of_lt (TreeN.lt_succ_self _))
  rw [pair0_eq hv', energy0_eq_energyT hv, ← pair_self_eq_energy]
  exact sumL_congr fun x _ => by rw [lap_eq_actT f hv x]

/-! ## A3: finite Laplacians and star assembly inside the global algebra -/

/-- The zero extension of `L_T` acts by the existing finite-tree action `actT`. -/
theorem matExt_lapT_act (T : FTree b) (f : FinPot b) (x : Word (Child b)) :
    ((matExt T.verts (lapT T)).app f).fn x = actT T f.fn x := by
  rw [matExt_fn]
  cases h : memB x T.verts with
  | true => rw [ind_true, one_mul]; rfl
  | false => rw [ind_false, zero_mul, actT_out _ _ ((memB_false_iff _ _).mp h)]

/-- `L∞` agrees with the zero-extended Laplacian of every sufficiently deep full subtree on a
potential vanishing from that depth. -/
theorem lap_eq_matExt {m : TreeN} (f : FinPot b) (hf : VanishFrom f.fn m) :
    FinPot.Eqv (lapOp.app f) ((matExt (Tfull b m).verts (lapT (Tfull b m))).app f) := fun x =>
  (lap_eq_actT f hf x).symm.trans (matExt_lapT_act _ f x).symm

/-- **Assembly inside the global algebra**: `Embedded(L_T) = Σ_{v ∈ T} Embedded(S_v)`, from the
existing assembly theorem `FTree.lapT_assembly`. -/
theorem lapT_global_assembly (T : FTree b) :
    Eqv (matExt T.verts (lapT T)) (gsum T.verts (fun v => matExt T.verts (starT T v))) := fun f x => by
  rw [gsum_fn, matExt_fn]
  show ind (memB x T.verts) * sumL T.verts (fun y => lapT T x y * f.fn y) =
    sumL T.verts (fun v => ind (memB x T.verts) * sumL T.verts (fun y => starT T v x y * f.fn y))
  rw [sumL_mul_left]
  refine congrArg (ind (memB x T.verts) * ·) ?_
  rw [sumL_congr (g := fun y => sumL T.verts (fun v => starT T v x y * f.fn y)) (fun y _ => by
    rw [lapT_assembly, ← sumL_mul_right]), sumL_swap]

theorem starT_out_left (T : FTree b) {v : Word (Child b)} (hv : InL v T.verts) {x : Word (Child b)}
    (hx : ¬ InL x T.verts) (y : Word (Child b)) : starT T v x y = 𝟘 :=
  sumC_eq_zero fun c => by
    cases hp : present T v c with
    | false => rw [ind_false, zero_mul]
    | true =>
      rw [inc_off T hx ((mem_edges_iff T (Word.edgeTo v c)).mpr ⟨hv, (memB_iff (c :: v) T.verts).mp hp⟩), zero_mul, mul_zero, mul_zero]

theorem starT_out_right (T : FTree b) {v : Word (Child b)} (hv : InL v T.verts) (x : Word (Child b))
    {y : Word (Child b)} (hy : ¬ InL y T.verts) : starT T v x y = 𝟘 :=
  sumC_eq_zero fun c => by
    cases hp : present T v c with
    | false => rw [ind_false, zero_mul]
    | true =>
      rw [inc_off T hy ((mem_edges_iff T (Word.edgeTo v c)).mpr ⟨hv, (memB_iff (c :: v) T.verts).mp hp⟩), mul_zero, mul_zero, mul_zero]

/-- The matrix entries of an embedded local operator are the transported local entries. -/
theorem ent_embStar (v : Word (Child b)) (X : Op b) (x y : Word (Child b)) :
    ent (embStar v X) x y =
      sumV b (fun u => sumV b (fun w => pt (embed v u) x * (pt (embed v w) y * X u w))) := by
  show sumV b (fun u => pt (embed v u) x * sumV b (fun w => X u w * pt y (embed v w))) = _
  refine sumV_congr fun u => ?_
  rw [← sumV_mul_left]
  exact sumV_congr fun w => by rw [pt_comm y, mul_comm (X u w)]

theorem ent_matExt {S : List (Word (Child b))} (hS : NodupL S) (M : Word (Child b) → Word (Child b) → QStar)
    (x y : Word (Child b)) : ent (matExt S M) x y = ind (memB x S) * (ind (memB y S) * M x y) := by
  show ind (memB x S) * sumL S (fun y' => M x y' * pt y y') = _
  rw [sumL_congr (g := fun y' => pt y y' * M x y') (fun _ _ => mul_comm _ _), sumL_pt hS y (M x)]

/-- **Each restricted star is an embedded Task 01 response**: for `v ∈ T`, the zero extension of
`S_v = starT T v` equals `EmbedStar_v (R_{A_v})`, `A_v` = the children of `v` present in `T`. -/
theorem star_bridge (T : FTree b) {v : Word (Child b)} (hv : InL v T.verts) :
    Eqv (matExt T.verts (starT T v)) (embStar v (respR (present T v))) :=
  ext_point fun y x => by
    rw [ent_matExt T.nodup, ent_embStar, ← starOp]
    rw [starOp_eq_starT]
    cases hx : memB x T.verts with
    | false => rw [ind_false, zero_mul, starT_out_left T hv ((memB_false_iff _ _).mp hx)]
    | true =>
      rw [ind_true, one_mul]
      cases hy : memB y T.verts with
      | false => rw [ind_false, zero_mul, starT_out_right T hv x ((memB_false_iff _ _).mp hy)]
      | true => rw [ind_true, one_mul]

/-- **Bottom-up assembly test (§17)**: primitive unit edges → local star responses `R_{A_v}` →
embedded global operators → their finite sum is the zero-extended finite Laplacian `L_T`. -/
theorem lapT_embStar_assembly (T : FTree b) :
    Eqv (matExt T.verts (lapT T)) (gsum T.verts (fun v => embStar v (respR (present T v)))) :=
  Eqv.trans (lapT_global_assembly T) (gsum_congr _ fun _ hv => star_bridge T hv)

/-! ## N6: the global operators are not finite-support operators -/

/-- **N6 (identity, `b ≥ 1`).**  The global identity is not the zero extension of any finite
matrix: the union of the finite-coordinate algebras is not unital. -/
theorem id_not_finite_support (c : Child b) (S : List (Word (Child b)))
    (M : Word (Child b) → Word (Child b) → QStar) : ¬ Eqv id (matExt S M) := fun h => by
  obtain ⟨u, hu, _⟩ := no_finite_carrier c S
  have e := h (pointPot u) u
  rw [matExt_fn, memB_false hu, ind_false, zero_mul] at e
  exact one_ne_zero' ((pointPot_self u).symm.trans e)

/-- **`b = 0`:** the identity is the finite-support operator on the single address. -/
theorem arity_zero_id_finite : Eqv (id : GEnd TreeN.zero) (matExt [[]] idM) :=
  Eqv.trans (fun f x => by
    have hm : InL ([] : Word (Child TreeN.zero)) [[]] := Or.inl rfl
    show f.fn x = ind (memB x [[]]) * f.fn x
    rw [arity_zero_word x, memB_true hm, ind_true, one_mul]) (matExt_one (show NodupL ([[]] : List (Word (Child TreeN.zero))) from ⟨fun h => h, trivial⟩)).symm

/-- **N6 (Laplacian, `b ≥ 1`).**  `L∞` is not the zero extension of any finite matrix. -/
theorem lap_not_finite_support (c : Child b) (S : List (Word (Child b)))
    (M : Word (Child b) → Word (Child b) → QStar) : ¬ Eqv lapOp (matExt S M) := fun h => by
  have hS : ¬ InL (c :: rayW c (succ (maxDepth S))) S := fun hm => by
    have h1 := depth_le_maxDepth S _ hm
    have h2 : depth (c :: rayW c (succ (maxDepth S))) = succ (succ (maxDepth S)) := by
      show succ (depth (rayW c (succ (maxDepth S)))) = _
      rw [depth_rayW]
    rw [h2] at h1
    exact TreeN.not_lt_of_le h1 (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
  have e := h (pointPot (rayW c (succ (maxDepth S)))) (c :: rayW c (succ (maxDepth S)))
  rw [matExt_fn, memB_false hS, ind_false, zero_mul] at e
  revert e
  generalize rayW c (succ (maxDepth S)) = u
  intro e
  have hv : (lapOp.app (pointPot u)).fn (c :: u) = -𝟙 := by
    show Wired.down (pt u) (c :: u) + (pt u (c :: u) + -pt u u) = -𝟙
    have hd : Wired.down (pt u) (c :: u) = 𝟘 := sumC_eq_zero fun d => by
      rw [pt_ne (word_ne_child u c).symm, pt_ne (word_ne_grandchild u d c).symm, neg_zero, add_zero]
    rw [hd, zero_add, pt_ne (word_ne_child u c).symm, pt_self, zero_add]
  rw [hv] at e
  exact one_ne_zero' (by rw [← neg_neg (𝟙 : QStar), e, neg_zero])

end GlobalOp

end LocalStar
end
