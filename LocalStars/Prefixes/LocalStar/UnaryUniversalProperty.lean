module

public import LocalStar.WordStructure
public import TreeNumbers.PathIntegers
public import LocalStar.WordPrerequisites

@[expose] public section

/-!
# Task 29 — the universal property of the existing unary path monoid and of `TreeZ`

Source dependencies: the generic word algebra (`LocalStar.WordStructure`: `MonoidData`, `lift`,
`lift_unique`, `unary_appL_eq_add`) and the Foundation number modules (`TreeN := UnaryPath :=
List UnitChild`, `UnaryPath.iterate`, `TreeN.add`, `TreeZ`, `ofN`, `mkZ`).  **No** new number
type, no second addition and no second signed-number carrier is introduced.

* `treeNLift N m := UnaryPath.iterate (N.op m) · N.unit` — the existing unary iteration.
  **U1–U5** (`treeNLift_zero`, `treeNLift_add`, `treeNLift_one`, `treeNLift_unique`): the existing
  `(TreeN, +, zero)` is the free monoid on the one generator `one` (`unary_free_monoid`).
  `treeNLift_eq_lift` identifies it with the generic word lift `WordAlg.lift` at `α := UnitChild`
  (this is a *definitional* coincidence of carriers: `TreeN = Word UnitChild`).
* **S3** (`treeZ_group_completion`): for every commutative group `G` (explicit interface
  `CommGroupData`) and every monoid homomorphism `f : (TreeN, +, 0) → G` there is exactly one
  additive map `TreeZ → G` extending `f` along the existing embedding `TreeZ.ofN`; i.e. the
  existing `TreeZ` satisfies the universal property of the Grothendieck group completion of the
  additive unary monoid.
-/

open TreeN

namespace LocalStar

namespace UnaryUniversal

variable {M : Type}

/-! ## U1–U5: the free monoid on one generator -/

/-- **U1**: the homomorphism `TreeN → M` determined by `m`, by the existing unary iteration. -/
def treeNLift (N : WordAlg.MonoidData M) (m : M) (n : TreeN) : M :=
  UnaryPath.iterate (N.op m) n N.unit

theorem treeNLift_eq_lift (N : WordAlg.MonoidData M) (m : M) :
    (n : TreeN) → treeNLift N m n = WordAlg.lift N (fun _ => m) n
  | [] => rfl
  | _ :: n => by
    show N.op m (treeNLift N m n) = N.op m (WordAlg.lift N (fun _ => m) n)
    rw [treeNLift_eq_lift N m n]

/-- **U2**: identity preservation. -/
theorem treeNLift_zero (N : WordAlg.MonoidData M) (m : M) : treeNLift N m TreeN.zero = N.unit := rfl

/-- **U3**: addition is sent to multiplication. -/
theorem treeNLift_add (N : WordAlg.MonoidData M) (m : M) (p q : TreeN) :
    treeNLift N m (p + q) = N.op (treeNLift N m p) (treeNLift N m q) := by
  rw [treeNLift_eq_lift, treeNLift_eq_lift, treeNLift_eq_lift, ← WordAlg.unary_appL_eq_add,
    WordAlg.lift_appL]

/-- **U4**: `one ↦ m`. -/
theorem treeNLift_one (N : WordAlg.MonoidData M) (m : M) : treeNLift N m TreeN.one = m :=
  N.unit_right m

theorem single_eq_one (a : UnitChild) : ([a] : TreeN) = TreeN.one := by
  rw [UnitChild.eq_only a]; rfl

/-- **U5**: uniqueness. -/
theorem treeNLift_unique (N : WordAlg.MonoidData M) (m : M) (f : TreeN → M)
    (h0 : f TreeN.zero = N.unit) (hadd : ∀ p q : TreeN, f (p + q) = N.op (f p) (f q))
    (h1 : f TreeN.one = m) (n : TreeN) : f n = treeNLift N m n := by
  rw [treeNLift_eq_lift]
  refine WordAlg.lift_unique N (fun _ => m) f ⟨h0, fun p q => ?_⟩ (fun a => ?_) n
  · show f (ListOps.appL p q) = N.op (f p) (f q)
    rw [WordAlg.unary_appL_eq_add]; exact hadd p q
  · rw [single_eq_one]; exact h1

/-- **M13: `(TreeN, +, zero)` is the free monoid on the single generator `one`.** -/
theorem unary_free_monoid (N : WordAlg.MonoidData M) (m : M) :
    treeNLift N m TreeN.zero = N.unit ∧
    (∀ p q : TreeN, treeNLift N m (p + q) = N.op (treeNLift N m p) (treeNLift N m q)) ∧
    treeNLift N m TreeN.one = m ∧
    (∀ f : TreeN → M, f TreeN.zero = N.unit → (∀ p q, f (p + q) = N.op (f p) (f q)) →
      f TreeN.one = m → ∀ n, f n = treeNLift N m n) :=
  ⟨rfl, treeNLift_add N m, treeNLift_one N m, fun f h0 hadd h1 => treeNLift_unique N m f h0 hadd h1⟩

/-- The additive unary monoid `(TreeN, +, zero)` itself. -/
def treeNMonoid : WordAlg.MonoidData TreeN :=
  ⟨fun p q => p + q, TreeN.zero, TreeN.add_assoc, fun _ => rfl, TreeN.add_zero⟩

/-- Applied to `(TreeN, +, 0)` and `one`, the universal map is the identity. -/
theorem treeNLift_self (n : TreeN) : treeNLift treeNMonoid TreeN.one n = n :=
  (treeNLift_unique treeNMonoid TreeN.one (fun x => x) rfl (fun _ _ => rfl) rfl n).symm

/-! ## S3: the Grothendieck group completion property of the existing `TreeZ` -/

/-- An explicit commutative group interface. -/
structure CommGroupData (G : Type) where
  mon : WordAlg.MonoidData G
  inv : G → G
  inv_left : ∀ a, mon.op (inv a) a = mon.unit
  comm : ∀ a c, mon.op a c = mon.op c a

namespace CommGroupData

variable {G : Type} (A : CommGroupData G)

theorem inv_right (a : G) : A.mon.op a (A.inv a) = A.mon.unit := by rw [A.comm]; exact A.inv_left a

theorem eq_inv_of (c z : G) (h : A.mon.op c z = A.mon.unit) : c = A.inv z := by
  rw [← A.mon.unit_right c, ← A.inv_right z, ← A.mon.assoc, h, A.mon.unit_left]

theorem swap_mid (a x d y : G) :
    A.mon.op (A.mon.op a x) (A.mon.op d y) = A.mon.op (A.mon.op a d) (A.mon.op x y) := by
  rw [A.mon.assoc, ← A.mon.assoc x, A.comm x d, A.mon.assoc d, ← A.mon.assoc a]

theorem inv_op (a c : G) : A.inv (A.mon.op a c) = A.mon.op (A.inv a) (A.inv c) := by
  refine (A.eq_inv_of _ _ ?_).symm
  rw [A.swap_mid, A.inv_left, A.inv_left, A.mon.unit_left]

theorem inv_unit : A.inv A.mon.unit = A.mon.unit :=
  (A.eq_inv_of _ _ (A.mon.unit_left _)).symm

theorem diff_eq (a b c d : G) (h : A.mon.op a d = A.mon.op c b) :
    A.mon.op a (A.inv b) = A.mon.op c (A.inv d) := by
  calc A.mon.op a (A.inv b)
      = A.mon.op (A.mon.op a (A.inv b)) (A.mon.op d (A.inv d)) := by
        rw [A.inv_right, A.mon.unit_right]
    _ = A.mon.op (A.mon.op a d) (A.mon.op (A.inv b) (A.inv d)) := A.swap_mid _ _ _ _
    _ = A.mon.op (A.mon.op c b) (A.mon.op (A.inv b) (A.inv d)) := by rw [h]
    _ = A.mon.op c (A.inv d) := by
        rw [A.mon.assoc, ← A.mon.assoc b, A.inv_right, A.mon.unit_left]

end CommGroupData

section Completion

variable {G : Type} (A : CommGroupData G) (f : TreeN → G)

/-- The extension of `f` to the existing signed numbers: `x ↦ f(x⁺) · f(x⁻)⁻¹`. -/
def zLift (x : TreeZ) : G := A.mon.op (f x.pos) (A.inv (f x.neg))

variable {A f}

theorem zLift_mkZ (hadd : ∀ p q, f (p + q) = A.mon.op (f p) (f q)) (a c : TreeN) :
    zLift A f (TreeZ.mkZ a c) = A.mon.op (f a) (A.inv (f c)) := by
  have h : (TreeZ.mkZ a c).pos + c = a + (TreeZ.mkZ a c).neg := TreeZ.mkZ_pairEq a c
  have h2 := congrArg f h
  rw [hadd, hadd] at h2
  exact A.diff_eq _ _ _ _ h2

theorem zLift_add (hadd : ∀ p q, f (p + q) = A.mon.op (f p) (f q)) (x y : TreeZ) :
    zLift A f (x + y) = A.mon.op (zLift A f x) (zLift A f y) := by
  show zLift A f (TreeZ.mkZ (x.pos + y.pos) (x.neg + y.neg)) = _
  rw [zLift_mkZ hadd, hadd, hadd, A.inv_op, A.swap_mid]
  rfl

theorem zLift_ofN (h0 : f TreeN.zero = A.mon.unit) (hadd : ∀ p q, f (p + q) = A.mon.op (f p) (f q))
    (n : TreeN) : zLift A f (TreeZ.ofN n) = f n := by
  show zLift A f (TreeZ.mkZ n TreeN.zero) = f n
  rw [zLift_mkZ hadd, h0, A.inv_unit, A.mon.unit_right]

theorem zLift_unique (h0 : f TreeN.zero = A.mon.unit) (g : TreeZ → G)
    (hg : ∀ x y, g (x + y) = A.mon.op (g x) (g y)) (hgf : ∀ n, g (TreeZ.ofN n) = f n)
    (x : TreeZ) : g x = zLift A f x := by
  have hz : g TreeZ.zeroZ = A.mon.unit := by rw [← h0, ← hgf]; rfl
  have hneg : ∀ y, g (-y) = A.inv (g y) := fun y =>
    A.eq_inv_of _ _ (by rw [← hg, TreeZ.neg_add_cancel']; exact hz)
  calc g x = g (TreeZ.mkZ x.pos x.neg) := by rw [TreeZ.mkZ_self]
    _ = g (TreeZ.ofN x.pos + -TreeZ.ofN x.neg) := by rw [TreeZ.mkZ_eq_sub]
    _ = A.mon.op (f x.pos) (A.inv (f x.neg)) := by rw [hg, hneg, hgf, hgf]
    _ = zLift A f x := rfl

/-- **S3: the existing `TreeZ` is the group completion of `(TreeN, +, 0)`**: the embedding `ofN` is
an injective monoid homomorphism, and every monoid homomorphism `f` from `(TreeN, +, 0)` to a
commutative group extends uniquely to an additive map on `TreeZ`. -/
theorem treeZ_group_completion (h0 : f TreeN.zero = A.mon.unit)
    (hadd : ∀ p q, f (p + q) = A.mon.op (f p) (f q)) :
    (∀ x y, zLift A f (x + y) = A.mon.op (zLift A f x) (zLift A f y)) ∧
    (∀ n, zLift A f (TreeZ.ofN n) = f n) ∧
    (∀ g : TreeZ → G, (∀ x y, g (x + y) = A.mon.op (g x) (g y)) → (∀ n, g (TreeZ.ofN n) = f n) →
      ∀ x, g x = zLift A f x) ∧
    (∀ m n : TreeN, TreeZ.ofN (m + n) = TreeZ.ofN m + TreeZ.ofN n) ∧
    (∀ m n : TreeN, TreeZ.ofN m = TreeZ.ofN n → m = n) :=
  ⟨zLift_add hadd, zLift_ofN h0 hadd, fun g hg hgf => zLift_unique h0 g hg hgf, TreeZ.ofN_add,
    fun _ _ h => TreeZ.ofN_injective h⟩

end Completion

end UnaryUniversal

end LocalStar

-- CL-67 (claim 7618d626975040c282e19807187f3ced): accepted candidate WordLengthFactor.lean, body verbatim (import lines omitted;
-- LocalStar.WordPrerequisites added to this module's imports), inserted inside the public section before its closing `end`.

open TreeN ListOps Word

namespace LocalStar.UnaryUniversal

open WordAlg

private theorem constantLift_eq_pathSum {α M : Type} (N : MonoidData M) (m : M)
    (w : Word α) : lift N (fun _ => m) w = treeNLift N m (pathSum w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Word.pathSum_cons]
    change N.op m (lift N (fun _ => m) w) = N.op m (treeNLift N m (pathSum w))
    rw [ih]

theorem wordEval_eq_treeNLift_pathSum {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (hf : IsHom (wordMonoid α) N f)
    (ha : ∀ a, f [a] = f [a₀]) (w : Word α) :
    f w = treeNLift N (f [a₀]) (pathSum w) :=
  (lift_unique N (fun _ => f [a₀]) f hf ha w).trans (constantLift_eq_pathSum N _ w)

theorem wordEval_factors_pathSum_iff {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (hf : IsHom (wordMonoid α) N f) :
    Info.Factors pathSum f ↔ ∀ a, f [a] = f [a₀] := by
  constructor
  · intro h a
    exact h [a] [a₀] rfl
  · intro ha u v huv
    rw [wordEval_eq_treeNLift_pathSum N a₀ f hf ha u,
        wordEval_eq_treeNLift_pathSum N a₀ f hf ha v, huv]

theorem wordEval_pathSum_factor_unique {α M : Type} (N : MonoidData M) (a₀ : α)
    (f : Word α → M) (g : TreeN → M)
    (hg : IsHom WordPre.treeNMonoid N g)
    (h : ∀ w, f w = g (pathSum w)) (n : TreeN) :
    g n = treeNLift N (f [a₀]) n :=
  treeNLift_unique N _ g hg.1 hg.2 (h [a₀]).symm n

end LocalStar.UnaryUniversal

end
