module

public import LocalStar.FinEnergy

@[expose] public section

/-!
# Task 24 — M1–M5. The global linear endomorphism candidate on `F₀(b)`

Carrier: the existing finitely supported potentials `Energy.FinPot b` on the infinite addressed
word carrier `Word (Child b)`, with the existing extensional equivalence `FinPot.Eqv` and the
existing operations `zero`, `add`, `smul`, `neg`.  No second potential carrier, number system or
word carrier is introduced.

* **Vector-space laws of `F₀(b)` up to `FinPot.Eqv`** (`pot_add_comm`, …) and congruence of the
  operations (`pot_add_congr`, …).
* **Point potentials** `pointPot u` (value `𝟙` at `u`, `𝟘` elsewhere, witness `[u]`), D1–D5:
  support, witness independence (`pointPot_unique`), address separation (`pointPot_injective`),
  every potential is a finite combination of point potentials (`expand_eqv`), linear independence
  over every duplicate-free address list (`lincomb_indep`).
* **Infinite carrier** (`b ≥ 1`, witnessed by a child symbol): arbitrarily large linearly
  independent families of point potentials, indexed by all depths `k < n` (`ray_family_indep`), and
  no finite address list carries every point potential (`no_finite_carrier`).  For `b = 0` the
  carrier is one-dimensional (`arity_zero_expand`).
* **`GEnd b`** — the global linear endomorphisms of `F₀(b)`: a map `FinPot b → FinPot b` that respects
  `FinPot.Eqv` and preserves addition and scalar multiplication (up to `FinPot.Eqv`).  Operator
  equality is extensional (`GEnd.Eqv`, E9).  Operations `zero`, `id`, `add`, `neg`, `smul`, `comp`,
  finite sums `gsum`; the laws E1–E8 of a unital associative `QStar`-algebra, each up to `GEnd.Eqv`
  (composition associativity and the identity laws even hold as literal equalities).
* **Matrix correspondence** (§6): every operator is determined by its values on point potentials
  (`ext_point`) and acts by the finite column sum `(A f)(x) = Σ_{w ∈ supp f} A(x, w) f(w)`
  (`app_matrix`), with the explicitly finite columns `w ↦ A(δ_w)` — no infinite sum is used.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree Ground

variable {b : TreeN}

/-! ## Basic compatibility of the existing operations on `F₀(b)` -/

theorem pot_add_congr {u u' v v' : FinPot b} (hu : FinPot.Eqv u u') (hv : FinPot.Eqv v v') :
    FinPot.Eqv (u.add v) (u'.add v') := fun x => by
  show u.fn x + v.fn x = u'.fn x + v'.fn x
  rw [hu x, hv x]

theorem pot_smul_congr (a : QStar) {u u' : FinPot b} (h : FinPot.Eqv u u') :
    FinPot.Eqv (u.smul a) (u'.smul a) := fun x => by
  show a * u.fn x = a * u'.fn x
  rw [h x]

theorem pot_neg_congr {u u' : FinPot b} (h : FinPot.Eqv u u') : FinPot.Eqv u.neg u'.neg :=
  fun x => by
    show -u.fn x = -u'.fn x
    rw [h x]

theorem pot_add_comm (u v : FinPot b) : FinPot.Eqv (u.add v) (v.add u) := fun _ => add_comm _ _

theorem pot_add_assoc (u v w : FinPot b) : FinPot.Eqv ((u.add v).add w) (u.add (v.add w)) :=
  fun _ => add_assoc _ _ _

theorem pot_zero_add (u : FinPot b) : FinPot.Eqv (FinPot.zero.add u) u := fun _ => zero_add _

theorem pot_add_neg (u : FinPot b) : FinPot.Eqv (u.add u.neg) FinPot.zero := fun _ => add_neg_cancel _

theorem pot_one_smul (u : FinPot b) : FinPot.Eqv (u.smul 𝟙) u := fun _ => one_mul _

theorem pot_smul_smul (a c : QStar) (u : FinPot b) :
    FinPot.Eqv ((u.smul c).smul a) (u.smul (a * c)) := fun _ => (mul_assoc _ _ _).symm

theorem pot_smul_add (a : QStar) (u v : FinPot b) :
    FinPot.Eqv ((u.add v).smul a) ((u.smul a).add (v.smul a)) := fun _ => left_distrib _ _ _

theorem pot_add_smul (a c : QStar) (u : FinPot b) :
    FinPot.Eqv (u.smul (a + c)) ((u.smul a).add (u.smul c)) := fun _ => right_distrib _ _ _

theorem pot_zero_smul (u : FinPot b) : FinPot.Eqv (u.smul 𝟘) FinPot.zero := fun _ => zero_mul _

theorem pot_smul_zero (a : QStar) : FinPot.Eqv ((FinPot.zero : FinPot b).smul a) FinPot.zero :=
  fun _ => mul_zero _

/-! ## D1–D5: point potentials -/

/-- **The point potential** of the address `u`: `𝟙` at `u`, `𝟘` elsewhere, with support witness
`[u]` (D1). -/
def pointPot (u : Word (Child b)) : FinPot b where
  fn := pt u
  supp := [u]
  vanish := fun _ hx => pt_ne (fun e => hx (Or.inl e))

theorem pointPot_self (u : Word (Child b)) : (pointPot u).fn u = 𝟙 := pt_self u

theorem pointPot_ne {u x : Word (Child b)} (h : x ≠ u) : (pointPot u).fn x = 𝟘 := pt_ne h

/-- **D2.** Witness independence: any finitely supported potential with the values of the point
function at `u` is extensionally the point potential, whatever its support witness. -/
theorem pointPot_unique (u : Word (Child b)) (f : FinPot b) (h : ∀ x, f.fn x = pt u x) :
    FinPot.Eqv f (pointPot u) := h

/-- **D3.** Distinct addresses give distinct point potentials. -/
theorem pointPot_injective {u v : Word (Child b)} (h : FinPot.Eqv (pointPot u) (pointPot v)) :
    u = v :=
  match decEq u v with
  | isTrue e => e
  | isFalse ne => absurd ((pointPot_self u).symm.trans ((h u).trans (pointPot_ne ne))) one_ne_zero'

/-- The finite linear combination `Σ_{w ∈ l} c(w) δ_w`, built from the existing `add` / `smul`. -/
def lincomb : List (Word (Child b)) → (Word (Child b) → QStar) → FinPot b
  | [], _ => FinPot.zero
  | w :: l, c => (FinPot.smul (c w) (pointPot w)).add (lincomb l c)

theorem lincomb_fn (l : List (Word (Child b))) (c : Word (Child b) → QStar) (x : Word (Child b)) :
    (lincomb l c).fn x = sumL l (fun w => c w * pt w x) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    show c w * pt w x + (lincomb l c).fn x = c w * pt w x + sumL l (fun w => c w * pt w x)
    rw [ih]

/-- Over a duplicate-free list the combination sifts: its value at `x` is `[x ∈ l] c(x)`. -/
theorem lincomb_fn_nodup {l : List (Word (Child b))} (hl : NodupL l) (c : Word (Child b) → QStar)
    (x : Word (Child b)) : (lincomb l c).fn x = ind (memB x l) * c x := by
  rw [lincomb_fn, sumL_congr (g := fun w => pt x w * c w) (fun w _ => by rw [pt_comm, mul_comm])]
  exact sumL_pt hl x c

/-- Duplicate removal on address lists (keeps the last occurrence). -/
def dedupW : List (Word (Child b)) → List (Word (Child b))
  | [] => []
  | a :: l =>
    match memB a l with
    | true => dedupW l
    | false => a :: dedupW l

theorem mem_dedupW : (l : List (Word (Child b))) → (x : Word (Child b)) →
    (InL x (dedupW l) ↔ InL x l)
  | [], _ => Iff.rfl
  | a :: l, x => by
    unfold dedupW
    cases h : memB a l with
    | true =>
      refine ⟨fun hx => Or.inr ((mem_dedupW l x).mp hx), fun hx => ?_⟩
      cases hx with
      | inl e => rw [e]; exact (mem_dedupW l a).mpr ((memB_iff a l).mp h)
      | inr hx => exact (mem_dedupW l x).mpr hx
    | false =>
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · cases hx with
        | inl e => exact Or.inl e
        | inr hx => exact Or.inr ((mem_dedupW l x).mp hx)
      · cases hx with
        | inl e => exact Or.inl e
        | inr hx => exact Or.inr ((mem_dedupW l x).mpr hx)

theorem nodup_dedupW : (l : List (Word (Child b))) → NodupL (dedupW l)
  | [] => trivial
  | a :: l => by
    unfold dedupW
    cases h : memB a l with
    | true => exact nodup_dedupW l
    | false =>
      exact ⟨fun hm => (memB_false_iff a l).mp h ((mem_dedupW l a).mp hm), nodup_dedupW l⟩

/-- The canonical point-potential expansion of `f` along its (deduplicated) support witness. -/
def expand (f : FinPot b) : FinPot b := lincomb (dedupW f.supp) f.fn

/-- **D4.** Every finitely supported potential is a finite linear combination of point
potentials. -/
theorem expand_eqv (f : FinPot b) : FinPot.Eqv f (expand f) := fun x => by
  show f.fn x = (lincomb (dedupW f.supp) f.fn).fn x
  rw [lincomb_fn_nodup (nodup_dedupW _)]
  cases h : memB x (dedupW f.supp) with
  | true => rw [ind_true, one_mul]
  | false =>
    rw [ind_false, zero_mul]
    exact f.vanish x (fun hx => (memB_false_iff _ _).mp h ((mem_dedupW _ x).mpr hx))

/-- **D5.** Linear independence: over a duplicate-free address list, a vanishing combination of
point potentials has vanishing coefficients. -/
theorem lincomb_indep {l : List (Word (Child b))} (hl : NodupL l) {c : Word (Child b) → QStar}
    (h : FinPot.Eqv (lincomb l c) FinPot.zero) : ∀ w, InL w l → c w = 𝟘 := fun w hw => by
  have e := h w
  rw [lincomb_fn_nodup hl, memB_true hw, ind_true, one_mul] at e
  exact e

/-! ## N1, N2, N5: the infinite carrier for `b ≥ 1`; the degenerate carrier for `b = 0` -/

/-- The duplicate-free list of the ray addresses `c^k`, `k < n`. -/
def rayList (c : Child b) : TreeN → List (Word (Child b))
  | [] => []
  | _ :: n => rayW c n :: rayList c n

theorem rayList_depth (c : Child b) : (n : TreeN) → ∀ x, InL x (rayList c n) → PathLT (depth x) n
  | [], _, h => h.elim
  | u :: n, x, h => by
    cases h with
    | inl e => rw [e, depth_rayW]; exact TreeN.lt_cons_self u n
    | inr h => exact TreeN.lt_trans (rayList_depth c n x h) (TreeN.lt_cons_self u n)

theorem rayList_nodup (c : Child b) : (n : TreeN) → NodupL (rayList c n)
  | [] => trivial
  | _ :: n => ⟨fun h => by
      have h' := rayList_depth c n _ h
      rw [depth_rayW] at h'
      exact TreeN.lt_irrefl n h', rayList_nodup c n⟩

theorem rayList_mem (c : Child b) : (n : TreeN) → ∀ k, PathLT k n → InL (rayW c k) (rayList c n)
  | [], k, h => absurd h (TreeN.not_lt_zero k)
  | u :: n, k, h => by
    cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ (by cases u; exact h)) with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h' => exact Or.inr (rayList_mem c n k h')

/-- **N1.** Arbitrarily deep addresses: for every depth `n` the ray address `c^n` has depth `n`. -/
theorem deep_address (c : Child b) (n : TreeN) : depth (rayW c n) = n := depth_rayW c n

theorem rayW_injective (c : Child b) {k k' : TreeN} (h : rayW c k = rayW c k') : k = k' := by
  rw [← depth_rayW c k, h, depth_rayW]

/-- **Arbitrarily large linearly independent families** (`b ≥ 1`, witnessed by `c`): for every
`n`, the point potentials of the `n` pairwise distinct addresses `c^k` (`k < n`) are linearly
independent. -/
theorem ray_family_indep (c : Child b) (n : TreeN) :
    NodupL (rayList c n) ∧ (∀ k, PathLT k n → InL (rayW c k) (rayList c n)) ∧
      (∀ k k', rayW c k = rayW c k' → k = k') ∧
      ∀ coeff : Word (Child b) → QStar, FinPot.Eqv (lincomb (rayList c n) coeff) FinPot.zero →
        ∀ k, PathLT k n → coeff (rayW c k) = 𝟘 :=
  ⟨rayList_nodup c n, rayList_mem c n, fun _ _ h => rayW_injective c h,
   fun _ h k hk => lincomb_indep (rayList_nodup c n) h _ (rayList_mem c n k hk)⟩

/-- **N5.** No finite address list carries every point potential (`b ≥ 1`). -/
theorem no_finite_carrier (c : Child b) (l : List (Word (Child b))) :
    ∃ u, ¬ InL u l ∧ ∀ x, InL x l → (pointPot u).fn x = 𝟘 := by
  refine ⟨rayW c (succ (maxDepth l)), fun h => ?_, fun x hx => pointPot_ne (fun e => ?_)⟩
  · have h1 := depth_le_maxDepth l _ h
    rw [depth_rayW] at h1
    exact TreeN.not_lt_of_le h1 (TreeN.lt_succ_self _)
  · have h1 := depth_le_maxDepth l _ hx
    rw [e, depth_rayW] at h1
    exact TreeN.not_lt_of_le h1 (TreeN.lt_succ_self _)

/-- For `b = 0` the only address is the root. -/
theorem arity_zero_word : (w : Word (Child TreeN.zero)) → w = []
  | [] => rfl
  | c :: _ => (Child.zero_empty c).elim

/-- **`b = 0`:** the carrier `F₀(0)` is one-dimensional, spanned by the root point potential. -/
theorem arity_zero_expand (f : FinPot TreeN.zero) :
    FinPot.Eqv f ((pointPot []).smul (f.fn [])) := fun x => by
  rw [arity_zero_word x]
  show f.fn [] = f.fn [] * pt ([] : Word (Child TreeN.zero)) []
  rw [pt_self, mul_one]

/-! ## The operator carrier `GEnd b` -/

/-- **A global linear endomorphism of `F₀(b)`**: a map on finitely supported potentials that
respects the extensional equivalence and is additive and homogeneous (up to `FinPot.Eqv`).  It acts
on the entire infinite addressed carrier; no finite subtree is chosen. -/
structure GEnd (b : TreeN) where
  app : FinPot b → FinPot b
  congr : ∀ u v : FinPot b, FinPot.Eqv u v → FinPot.Eqv (app u) (app v)
  map_add : ∀ u v : FinPot b, FinPot.Eqv (app (u.add v)) ((app u).add (app v))
  map_smul : ∀ (a : QStar) (u : FinPot b), FinPot.Eqv (app (u.smul a)) ((app u).smul a)

namespace GEnd

/-- **E9. Extensional operator equality**: equal values on every potential at every address. -/
def Eqv (A B : GEnd b) : Prop := ∀ u x, (A.app u).fn x = (B.app u).fn x

theorem Eqv.refl (A : GEnd b) : Eqv A A := fun _ _ => rfl

theorem Eqv.symm {A B : GEnd b} (h : Eqv A B) : Eqv B A := fun u x => (h u x).symm

theorem Eqv.trans {A B C : GEnd b} (h₁ : Eqv A B) (h₂ : Eqv B C) : Eqv A C :=
  fun u x => (h₁ u x).trans (h₂ u x)

/-- The zero operator. -/
def zero : GEnd b where
  app := fun _ => FinPot.zero
  congr := fun _ _ _ => FinPot.Eqv.refl _
  map_add := fun _ _ _ => (add_zero (𝟘 : QStar)).symm
  map_smul := fun a _ _ => (mul_zero a).symm

/-- The identity operator. -/
def id : GEnd b where
  app := fun u => u
  congr := fun _ _ h => h
  map_add := fun _ _ => FinPot.Eqv.refl _
  map_smul := fun _ _ => FinPot.Eqv.refl _

/-- Operator sum. -/
def add (A B : GEnd b) : GEnd b where
  app := fun u => (A.app u).add (B.app u)
  congr := fun u v h => pot_add_congr (A.congr u v h) (B.congr u v h)
  map_add := fun u v x => by
    show (A.app (u.add v)).fn x + (B.app (u.add v)).fn x =
      (A.app u).fn x + (B.app u).fn x + ((A.app v).fn x + (B.app v).fn x)
    rw [A.map_add u v x, B.map_add u v x]
    exact add_add_add_comm _ _ _ _
  map_smul := fun a u x => by
    show (A.app (u.smul a)).fn x + (B.app (u.smul a)).fn x =
      a * ((A.app u).fn x + (B.app u).fn x)
    rw [A.map_smul a u x, B.map_smul a u x]
    exact (left_distrib _ _ _).symm

/-- Scalar multiple. -/
def smul (a : QStar) (A : GEnd b) : GEnd b where
  app := fun u => (A.app u).smul a
  congr := fun u v h => pot_smul_congr a (A.congr u v h)
  map_add := fun u v x => by
    show a * (A.app (u.add v)).fn x = a * (A.app u).fn x + a * (A.app v).fn x
    rw [A.map_add u v x]
    exact left_distrib _ _ _
  map_smul := fun c u x => by
    show a * (A.app (u.smul c)).fn x = c * (a * (A.app u).fn x)
    rw [A.map_smul c u x]
    exact mul_left_comm _ _ _

/-- Negative. -/
def neg (A : GEnd b) : GEnd b where
  app := fun u => (A.app u).neg
  congr := fun u v h => pot_neg_congr (A.congr u v h)
  map_add := fun u v x => by
    show -(A.app (u.add v)).fn x = -(A.app u).fn x + -(A.app v).fn x
    rw [A.map_add u v x]
    exact neg_add _ _
  map_smul := fun c u x => by
    show -(A.app (u.smul c)).fn x = c * -(A.app u).fn x
    rw [A.map_smul c u x]
    exact (mul_neg _ _).symm

/-- **Operator composition** `(A ∘ B) u = A (B u)`. -/
def comp (A B : GEnd b) : GEnd b where
  app := fun u => A.app (B.app u)
  congr := fun u v h => A.congr _ _ (B.congr u v h)
  map_add := fun u v => FinPot.Eqv.trans (A.congr _ _ (B.map_add u v)) (A.map_add _ _)
  map_smul := fun a u => FinPot.Eqv.trans (A.congr _ _ (B.map_smul a u)) (A.map_smul _ _)

/-- Difference and commutator `[A, B] = AB − BA`. -/
def sub (A B : GEnd b) : GEnd b := add A (neg B)

def comm (A B : GEnd b) : GEnd b := sub (comp A B) (comp B A)

/-- Finite sums of operators over an explicit list (no infinite sum). -/
def gsum {ι : Type} : List ι → (ι → GEnd b) → GEnd b
  | [], _ => zero
  | i :: l, F => add (F i) (gsum l F)

theorem gsum_fn {ι : Type} (l : List ι) (F : ι → GEnd b) (u : FinPot b) (x : Word (Child b)) :
    ((gsum l F).app u).fn x = sumL l (fun i => ((F i).app u).fn x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    show ((F i).app u).fn x + ((gsum l F).app u).fn x = _
    rw [ih]
    rfl

/-! ### E1: well-definedness — values respect `FinPot.Eqv`, operations respect `GEnd.Eqv` -/

theorem app_congr (A : GEnd b) {u v : FinPot b} (h : FinPot.Eqv u v) (x : Word (Child b)) :
    (A.app u).fn x = (A.app v).fn x := A.congr u v h x

theorem add_congr {A A' B B' : GEnd b} (hA : Eqv A A') (hB : Eqv B B') : Eqv (add A B) (add A' B') :=
  fun u x => by
    show (A.app u).fn x + (B.app u).fn x = (A'.app u).fn x + (B'.app u).fn x
    rw [hA u x, hB u x]

theorem smul_congr (a : QStar) {A A' : GEnd b} (h : Eqv A A') : Eqv (smul a A) (smul a A') :=
  fun u x => by
    show a * (A.app u).fn x = a * (A'.app u).fn x
    rw [h u x]

theorem neg_congr {A A' : GEnd b} (h : Eqv A A') : Eqv (neg A) (neg A') := fun u x => by
  show -(A.app u).fn x = -(A'.app u).fn x
  rw [h u x]

theorem comp_congr {A A' B B' : GEnd b} (hA : Eqv A A') (hB : Eqv B B') :
    Eqv (comp A B) (comp A' B') := fun u x =>
  (A.congr _ _ (hB u) x).trans (hA (B'.app u) x)

theorem comm_congr {A A' B B' : GEnd b} (hA : Eqv A A') (hB : Eqv B B') :
    Eqv (comm A B) (comm A' B') :=
  add_congr (comp_congr hA hB) (neg_congr (comp_congr hB hA))

/-- Linear maps send the zero potential to zero. -/
theorem map_zero (A : GEnd b) : FinPot.Eqv (A.app FinPot.zero) FinPot.zero := fun x => by
  have e : FinPot.Eqv (FinPot.zero : FinPot b) (FinPot.smul 𝟘 FinPot.zero) := fun _ => (mul_zero _).symm
  rw [A.congr _ _ e x, A.map_smul 𝟘 FinPot.zero x]
  exact zero_mul _

theorem map_neg (A : GEnd b) (u : FinPot b) : FinPot.Eqv (A.app u.neg) (A.app u).neg := fun x => by
  have e : FinPot.Eqv u.neg (u.smul (-𝟙)) := fun y => by
    show -u.fn y = -𝟙 * u.fn y
    rw [neg_mul, one_mul]
  rw [A.congr _ _ e x, A.map_smul _ u x]
  show -𝟙 * (A.app u).fn x = -(A.app u).fn x
  rw [neg_mul, one_mul]

/-! ### E2: additive laws -/

theorem add_comm' (A B : GEnd b) : Eqv (add A B) (add B A) := fun _ _ => add_comm _ _

theorem add_assoc' (A B C : GEnd b) : Eqv (add (add A B) C) (add A (add B C)) :=
  fun _ _ => add_assoc _ _ _

theorem zero_add' (A : GEnd b) : Eqv (add zero A) A := fun _ _ => zero_add _

theorem add_zero' (A : GEnd b) : Eqv (add A zero) A := fun _ _ => add_zero _

theorem add_neg' (A : GEnd b) : Eqv (add A (neg A)) zero := fun _ _ => add_neg_cancel _

/-! ### E3: scalar laws -/

theorem one_smul' (A : GEnd b) : Eqv (smul 𝟙 A) A := fun _ _ => one_mul _

theorem smul_smul' (a c : QStar) (A : GEnd b) : Eqv (smul a (smul c A)) (smul (a * c) A) :=
  fun _ _ => (mul_assoc _ _ _).symm

theorem smul_add' (a : QStar) (A B : GEnd b) : Eqv (smul a (add A B)) (add (smul a A) (smul a B)) :=
  fun _ _ => left_distrib _ _ _

theorem add_smul' (a c : QStar) (A : GEnd b) : Eqv (smul (a + c) A) (add (smul a A) (smul c A)) :=
  fun _ _ => right_distrib _ _ _

theorem zero_smul' (A : GEnd b) : Eqv (smul 𝟘 A) zero := fun _ _ => zero_mul _

/-! ### E4–E5: associativity and identity laws (literal equalities) -/

/-- **E4.** Composition is associative — as a literal equality of operators. -/
theorem comp_assoc (A B C : GEnd b) : comp (comp A B) C = comp A (comp B C) := rfl

/-- **E5.** Identity laws (literal equalities). -/
theorem id_comp (A : GEnd b) : comp id A = A := rfl

theorem comp_id (A : GEnd b) : comp A id = A := rfl

theorem comp_assoc_eqv (A B C : GEnd b) : Eqv (comp (comp A B) C) (comp A (comp B C)) :=
  Eqv.refl _

/-! ### E6–E8: distributivity and scalar compatibility -/

/-- **E6.** Left distributivity `A (B + C) = AB + AC`. -/
theorem comp_add (A B C : GEnd b) : Eqv (comp A (add B C)) (add (comp A B) (comp A C)) :=
  fun u x => A.map_add (B.app u) (C.app u) x

/-- **E7.** Right distributivity `(A + B) C = AC + BC`. -/
theorem add_comp (A B C : GEnd b) : Eqv (comp (add A B) C) (add (comp A C) (comp B C)) :=
  fun _ _ => rfl

/-- **E8.** Scalar compatibility `A (aB) = a (AB) = (aA) B`. -/
theorem comp_smul (a : QStar) (A B : GEnd b) : Eqv (comp A (smul a B)) (smul a (comp A B)) :=
  fun u x => A.map_smul a (B.app u) x

theorem smul_comp (a : QStar) (A B : GEnd b) : Eqv (comp (smul a A) B) (smul a (comp A B)) :=
  fun _ _ => rfl

theorem comp_zero (A : GEnd b) : Eqv (comp A zero) zero := fun _ x => A.map_zero x

theorem zero_comp (A : GEnd b) : Eqv (comp zero A) zero := fun _ _ => rfl

theorem comp_neg (A B : GEnd b) : Eqv (comp A (neg B)) (neg (comp A B)) :=
  fun u x => A.map_neg (B.app u) x

theorem neg_comp (A B : GEnd b) : Eqv (comp (neg A) B) (neg (comp A B)) := fun _ _ => rfl

theorem comp_sub (A B C : GEnd b) : Eqv (comp A (sub B C)) (sub (comp A B) (comp A C)) :=
  Eqv.trans (comp_add A B (neg C)) (add_congr (Eqv.refl _) (comp_neg A C))

theorem sub_comp (A B C : GEnd b) : Eqv (comp (sub A B) C) (sub (comp A C) (comp B C)) :=
  fun _ _ => rfl

/-- The commutator is antisymmetric. -/
theorem comm_antisymm (A B : GEnd b) : Eqv (comm B A) (neg (comm A B)) := fun u x => by
  show (B.app (A.app u)).fn x + -(A.app (B.app u)).fn x =
    -((A.app (B.app u)).fn x + -(B.app (A.app u)).fn x)
  rw [neg_add, neg_neg, add_comm]

theorem comm_self (A : GEnd b) : Eqv (comm A A) zero := fun _ _ => add_neg_cancel _

/-! ### Finite sums of operators -/

theorem gsum_congr {ι : Type} (l : List ι) {F G : ι → GEnd b} (h : ∀ i, InL i l → Eqv (F i) (G i)) :
    Eqv (gsum l F) (gsum l G) := fun u x => by
  rw [gsum_fn, gsum_fn]
  exact sumL_congr fun i hi => h i hi u x

theorem comp_gsum {ι : Type} (A : GEnd b) (l : List ι) (F : ι → GEnd b) :
    Eqv (comp A (gsum l F)) (gsum l (fun i => comp A (F i))) := by
  induction l with
  | nil => exact comp_zero A
  | cons i l ih => exact Eqv.trans (comp_add _ _ _) (add_congr (Eqv.refl _) ih)

theorem gsum_comp {ι : Type} (l : List ι) (F : ι → GEnd b) (A : GEnd b) :
    Eqv (comp (gsum l F) A) (gsum l (fun i => comp (F i) A)) := by
  induction l with
  | nil => exact zero_comp A
  | cons i l ih => exact Eqv.trans (add_comp _ _ _) (add_congr (Eqv.refl _) ih)

/-! ## The scalar subalgebra and the matrix correspondence (§6) -/

/-- Scalar operators `a · id`.  The scalars `QStar` are *represented* here; they are a
prerequisite of the construction, not derived from it. -/
def scalar (a : QStar) : GEnd b := smul a id

theorem scalar_injective {a c : QStar} (h : Eqv (scalar (b := b) a) (scalar c)) : a = c := by
  have e := h (pointPot []) []
  show a = c
  have e' : a * 𝟙 = c * 𝟙 := by
    rw [← pointPot_self (b := b) []]
    exact e
  rw [mul_one, mul_one] at e'
  exact e'

/-- The matrix entry `A(x, w) := (A δ_w)(x)`; for fixed `w` it vanishes outside the finite
support witness of `A δ_w` (column finiteness). -/
def ent (A : GEnd b) (x w : Word (Child b)) : QStar := (A.app (pointPot w)).fn x

theorem ent_col_finite (A : GEnd b) (w x : Word (Child b)) (hx : ¬ InL x (A.app (pointPot w)).supp) :
    ent A x w = 𝟘 := (A.app (pointPot w)).vanish x hx

/-- Action on a finite combination of point potentials. -/
theorem app_lincomb (A : GEnd b) (l : List (Word (Child b))) (c : Word (Child b) → QStar)
    (x : Word (Child b)) : (A.app (lincomb l c)).fn x = sumL l (fun w => c w * ent A x w) := by
  induction l with
  | nil => exact A.map_zero x
  | cons w l ih =>
    show (A.app ((FinPot.smul (c w) (pointPot w)).add (lincomb l c))).fn x = _
    rw [A.map_add _ _ x]
    show (A.app (FinPot.smul (c w) (pointPot w))).fn x + (A.app (lincomb l c)).fn x = _
    rw [A.map_smul _ _ x, ih]
    rfl

/-- **Matrix correspondence**: every global operator acts by the finite column sum
`(A f)(x) = Σ_{w ∈ supp f} A(x, w) f(w)` over the (deduplicated) support witness of `f`. -/
theorem app_matrix (A : GEnd b) (f : FinPot b) (x : Word (Child b)) :
    (A.app f).fn x = sumL (dedupW f.supp) (fun w => f.fn w * ent A x w) :=
  (A.congr _ _ (expand_eqv f) x).trans (app_lincomb A _ _ x)

/-- **Extensionality on point potentials**: an operator is determined by its matrix entries. -/
theorem ext_point {A B : GEnd b} (h : ∀ w x, ent A x w = ent B x w) : Eqv A B := fun f x => by
  rw [app_matrix A f x, app_matrix B f x]
  exact sumL_congr fun w _ => by rw [h w x]

theorem eqv_iff_ent (A B : GEnd b) : Eqv A B ↔ ∀ w x, ent A x w = ent B x w :=
  ⟨fun h w x => h (pointPot w) x, ext_point⟩

/-- **`b = 0`:** every global operator is a scalar, so `End(F₀(0)) ≅ QStar` is commutative. -/
theorem arity_zero_scalar (A : GEnd TreeN.zero) : Eqv A (scalar (ent A [] [])) :=
  ext_point fun w x => by
    rw [arity_zero_word w, arity_zero_word x]
    show ent A [] [] = ent A [] [] * pt ([] : Word (Child TreeN.zero)) []
    rw [pt_self, mul_one]

theorem arity_zero_comm (A B : GEnd TreeN.zero) : Eqv (comp A B) (comp B A) := by
  refine Eqv.trans (comp_congr (arity_zero_scalar A) (arity_zero_scalar B)) ?_
  refine Eqv.trans ?_ (comp_congr (arity_zero_scalar B) (arity_zero_scalar A)).symm
  exact fun _ _ => mul_left_comm _ _ _

end GEnd

end GlobalOp

end LocalStar
end
