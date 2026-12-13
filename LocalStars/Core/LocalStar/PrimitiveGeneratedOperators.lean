module

public import LocalStar.GlobalPrefixOperators
public import LocalStar.GlobalLaplacian

@[expose] public section

/-!
# Task 25 — P4–P7, P9-arity. Root projection, global matrix units, finite generation and the
# global Laplacian from primitive forward/backward word operations

Everything is built from the forward generators `S_c = shiftGen c`, the backward generators
`R_c = backGen c`, the identity, finite sums over the established child enumeration
`Child.enum b`, `QStar` scalars and composition.

* **Root projection** `P_root := Id − Σ_c S_c ∘ R_c` (`rootProj`), with
  `(P_root f)(x) = [x = []] f(x)` (`rootProj_fn`), point actions, and extensional equality with the
  established coordinate projection `projS [[]]` (`rootProj_eq_projS`).
* **Global matrix units** `E_{u,v} := S_u ∘ P_root ∘ R_v` (`matUnit`), with
  `(E_{u,v} f)(x) = [x = u] f(v)` (`matUnit_fn`), point and entry formulas, the multiplication law
  `E_{u,v} ∘ E_{x,y} = [v = x] E_{u,y}` (`matUnit_mul`, `matUnit_mul_eq`, `matUnit_mul_ne`),
  and the identification with zero extensions (`matUnit_eq_matExt`).
* **Finite local matrix recovery**: `matExt S M = Σ_{u,v ∈ S} M(u,v) E_{u,v}` for duplicate-free
  `S` (`matExt_units`).
* **Generated operator class** `PrimGen` (closure of `{S_c, R_c, Id}` under `+`, `QStar`-scaling,
  `∘` and extensional equality — no infinite sums): all word shifts, backward words, `P_root`,
  matrix units, finite-coordinate operators `matExt S M`, coordinate projections and the global
  Laplacian are generated (`primGen_matExt`, `primGen_lapOp`, …).
* **Global Laplacian identity** `L∞ = (b+1)·Id − P_root − Σ_c (S_c + R_c)` with `b + 1` the
  established image `natCast (succ b)` in `QStar` (`lapOp_generated`), valid for every `b`
  including `b = 0`, where `L∞ = 0` (`lapOp_arity_zero`) and `P_root = Id` (`rootProj_arity_zero`).
* **The generated class is proper for `b ≥ 1`**: every generated operator has a finite depth band
  (`primGen_band`), while the collapse operator `C f = (Σ_x f(x)) δ_[]` — formally the infinite sum
  `Σ_w E_{[],w}` — has none (`collapse_not_primGen`, `primGen_proper`); for `b = 0` every operator
  is generated (`primGen_arity_zero`).
* **Arity classification** of the forward/backward relations: for every `b` with a child,
  `R_c ∘ S_c = Id` while `S_c ∘ R_c ≠ Id` and the two products do not commute
  (`back_shift_noncomm`); for `b = 1`, `S_c ∘ R_c = Id − P_root` (`arity_one_prefProj`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd

variable {b : TreeN}

/-! ## The sum of the prefix projections and the root projection -/

theorem pt_root_cons (d : Child b) (y : Word (Child b)) : pt ([] : Word (Child b)) (d :: y) = 𝟘 :=
  pt_ne (fun h => nomatch h)

theorem appL_cons_ne_self (u : Word (Child b)) (d : Child b) (z : Word (Child b)) : appL u (d :: z) ≠ u :=
  fun h => nomatch WordAlg.appL_left_cancel (h.trans (appL_nil u).symm)

theorem shiftGen_root (c : Child b) (f : FinPot b) : ((shiftGen c).app f).fn [] = 𝟘 :=
  shiftFn_none (u := [c]) (x := []) f.fn rfl

/-- The finite operator sum `Σ_c S_c ∘ R_c` over the established child enumeration. -/
def prefSum : GEnd b := gsum (Child.enum b) (fun c => prefProj [c])

theorem prefProj_gen_cons (c d : Child b) (y : Word (Child b)) (f : FinPot b) :
    ((prefProj [c]).app f).fn (d :: y) = pt d c * f.fn (d :: y) := by
  match decEq c d with
  | isTrue e =>
    rw [e, pt_self, one_mul]
    exact prefProj_appL [d] y f
  | isFalse ne =>
    rw [pt_ne ne, zero_mul]
    exact prefProj_none (by
      show (if c = d then stripPre [] y else none) = none
      rw [ite_eq_right ne]) f

theorem prefSum_root (f : FinPot b) : ((prefSum (b := b)).app f).fn [] = 𝟘 := by
  unfold prefSum
  rw [gsum_fn]
  exact sumL_eq_zero fun c _ => prefProj_none rfl f

theorem prefSum_cons (d : Child b) (y : Word (Child b)) (f : FinPot b) :
    ((prefSum (b := b)).app f).fn (d :: y) = f.fn (d :: y) := by
  unfold prefSum
  rw [gsum_fn, sumL_congr (fun c _ => prefProj_gen_cons c d y f)]
  exact sumL_pt_mem (Child.nodup_enum b) (Child.mem_enum b d) _

/-- **The root projection reconstructed from the word operators**: `P_root = Id − Σ_c S_c ∘ R_c`. -/
def rootProj : GEnd b := sub id prefSum

/-- `(P_root f)(x) = [x = []] f(x)`. -/
theorem rootProj_fn (f : FinPot b) (x : Word (Child b)) :
    ((rootProj (b := b)).app f).fn x = pt [] x * f.fn x := by
  show f.fn x + -((prefSum (b := b)).app f).fn x = pt [] x * f.fn x
  cases x with
  | nil => rw [prefSum_root, neg_zero, add_zero, pt_self, one_mul]
  | cons d y => rw [prefSum_cons, add_neg_cancel, pt_root_cons, zero_mul]

/-- `P_root δ_[] = δ_[]`. -/
theorem rootProj_point_root : FinPot.Eqv ((rootProj (b := b)).app (pointPot [])) (pointPot []) :=
  fun x => by
    rw [rootProj_fn]
    show pt [] x * pt [] x = pt [] x
    exact pt_mul_self _ _

/-- `P_root δ_w = 0` for every nonempty word `w`. -/
theorem rootProj_point_ne {w : Word (Child b)} (hw : w ≠ []) :
    FinPot.Eqv ((rootProj (b := b)).app (pointPot w)) FinPot.zero := fun x => by
  rw [rootProj_fn]
  show pt [] x * pt w x = 𝟘
  match decEq x [] with
  | isTrue e => rw [e, pt_ne (fun h => hw h.symm), mul_zero]
  | isFalse ne => rw [pt_ne ne, zero_mul]

theorem ind_memB_root (x : Word (Child b)) : ind (memB x [[]]) = pt [] x := by
  match decEq x [] with
  | isTrue e => rw [e, pt_self, memB_true (show InL ([] : Word (Child b)) [[]] from Or.inl rfl), ind_true]
  | isFalse ne =>
    have hn : ¬ InL x [[]] := fun h => by
      cases h with
      | inl e => exact ne e
      | inr h => exact h.elim
    rw [pt_ne ne, memB_false hn, ind_false]

/-- **Reconstruction of the root coordinate projection**: `Id − Σ_c S_c ∘ R_c = projS [[]]`. -/
theorem rootProj_eq_projS : Eqv (rootProj (b := b)) (projS [[]]) := fun f x => by
  rw [rootProj_fn, projS_fn, ind_memB_root]

/-- `P_root` is idempotent. -/
theorem rootProj_idem : Eqv (comp (rootProj (b := b)) rootProj) rootProj := fun f x => by
  show ((rootProj (b := b)).app ((rootProj (b := b)).app f)).fn x = ((rootProj (b := b)).app f).fn x
  rw [rootProj_fn, rootProj_fn, ← mul_assoc, pt_mul_self]

/-- `P_root ≠ 0` (it fixes `δ_[]`). -/
theorem rootProj_ne_zero : ¬ Eqv (rootProj (b := b)) zero := fun h =>
  one_ne_zero' ((pointPot_self (b := b) []).symm.trans ((rootProj_point_root []).symm.trans (h _ [])))

/-- `R_c ∘ P_root = 0`: the root has no `c`-prefixed part. -/
theorem back_rootProj (c : Child b) : Eqv (comp (backGen c) (rootProj (b := b))) zero := fun f y => by
  show ((rootProj (b := b)).app f).fn (c :: y) = 𝟘
  rw [rootProj_fn, pt_root_cons, zero_mul]

/-- `P_root ∘ S_c = 0`: shifted potentials vanish at the root. -/
theorem rootProj_shift (c : Child b) : Eqv (comp (rootProj (b := b)) (shiftGen c)) zero := fun f x => by
  show ((rootProj (b := b)).app ((shiftGen c).app f)).fn x = 𝟘
  rw [rootProj_fn]
  cases x with
  | nil => rw [shiftGen_root c f, mul_zero]
  | cons d y => rw [pt_root_cons, zero_mul]

/-! ## Global matrix units -/

/-- **The global matrix unit** `E_{u,v} = S_u ∘ P_root ∘ R_v`. -/
def matUnit (u v : Word (Child b)) : GEnd b := comp (shiftWord u) (comp rootProj (backWord v))

/-- `(E_{u,v} f)(x) = [x = u] f(v)`. -/
theorem matUnit_fn (u v : Word (Child b)) (f : FinPot b) (x : Word (Child b)) :
    ((matUnit u v).app f).fn x = pt u x * f.fn v := by
  show shiftFn u ((comp rootProj (backWord v)).app f).fn x = pt u x * f.fn v
  cases e : stripPre u x with
  | none =>
    have hu : stripPre u u = some [] := by
      have h0 := stripPre_appL u []
      rw [appL_nil] at h0
      exact h0
    rw [shiftFn_none _ e, pt_ne (fun h => by rw [h, hu] at e; exact nomatch e), zero_mul]
  | some y =>
    rw [shiftFn_some _ e]
    show ((rootProj (b := b)).app ((backWord v).app f)).fn y = pt u x * f.fn v
    rw [rootProj_fn, eq_of_stripPre u x y e]
    cases y with
    | nil =>
      show pt [] [] * f.fn (appL v []) = pt u (appL u []) * f.fn v
      rw [appL_nil, appL_nil, pt_self, pt_self]
    | cons d z => rw [pt_root_cons, zero_mul, pt_ne (appL_cons_ne_self u d z), zero_mul]

/-- `E_{u,v} δ_v = δ_u`. -/
theorem matUnit_point_self (u v : Word (Child b)) :
    FinPot.Eqv ((matUnit u v).app (pointPot v)) (pointPot u) := fun x => by
  rw [matUnit_fn, pointPot_self, mul_one]
  rfl

/-- `E_{u,v} δ_w = 0` for `w ≠ v`. -/
theorem matUnit_point_ne (u : Word (Child b)) {v w : Word (Child b)} (h : w ≠ v) :
    FinPot.Eqv ((matUnit u v).app (pointPot w)) FinPot.zero := fun x => by
  rw [matUnit_fn, pointPot_ne (fun e => h e.symm), mul_zero]
  rfl

/-- Matrix entries: `E_{u,v}(x, w) = [x = u][w = v]`. -/
theorem matUnit_ent (u v x w : Word (Child b)) : ent (matUnit u v) x w = pt u x * pt w v :=
  matUnit_fn u v (pointPot w) x

/-- **Multiplication law**: `E_{u,v} ∘ E_{x,y} = [v = x] · E_{u,y}`. -/
theorem matUnit_mul (u v x y : Word (Child b)) :
    Eqv (comp (matUnit u v) (matUnit x y)) (smul (pt x v) (matUnit u y)) := fun f z => by
  show ((matUnit u v).app ((matUnit x y).app f)).fn z = pt x v * ((matUnit u y).app f).fn z
  rw [matUnit_fn, matUnit_fn, matUnit_fn]
  exact mul_left_comm _ _ _

theorem matUnit_mul_eq (u v y : Word (Child b)) :
    Eqv (comp (matUnit u v) (matUnit v y)) (matUnit u y) := fun f z => by
  rw [matUnit_mul u v v y f z]
  show pt v v * _ = _
  rw [pt_self, one_mul]

theorem matUnit_mul_ne (u : Word (Child b)) {v x : Word (Child b)} (y : Word (Child b)) (h : v ≠ x) :
    Eqv (comp (matUnit u v) (matUnit x y)) zero := fun f z => by
  rw [matUnit_mul u v x y f z]
  show pt x v * _ = 𝟘
  rw [pt_ne h, zero_mul]

theorem ind_memB_pt {S : List (Word (Child b))} {u : Word (Child b)} (hu : InL u S) (x : Word (Child b)) :
    ind (memB x S) * pt u x = pt u x := by
  match decEq x u with
  | isTrue e => rw [e, memB_true hu, ind_true, one_mul]
  | isFalse ne => rw [pt_ne ne, mul_zero]

/-- A matrix unit is the zero extension of the elementary matrix over any duplicate-free
coordinate list containing both addresses. -/
theorem matUnit_eq_matExt {S : List (Word (Child b))} (hS : NodupL S) {u v : Word (Child b)}
    (hu : InL u S) (hv : InL v S) : Eqv (matUnit u v) (matExt S (fun x y => pt u x * pt v y)) :=
  fun f x => by
    rw [matUnit_fn, matExt_fn, sumL_congr (f := fun y => pt u x * pt v y * f.fn y)
      (g := fun y => pt u x * (pt v y * f.fn y)) (fun y _ => mul_assoc _ _ _), sumL_mul_left S (pt u x), sumL_pt_mem hS hv, ← mul_assoc, ind_memB_pt hu]

/-- **Finite local matrix recovery**: for duplicate-free `S`,
`matExt S M = Σ_{u ∈ S} Σ_{v ∈ S} M(u,v) · E_{u,v}`. -/
theorem matExt_units {S : List (Word (Child b))} (hS : NodupL S) (M : Word (Child b) → Word (Child b) → QStar) :
    Eqv (matExt S M) (gsum S (fun u => gsum S (fun v => smul (M u v) (matUnit u v)))) := fun f x => by
  rw [matExt_fn, gsum_fn]
  have e : ∀ u, ((gsum S (fun v => smul (M u v) (matUnit u v))).app f).fn x =
      pt x u * sumL S (fun v => M u v * f.fn v) := fun u => by
    rw [gsum_fn, ← sumL_mul_left]
    refine sumL_congr fun v _ => ?_
    show M u v * ((matUnit u v).app f).fn x = _
    rw [matUnit_fn, pt_comm]
    exact mul_left_comm _ _ _
  rw [sumL_congr (fun u _ => e u), sumL_pt hS x]

/-! ## The class generated by the primitive word operations -/

/-- **Operators generated by the primitive word operations**: the closure of the forward
generators `S_c`, the backward generators `R_c` and the identity under finite sums,
`QStar`-scaling, composition and extensional operator equality.  No infinite sum is allowed. -/
inductive PrimGen : GEnd b → Prop
  | shift (c : Child b) : PrimGen (shiftGen c)
  | back (c : Child b) : PrimGen (backGen c)
  | ident : PrimGen id
  | add {A B : GEnd b} : PrimGen A → PrimGen B → PrimGen (add A B)
  | smul (a : QStar) {A : GEnd b} : PrimGen A → PrimGen (smul a A)
  | comp {A B : GEnd b} : PrimGen A → PrimGen B → PrimGen (comp A B)
  | congr {A B : GEnd b} : Eqv A B → PrimGen A → PrimGen B

theorem primGen_zero : PrimGen (zero : GEnd b) := PrimGen.congr (zero_smul' id) (PrimGen.smul 𝟘 PrimGen.ident)

theorem primGen_neg {A : GEnd b} (h : PrimGen A) : PrimGen (neg A) :=
  PrimGen.congr (fun f x => by
    show -𝟙 * (A.app f).fn x = -(A.app f).fn x
    rw [neg_mul, one_mul]) (PrimGen.smul (-𝟙) h)

theorem primGen_sub {A B : GEnd b} (hA : PrimGen A) (hB : PrimGen B) : PrimGen (sub A B) :=
  PrimGen.add hA (primGen_neg hB)

theorem primGen_gsum {ι : Type} (l : List ι) {F : ι → GEnd b} (h : ∀ i, InL i l → PrimGen (F i)) :
    PrimGen (gsum l F) := by
  induction l with
  | nil => exact primGen_zero
  | cons i l ih => exact PrimGen.add (h i (Or.inl rfl)) (ih fun j hj => h j (Or.inr hj))

theorem primGen_scalar (a : QStar) : PrimGen (scalar (b := b) a) := PrimGen.smul a PrimGen.ident

/-- Every forward word shift is generated. -/
theorem primGen_shiftWord : (u : Word (Child b)) → PrimGen (shiftWord u)
  | [] => PrimGen.congr shiftWord_nil.symm PrimGen.ident
  | c :: u => PrimGen.congr (shiftWord_cons c u).symm (PrimGen.comp (PrimGen.shift c) (primGen_shiftWord u))

/-- Every backward word operation is generated. -/
theorem primGen_backWord : (u : Word (Child b)) → PrimGen (backWord u)
  | [] => PrimGen.congr backWord_nil.symm PrimGen.ident
  | c :: u => PrimGen.congr (backWord_cons c u).symm (PrimGen.comp (primGen_backWord u) (PrimGen.back c))

theorem primGen_rootProj : PrimGen (rootProj (b := b)) :=
  primGen_sub PrimGen.ident (primGen_gsum _ fun c _ => PrimGen.comp (PrimGen.shift c) (PrimGen.back c))

theorem primGen_matUnit (u v : Word (Child b)) : PrimGen (matUnit u v) :=
  PrimGen.comp (primGen_shiftWord u) (PrimGen.comp primGen_rootProj (primGen_backWord v))

/-- **Every finite-coordinate matrix operator is generated** by the primitive forward and backward
word operations (finite sums, scalars, composition, identity). -/
theorem primGen_matExt {S : List (Word (Child b))} (hS : NodupL S) (M : Word (Child b) → Word (Child b) → QStar) :
    PrimGen (matExt S M) :=
  PrimGen.congr (matExt_units hS M).symm
    (primGen_gsum S fun u _ => primGen_gsum S fun v _ => PrimGen.smul _ (primGen_matUnit u v))

/-- Coordinate projections onto finite address lists are generated. -/
theorem primGen_projS {S : List (Word (Child b))} (hS : NodupL S) : PrimGen (projS S) :=
  PrimGen.congr (matExt_one hS) (primGen_matExt hS idM)

/-! ## The global Laplacian from the primitive operations -/

/-- The candidate `(b + 1)·Id − P_root − Σ_c (S_c + R_c)`, with `b + 1 = natCast (succ b)`. -/
def lapGen : GEnd b :=
  sub (sub (scalar (natCast (succ b))) rootProj) (gsum (Child.enum b) (fun c => add (shiftGen c) (backGen c)))

theorem shiftGen_cons (c d : Child b) (p : Word (Child b)) (f : FinPot b) :
    ((shiftGen c).app f).fn (d :: p) = pt d c * f.fn p := by
  match decEq c d with
  | isTrue e =>
    rw [e, pt_self, one_mul]
    exact shiftFn_appL [d] f.fn p
  | isFalse ne =>
    rw [pt_ne ne, zero_mul]
    exact shiftFn_none f.fn (by
      show (if c = d then stripPre [] p else none) = none
      rw [ite_eq_right ne])

theorem down_eq (f : Word (Child b) → QStar) (x : Word (Child b)) :
    Wired.down f x = f x * natCast b + -sumL (Child.enum b) (fun c => f (c :: x)) := by
  unfold Wired.down
  rw [sumC_add, sumC_neg, ← sumC_one (K := QStar) b, ← sumC_mul_left, sumC_eq_sumL (fun c => f (c :: x))]
  exact congrArg (· + _) (sumC_congr fun _ => (mul_one _).symm)

theorem alg_root (n f d : QStar) : (𝟙 + n) * f + -(𝟙 * f) + -(𝟘 + d) = f * n + -d + 𝟘 := by
  rw [right_distrib, one_mul, zero_add, add_zero, add_comm f (n * f), add_assoc (n * f) f (-f),
    add_neg_cancel, add_zero, mul_comm n f]

theorem alg_cons (n f p d : QStar) : (𝟙 + n) * f + -(𝟘 * f) + -(p + d) = f * n + -d + (f + -p) := by
  rw [zero_mul, neg_zero, add_zero, right_distrib, one_mul, lin_sub, add_comm (f + -p), mul_comm n f]

/-- **Global Laplacian identity**: `L∞ = (b + 1)·Id − P_root − Σ_c (S_c + R_c)` extensionally,
for every arity `b` (including `b = 0`). -/
theorem lapOp_generated : Eqv (lapGen (b := b)) lapOp := fun f x => by
  show natCast (succ b) * f.fn x + -((rootProj (b := b)).app f).fn x +
      -((gsum (Child.enum b) (fun c => add (shiftGen c) (backGen c))).app f).fn x = Wired.infLap f.fn x
  rw [gsum_fn, rootProj_fn]
  show (𝟙 + natCast b) * f.fn x + -(pt [] x * f.fn x) +
      -sumL (Child.enum b) (fun c => ((shiftGen c).app f).fn x + f.fn (c :: x)) =
    Wired.down f.fn x + Wired.up f.fn x
  rw [sumL_add, down_eq]
  cases x with
  | nil =>
    rw [sumL_eq_zero (fun c _ => shiftGen_root c f), pt_self]
    exact alg_root _ _ _
  | cons e p =>
    rw [sumL_congr (fun c _ => shiftGen_cons c e p f),
      sumL_pt_mem (Child.nodup_enum b) (Child.mem_enum b e), pt_root_cons]
    exact alg_cons _ _ _ _

/-- **The global Laplacian is generated** by the primitive forward/backward word operations. -/
theorem primGen_lapOp : PrimGen (lapOp : GEnd b) :=
  PrimGen.congr lapOp_generated
    (primGen_sub (primGen_sub (primGen_scalar _) primGen_rootProj)
      (primGen_gsum _ fun c _ => PrimGen.add (PrimGen.shift c) (PrimGen.back c)))

/-! ## Arity classification of the forward/backward relations -/

/-- **`b = 0`**: there are no generators, the prefix sum is empty and `P_root = Id`. -/
theorem rootProj_arity_zero : Eqv (rootProj : GEnd TreeN.zero) id := fun f x => by
  rw [rootProj_fn, arity_zero_word x, pt_self, one_mul]
  rfl

/-- **`b = 0`**: the global Laplacian is the zero operator. -/
theorem lapOp_arity_zero : Eqv (lapOp : GEnd TreeN.zero) zero := fun f x => by
  rw [arity_zero_word x]
  show Wired.down f.fn [] + 𝟘 = 𝟘
  rw [add_zero]
  rfl

/-- **Every `b` with a child `c`**: `R_c ∘ S_c = Id`, but `S_c ∘ R_c` kills `δ_[]`, so the forward
and backward generators do not commute (in particular for `b = 1`). -/
theorem back_shift_noncomm (c : Child b) :
    ¬ Eqv (comp (backGen c) (shiftGen c)) (comp (shiftGen c) (backGen c)) := fun h => by
  have e := h (pointPot []) []
  have e1 : ((comp (backGen c) (shiftGen c)).app (pointPot [])).fn [] = 𝟙 :=
    (back_shift_gen_self c (pointPot []) []).trans (pointPot_self [])
  have e2 : ((comp (shiftGen c) (backGen c)).app (pointPot [])).fn [] = 𝟘 := shiftGen_root c _
  exact one_ne_zero' (e1.symm.trans (e.trans e2))

/-- `S_c ∘ R_c` is not the identity (for every `b` with a child). -/
theorem prefProj_ne_id (c : Child b) : ¬ Eqv (prefProj [c]) id := fun h =>
  one_ne_zero' ((pointPot_self (b := b) []).symm.trans ((h (pointPot []) []).symm.trans (shiftGen_root c _)))

/-- **`b = 1`**: `S_c ∘ R_c = Id − P_root`. -/
theorem arity_one_prefProj (c : Child TreeN.one) : Eqv (prefProj [c]) (sub id rootProj) := fun f x => by
  show _ = f.fn x + -((rootProj (b := TreeN.one)).app f).fn x
  rw [rootProj_fn]
  cases x with
  | nil => rw [prefProj_none rfl f, pt_self, one_mul, add_neg_cancel]
  | cons d y =>
    rw [prefProj_gen_cons, Child.one_unique c, ← Child.one_unique d, pt_self, one_mul,
      pt_root_cons, zero_mul, neg_zero, add_zero]

/-- **Cuntz–Toeplitz-type completeness relation** (every `b`):
`Σ_c S_c ∘ R_c + P_root = Id`. -/
theorem prefSum_rootProj : Eqv (add (prefSum (b := b)) rootProj) id := fun f x => by
  show ((prefSum (b := b)).app f).fn x + (f.fn x + -((prefSum (b := b)).app f).fn x) = f.fn x
  rw [add_left_comm, add_neg_cancel, add_zero]

/-! ## The generated class is proper for `b ≥ 1` and everything for `b = 0` -/

/-- `x` and `w` are depth-near within `N`: `|depth x − depth w| ≤ N`. -/
def Near (N : TreeN) (x w : Word (Child b)) : Prop :=
  PathLE (depth x) (N + depth w) ∧ PathLE (depth w) (N + depth x)

theorem near_mono {N M : TreeN} (h : PathLE N M) {x w : Word (Child b)} (hn : Near N x w) : Near M x w :=
  ⟨TreeN.le_trans hn.1 (TreeN.add_le_add_right _ h), TreeN.le_trans hn.2 (TreeN.add_le_add_right _ h)⟩

theorem near_trans {N M : TreeN} {x z w : Word (Child b)} (h : Near N x z) (k : Near M z w) :
    Near (N + M) x w := by
  refine ⟨TreeN.le_trans h.1 ?_, TreeN.le_trans k.2 ?_⟩
  · rw [TreeN.add_assoc]
    exact TreeN.add_le_add_left N k.1
  · rw [TreeN.add_comm N M, TreeN.add_assoc]
    exact TreeN.add_le_add_left M h.2

/-- **Depth band**: the matrix entries `A(x, w)` vanish unless `|depth x − depth w| ≤ N`. -/
def Band (A : GEnd b) (N : TreeN) : Prop := ∀ w x : Word (Child b), ¬ Near N x w → ent A x w = 𝟘

theorem band_congr {A B : GEnd b} {N : TreeN} (h : Eqv A B) (hA : Band A N) : Band B N :=
  fun w x hn => (h _ x).symm.trans (hA w x hn)

theorem band_add {A B : GEnd b} {N M : TreeN} (hA : Band A N) (hB : Band B M) : Band (add A B) (N + M) :=
  fun w x hn => by
    show ent A x w + ent B x w = 𝟘
    rw [hA w x (fun h => hn (near_mono (TreeN.le_add N M) h)),
      hB w x (fun h => hn (near_mono (by rw [TreeN.add_comm]; exact TreeN.le_add M N) h)), add_zero]

theorem band_smul (a : QStar) {A : GEnd b} {N : TreeN} (hA : Band A N) : Band (smul a A) N :=
  fun w x hn => by
    show a * ent A x w = 𝟘
    rw [hA w x hn, mul_zero]

theorem band_comp {A B : GEnd b} {N M : TreeN} (hA : Band A N) (hB : Band B M) : Band (comp A B) (N + M) :=
  fun w x hn => by
    show (A.app (B.app (pointPot w))).fn x = 𝟘
    rw [app_matrix]
    refine sumL_eq_zero fun z _ => ?_
    match TreeN.decLE (depth z) (M + depth w), TreeN.decLE (depth w) (M + depth z) with
    | isTrue h1, isTrue h2 =>
      rw [hA z x (fun h => hn (near_trans h ⟨h1, h2⟩)), mul_zero]
    | isFalse h1, _ => rw [show (B.app (pointPot w)).fn z = 𝟘 from hB w z (fun h => h1 h.1), zero_mul]
    | _, isFalse h2 => rw [show (B.app (pointPot w)).fn z = 𝟘 from hB w z (fun h => h2 h.2), zero_mul]

theorem band_id : Band (id : GEnd b) TreeN.zero := fun w x hn => by
  show pt w x = 𝟘
  match decEq x w with
  | isTrue e => exact absurd (by rw [e]; exact ⟨TreeN.le_refl _, TreeN.le_refl _⟩) hn
  | isFalse ne => exact pt_ne ne

theorem band_shiftGen (c : Child b) : Band (shiftGen c) TreeN.one := fun w x hn => by
  rw [show ent (shiftGen c) x w = pt (c :: w) x from shiftGen_point c w x]
  match decEq x (c :: w) with
  | isTrue e =>
    exact absurd (by
      rw [e]
      exact ⟨TreeN.le_refl _, TreeN.le_of_lt (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))⟩) hn
  | isFalse ne => exact pt_ne ne

theorem band_backGen (c : Child b) : Band (backGen c) TreeN.one := fun w x hn => by
  show pt w (c :: x) = 𝟘
  match decEq (c :: x) w with
  | isTrue e =>
    exact absurd (by
      rw [← e]
      exact ⟨TreeN.le_of_lt (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)), TreeN.le_refl _⟩) hn
  | isFalse ne => exact pt_ne ne

/-- **Every generated operator has a finite depth band.** -/
theorem primGen_band {A : GEnd b} (h : PrimGen A) : ∃ N : TreeN, Band A N := by
  induction h with
  | shift c => exact ⟨TreeN.one, band_shiftGen c⟩
  | back c => exact ⟨TreeN.one, band_backGen c⟩
  | ident => exact ⟨TreeN.zero, band_id⟩
  | add _ _ ihA ihB =>
    obtain ⟨N, hN⟩ := ihA
    obtain ⟨M, hM⟩ := ihB
    exact ⟨N + M, band_add hN hM⟩
  | smul a _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, band_smul a hN⟩
  | comp _ _ ihA ihB =>
    obtain ⟨N, hN⟩ := ihA
    obtain ⟨M, hM⟩ := ihB
    exact ⟨N + M, band_comp hN hM⟩
  | congr e _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨N, band_congr e hN⟩

/-- Support-witness independence of finite sums over addresses. -/
theorem sumL_supp_witness {l m : List (Word (Child b))} (hl : NodupL l) (hm : NodupL m)
    {f : Word (Child b) → QStar} (hfl : ∀ x, ¬ InL x l → f x = 𝟘) (hfm : ∀ x, ¬ InL x m → f x = 𝟘) :
    sumL l f = sumL m f := by
  have key : ∀ (k : List (Word (Child b))), NodupL k → (∀ x, ¬ InL x k → f x = 𝟘) → ∀ y,
      sumL k (fun z => pt y z * f y) = f y := fun k hk hfk y => by
    rw [sumL_pt hk y (fun _ => f y)]
    cases hy : memB y k with
    | true => exact one_mul _
    | false => rw [ind_false, zero_mul, hfk y ((memB_false_iff y k).mp hy)]
  have e1 : sumL l f = sumL l (fun y => sumL m (fun z => pt y z * f y)) :=
    sumL_congr fun y _ => (key m hm hfm y).symm
  rw [e1, sumL_swap]
  refine sumL_congr fun z _ => ?_
  rw [sumL_congr (g := fun y => pt z y * f z) (fun y _ => by
    show pt y z * f y = pt z y * f z
    match decEq y z with
    | isTrue e => rw [e]
    | isFalse ne => rw [pt_ne (fun e => ne e.symm), pt_ne ne, zero_mul, zero_mul])]
  exact key l hl hfl z

/-- The total `Σ_x f(x)` of a finitely supported potential (over its deduplicated witness). -/
def total (f : FinPot b) : QStar := sumL (dedupW f.supp) f.fn

theorem total_witness (f : FinPot b) {l : List (Word (Child b))} (hl : NodupL l)
    (hfl : ∀ x, ¬ InL x l → f.fn x = 𝟘) : total f = sumL l f.fn :=
  sumL_supp_witness (nodup_dedupW _) hl (fun x hx => f.vanish x (fun h => hx ((mem_dedupW _ x).mpr h))) hfl

theorem total_congr {f g : FinPot b} (h : FinPot.Eqv f g) : total f = total g := by
  rw [total_witness f (nodup_dedupW g.supp) (fun x hx => (h x).trans (g.vanish x (fun h' => hx ((mem_dedupW _ x).mpr h'))))]
  exact sumL_congr fun x _ => h x

theorem total_add (f g : FinPot b) : total (f.add g) = total f + total g := by
  show sumL (dedupW (appL f.supp g.supp)) (fun x => f.fn x + g.fn x) = _
  rw [sumL_add, ← total_witness f (nodup_dedupW _) (fun x hx => f.vanish x (fun h => hx
      ((mem_dedupW _ x).mpr (inL_appL_left _ h)))),
    ← total_witness g (nodup_dedupW _) (fun x hx => g.vanish x (fun h => hx
      ((mem_dedupW _ x).mpr (inL_appL_right _ h))))]

theorem total_smul (a : QStar) (f : FinPot b) : total (f.smul a) = a * total f :=
  sumL_mul_left _ a _

theorem total_point (w : Word (Child b)) : total (pointPot w) = 𝟙 := by
  rw [total_witness (pointPot w) (l := [w]) ⟨fun h => h, trivial⟩ (fun x hx => pointPot_ne (fun e => hx (Or.inl e)))]
  show pt w w + 𝟘 = 𝟙
  rw [pt_self, add_zero]

/-- **The collapse operator** `C f = (Σ_x f(x)) δ_[]`: a global operator whose column at every
address `w` is `δ_[]` — formally the infinite sum `Σ_w E_{[],w}`, which is not a finite sum. -/
def collapse : GEnd b where
  app := fun f => ⟨fun x => pt [] x * total f, [[]], fun x hx => by
    show pt [] x * total f = 𝟘
    rw [pt_ne (fun e => hx (Or.inl e)), zero_mul]⟩
  congr := fun f g h x => by
    show pt [] x * total f = pt [] x * total g
    rw [total_congr h]
  map_add := fun f g x => by
    show pt [] x * total (f.add g) = pt [] x * total f + pt [] x * total g
    rw [total_add, left_distrib]
  map_smul := fun a f x => by
    show pt [] x * total (f.smul a) = a * (pt [] x * total f)
    rw [total_smul, mul_left_comm]

/-- Every column of the collapse operator is `δ_[]`, the `w`-column of `E_{[],w}`. -/
theorem collapse_point (w : Word (Child b)) :
    FinPot.Eqv ((collapse (b := b)).app (pointPot w)) (pointPot []) := fun x => by
  show pt [] x * total (pointPot w) = pt [] x
  rw [total_point, mul_one]

/-- **The collapse operator is not generated** (for every `b` with a child): it has no finite
depth band. -/
theorem collapse_not_primGen (c : Child b) : ¬ PrimGen (collapse (b := b)) := fun h => by
  obtain ⟨N, hN⟩ := primGen_band h
  have e := hN (rayW c (succ N)) [] (fun hn => by
    have h2 := hn.2
    rw [depth_rayW] at h2
    have h3 : PathLE (succ N) (N + TreeN.zero) := h2
    rw [TreeN.add_zero] at h3
    exact TreeN.not_lt_of_le h3 (TreeN.lt_succ_self N))
  have e1 : ent (collapse (b := b)) [] (rayW c (succ N)) = 𝟙 :=
    (collapse_point (rayW c (succ N)) []).trans (pointPot_self [])
  exact one_ne_zero' (e1.symm.trans e)

/-- **The generated class is a proper part of `GEnd b`** for every `b ≥ 1` (witnessed by a child). -/
theorem primGen_proper (c : Child b) : ∃ A : GEnd b, ¬ PrimGen A := ⟨collapse, collapse_not_primGen c⟩

/-- **`b = 0`**: every global operator is generated (it is a scalar). -/
theorem primGen_arity_zero (A : GEnd TreeN.zero) : PrimGen A :=
  PrimGen.congr (arity_zero_scalar A).symm (primGen_scalar _)

end GlobalOp

end LocalStar
end
