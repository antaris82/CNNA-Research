module

public import LocalStar.GroundLevels

@[expose] public section

/-!
# Task 06 — A1–A2. Finitely supported potentials and their global edge energy

Carrier and conventions (exact):

* `FinPot b` — a finitely supported `QStar`-valued potential on the global word addresses
  `Word (Child b)`: a function `fn` together with a finite **witness** list `supp` outside of which
  `fn` vanishes.  The witness is not part of the potential: `FinPot.Eqv u v := ∀ x, u.fn x = v.fn x`
  is the extensional equality, and every quantity below depends only on `fn`
  (`ebil0_congr`, `pair0_congr`).  Operations: `zero`, `add`, `neg`, `smul`, `sub`.
* `VanishFrom f n` — `f` vanishes at every address of depth `≥ n`.  Every `FinPot` vanishes from
  `succ (maxDepth supp)` (`FinPot.vanishFrom`).
* **Global edge polarization** `ebil0 u v = Σ_{parent → child} (u(p) − u(c)) (v(p) − v(c))`.  The
  infinite tree has infinitely many edges, but only finitely many carry a nonzero term: the sum is
  taken over the primitive edges of the full finite subtree `T_n = Tfull b n` for any `n` beyond the
  supports, and **does not depend on that `n`** (`ebilT_Tfull_extend`, `ebil0_eq`).  Each oriented
  parent→child edge is counted exactly once, with no factor `1/2` — the Task 03–05 convention of
  `energyT` (`energy0_eq_energyT`).  The orientation is irrelevant for the product.
* `energy0 u = ebil0 u u`, and the finite vertex pairing `pair0 u v = Σ_x u(x) v(x)` (a sum over the
  finite ball `T_n`, again independent of `n`, `pair0_eq`).

Proved: bilinearity, symmetry, `energy0 u ≥ 0`, independence of the summation carrier, agreement
with `energyT` on every sufficiently deep `T_n`, the zero extension `zext n U` of a potential on `T_n`
that vanishes on the last level (a member of `FinPot b` with the same energy, `energy0_zext`), and
positive definiteness on `FinPot b` for every `b ≥ 1` (`energy0_pos_def`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Energy

open FTree Ground

variable {b : TreeN}

/-! Elementary rearrangements in `QStar` (proved from the ring axioms). -/

theorem add4_swap (A X Y : QStar) : A + X + X + Y = Y + X + X + A := by
  rw [add_comm (A + X + X) Y, add_assoc A X X, add_comm A (X + X), ← add_assoc Y (X + X) A,
    ← add_assoc Y X X]

theorem add4_cancel (X : QStar) : X + -X + -X + X = 𝟘 := by
  rw [add_neg_cancel, zero_add, neg_add_cancel]

theorem par_aux (A X Y : QStar) : A + X + X + Y + (A + -X + -X + Y) = A + A + (Y + Y) := by
  rw [add_add_add_comm (A + X + X) Y (A + -X + -X) Y, add_add_add_comm (A + X) X (A + -X) (-X),
    add_add_add_comm A X A (-X), add_neg_cancel, add_zero, add_zero]

theorem add4_assoc (E : QStar) : E + E + (E + E) = E + (E + E) + E := by
  rw [← add_assoc E E E, ← add_assoc (E + E) E E]

theorem mul_swap3 (e t X : QStar) : e * (t * X) = X * (t * e) := by
  rw [mul_comm X, mul_assoc]
  exact mul_left_comm _ _ _

theorem add_xx_cancel (A X C : QStar) : A + X + X + C + (-X + -X) = A + C := by
  rw [add_right_comm (A + X + X) C (-X + -X), add_assoc A X X, add_assoc A (X + X),
    add_add_add_comm X X (-X) (-X), add_neg_cancel, add_zero, add_zero]

theorem sub2_cancel (X Y : QStar) : X + -Y + -Y + Y = X + -Y := by
  rw [add_assoc (X + -Y), neg_add_cancel, add_zero]

/-! ## The carrier `F₀(b)` -/

/-- **A finitely supported rational potential** on the global word addresses. -/
structure FinPot (b : TreeN) where
  fn : Word (Child b) → QStar
  supp : List (Word (Child b))
  vanish : ∀ x, ¬ InL x supp → fn x = 𝟘

namespace FinPot

/-- Extensional equality (independent of the support witnesses). -/
def Eqv (u v : FinPot b) : Prop := ∀ x, u.fn x = v.fn x

theorem Eqv.refl (u : FinPot b) : Eqv u u := fun _ => rfl

theorem Eqv.symm {u v : FinPot b} (h : Eqv u v) : Eqv v u := fun x => (h x).symm

theorem Eqv.trans {u v w : FinPot b} (h1 : Eqv u v) (h2 : Eqv v w) : Eqv u w :=
  fun x => (h1 x).trans (h2 x)

/-- The zero potential. -/
def zero : FinPot b := ⟨fun _ => 𝟘, [], fun _ _ => rfl⟩

/-- Sum (support witness: concatenation). -/
def add (u v : FinPot b) : FinPot b where
  fn := fun x => u.fn x + v.fn x
  supp := appL u.supp v.supp
  vanish := fun x hx => by
    rw [u.vanish x (fun h => hx (inL_appL_left _ h)), v.vanish x (fun h => hx (inL_appL_right _ h)),
      add_zero]

/-- Rational multiple. -/
def smul (a : QStar) (u : FinPot b) : FinPot b where
  fn := fun x => a * u.fn x
  supp := u.supp
  vanish := fun x hx => by rw [u.vanish x hx, mul_zero]

/-- Negative. -/
def neg (u : FinPot b) : FinPot b where
  fn := fun x => -u.fn x
  supp := u.supp
  vanish := fun x hx => by rw [u.vanish x hx, neg_zero]

/-- Difference. -/
def sub (u v : FinPot b) : FinPot b := add u (neg v)

/-- The depth bound of the support witness. -/
def dep (u : FinPot b) : TreeN := maxDepth u.supp

end FinPot

/-- `f` vanishes at every address of depth `≥ n`. -/
def VanishFrom (f : Word (Child b) → QStar) (n : TreeN) : Prop :=
  ∀ x, PathLE n (depth x) → f x = 𝟘

theorem FinPot.vanishFrom (u : FinPot b) : VanishFrom u.fn (succ u.dep) := fun x hx =>
  u.vanish x (fun h => TreeN.not_lt_of_le (depth_le_maxDepth u.supp x h) (TreeN.lt_of_succ_le hx))

theorem vanishFrom_mono {f : Word (Child b) → QStar} {n m : TreeN} (h : VanishFrom f n)
    (hnm : PathLE n m) : VanishFrom f m :=
  fun x hx => h x (TreeN.le_trans hnm hx)

theorem vanishFrom_add {f g : Word (Child b) → QStar} {n : TreeN} (hf : VanishFrom f n)
    (hg : VanishFrom g n) : VanishFrom (fun x => f x + g x) n :=
  fun x hx => by show f x + g x = 𝟘; rw [hf x hx, hg x hx, add_zero]

theorem vanishFrom_smul {f : Word (Child b) → QStar} {n : TreeN} (a : QStar) (hf : VanishFrom f n) :
    VanishFrom (fun x => a * f x) n :=
  fun x hx => by show a * f x = 𝟘; rw [hf x hx, mul_zero]

theorem vanishFrom_neg {f : Word (Child b) → QStar} {n : TreeN} (hf : VanishFrom f n) :
    VanishFrom (fun x => -f x) n :=
  fun x hx => by show -f x = 𝟘; rw [hf x hx, neg_zero]

theorem succ_le_succ' {m n : TreeN} (h : PathLE m n) : PathLE (succ m) (succ n) :=
  TreeN.succ_le_of_lt (TreeN.lt_succ_of_le h)

/-- A common vanishing level for two finitely supported potentials. -/
def dep2 (u v : FinPot b) : TreeN := succ (TreeN.maxN u.dep v.dep)

theorem vanish_dep2_left (u v : FinPot b) : VanishFrom u.fn (dep2 u v) :=
  vanishFrom_mono u.vanishFrom (succ_le_succ' (TreeN.le_maxN_left _ _))

theorem vanish_dep2_right (u v : FinPot b) : VanishFrom v.fn (dep2 u v) :=
  vanishFrom_mono v.vanishFrom (succ_le_succ' (TreeN.le_maxN_right _ _))

/-! ## Carrier independence of the finite edge and vertex sums -/

/-- **Summation-carrier invariance of the edge form**: if `f` vanishes from depth `n`, enlarging the
finite subtree `T_n ⊆ T_m` adds only edges with zero contribution. -/
theorem ebilT_Tfull_extend {f g : Word (Child b) → QStar} {n m : TreeN} (hf : VanishFrom f n)
    (hnm : PathLE n m) : ebilT (Tfull b m) f g = ebilT (Tfull b n) f g := by
  unfold ebilT
  refine (sumL_sub_carrier (edges_nodup _) (edges_nodup _) (fun e he => ?_)
    (fun e _ hn => ?_)).symm
  · exact (Tfull_edge_iff m e).mpr (TreeN.lt_of_lt_of_le ((Tfull_edge_iff n e).mp he) hnm)
  · have hp : PathLE n (depth e.parent) :=
      TreeN.le_of_not_lt (fun h => hn ((Tfull_edge_iff n e).mpr h))
    have hc : PathLE n (depth e.child) := by
      rw [e.incid]
      exact TreeN.le_trans hp (TreeN.le_of_lt (TreeN.lt_succ_self _))
    show dE e f * dE e g = 𝟘
    unfold dE
    rw [hf _ hc, hf _ hp, neg_zero, add_zero, zero_mul]

theorem not_mem_Tfull_lt {n : TreeN} {x : Word (Child b)} (hn : ¬ InL x (Tfull b n).verts) :
    PathLT n (depth x) :=
  match TreeN.le_or_lt (depth x) n with
  | Or.inl h => absurd ((Tfull_mem n x).mpr h) hn
  | Or.inr h => h

/-- Carrier invariance of the vertex pairing. -/
theorem pairT_Tfull_extend {f g : Word (Child b) → QStar} {n m : TreeN} (hf : VanishFrom f (succ n))
    (hnm : PathLE n m) : pairT (Tfull b m) f g = pairT (Tfull b n) f g := by
  unfold pairT
  refine (sumL_sub_carrier (Tfull b n).nodup (Tfull b m).nodup (fun x hx => Tfull_nested hnm hx)
    (fun x _ hn => ?_)).symm
  show f x * g x = 𝟘
  rw [hf x (TreeN.succ_le_of_lt (not_mem_Tfull_lt hn)), zero_mul]

theorem ebilT_congr (T : FTree b) {f f' g g' : Word (Child b) → QStar}
    (hf : ∀ x, InL x T.verts → f x = f' x) (hg : ∀ x, InL x T.verts → g x = g' x) :
    ebilT T f g = ebilT T f' g' := by
  unfold ebilT
  refine sumL_congr fun e he => ?_
  unfold dE
  rw [hf _ (edge_child_mem he), hf _ (edge_parent_mem he), hg _ (edge_child_mem he),
    hg _ (edge_parent_mem he)]

theorem ebilT_add_left (T : FTree b) (f g h : Word (Child b) → QStar) :
    ebilT T (fun x => f x + g x) h = ebilT T f h + ebilT T g h := by
  unfold ebilT
  rw [← sumL_add]
  exact sumL_congr fun e _ => by rw [dE_add, right_distrib]

theorem dE_smul (e : Word.Edge (Child b)) (a : QStar) (f : Word (Child b) → QStar) :
    dE e (fun x => a * f x) = a * dE e f := by
  unfold dE
  rw [left_distrib, mul_neg]

theorem dE_neg (e : Word.Edge (Child b)) (f : Word (Child b) → QStar) :
    dE e (fun x => -f x) = -dE e f := by
  unfold dE
  rw [neg_add]

theorem ebilT_smul_left (T : FTree b) (a : QStar) (f h : Word (Child b) → QStar) :
    ebilT T (fun x => a * f x) h = a * ebilT T f h := by
  unfold ebilT
  rw [← sumL_mul_left]
  exact sumL_congr fun e _ => by rw [dE_smul, mul_assoc]

theorem ebilT_neg_left (T : FTree b) (f h : Word (Child b) → QStar) :
    ebilT T (fun x => -f x) h = -ebilT T f h := by
  unfold ebilT
  rw [← sumL_neg]
  exact sumL_congr fun e _ => by rw [dE_neg, neg_mul]

/-! ## The global edge polarization, energy and vertex pairing -/

/-- **Global edge polarization** `Σ_{parent → child} (u(p) − u(c)) (v(p) − v(c))`, summed over the
(finitely many) edges of the full subtree `T_n` beyond both supports. -/
def ebil0 (u v : FinPot b) : QStar := ebilT (Tfull b (dep2 u v)) u.fn v.fn

/-- **Global edge energy** `E₀(u) = Σ_{parent → child} (u(p) − u(c))²`. -/
def energy0 (u : FinPot b) : QStar := ebil0 u u

/-- **Finite vertex pairing** `S₀(u, v) = Σ_x u(x) v(x)`. -/
def pair0 (u v : FinPot b) : QStar := pairT (Tfull b (TreeN.maxN u.dep v.dep)) u.fn v.fn

/-- **Carrier independence**: the edge polarization is the edge form of **every** `T_n` such that
`u` vanishes from depth `n`. -/
theorem ebil0_eq {u v : FinPot b} {n : TreeN} (hu : VanishFrom u.fn n) :
    ebil0 u v = ebilT (Tfull b n) u.fn v.fn := by
  unfold ebil0
  rw [← ebilT_Tfull_extend (vanish_dep2_left u v) (TreeN.le_maxN_left (dep2 u v) n),
    ← ebilT_Tfull_extend hu (TreeN.le_maxN_right (dep2 u v) n)]

/-- **Symmetry.** -/
theorem ebil0_comm (u v : FinPot b) : ebil0 u v = ebil0 v u := by
  rw [ebil0_eq (vanish_dep2_right u v), ebilT_comm]
  rfl

theorem ebil0_eq' {u v : FinPot b} {n : TreeN} (hv : VanishFrom v.fn n) :
    ebil0 u v = ebilT (Tfull b n) u.fn v.fn := by
  rw [ebil0_comm, ebil0_eq hv, ebilT_comm]

/-- The value depends only on the functions, not on the support witnesses. -/
theorem ebil0_congr {u u' v v' : FinPot b} (hu : FinPot.Eqv u u') (hv : FinPot.Eqv v v') :
    ebil0 u v = ebil0 u' v' := by
  have hn : VanishFrom u.fn (dep2 u' v') := fun x hx => by
    rw [hu x]; exact vanish_dep2_left u' v' x hx
  rw [ebil0_eq hn, ebil0_eq (vanish_dep2_left u' v')]
  exact ebilT_congr _ (fun x _ => hu x) (fun x _ => hv x)

/-- **Additivity in the first argument.** -/
theorem ebil0_add_left (u w v : FinPot b) : ebil0 (u.add w) v = ebil0 u v + ebil0 w v := by
  let n := TreeN.maxN (dep2 u v) (dep2 w v)
  have hu : VanishFrom u.fn n := vanishFrom_mono (vanish_dep2_left u v) (TreeN.le_maxN_left _ _)
  have hw : VanishFrom w.fn n := vanishFrom_mono (vanish_dep2_left w v) (TreeN.le_maxN_right _ _)
  rw [ebil0_eq (u := u.add w) (vanishFrom_add hu hw), ebil0_eq hu, ebil0_eq hw]
  exact ebilT_add_left _ _ _ _

/-- **Homogeneity in the first argument.** -/
theorem ebil0_smul_left (a : QStar) (u v : FinPot b) : ebil0 (u.smul a) v = a * ebil0 u v := by
  have hu := vanish_dep2_left u v
  rw [ebil0_eq (u := u.smul a) (vanishFrom_smul a hu), ebil0_eq hu]
  exact ebilT_smul_left _ _ _ _

theorem ebil0_neg_left (u v : FinPot b) : ebil0 u.neg v = -ebil0 u v := by
  have hu := vanish_dep2_left u v
  rw [ebil0_eq (u := u.neg) (vanishFrom_neg hu), ebil0_eq hu]
  exact ebilT_neg_left _ _ _

theorem ebil0_sub_left (u w v : FinPot b) : ebil0 (u.sub w) v = ebil0 u v + -ebil0 w v := by
  unfold FinPot.sub
  rw [ebil0_add_left, ebil0_neg_left]

theorem ebil0_add_right (v u w : FinPot b) : ebil0 v (u.add w) = ebil0 v u + ebil0 v w := by
  rw [ebil0_comm, ebil0_add_left, ebil0_comm u, ebil0_comm w]

theorem ebil0_smul_right (a : QStar) (v u : FinPot b) : ebil0 v (u.smul a) = a * ebil0 v u := by
  rw [ebil0_comm, ebil0_smul_left, ebil0_comm]

theorem ebil0_neg_right (v u : FinPot b) : ebil0 v u.neg = -ebil0 v u := by
  rw [ebil0_comm, ebil0_neg_left, ebil0_comm]

theorem ebil0_sub_right (v u w : FinPot b) : ebil0 v (u.sub w) = ebil0 v u + -ebil0 v w := by
  rw [ebil0_comm, ebil0_sub_left, ebil0_comm u, ebil0_comm w]

/-- **Agreement with the finite Dirichlet energy** `energyT` on every sufficiently deep `T_n`. -/
theorem energy0_eq_energyT {u : FinPot b} {n : TreeN} (hu : VanishFrom u.fn n) :
    energy0 u = energyT (Tfull b n) u.fn :=
  ebil0_eq hu

/-- **Nonnegativity.** -/
theorem energy0_nonneg (u : FinPot b) : 𝟘 ≤ energy0 u := energyT_nonneg _ _

theorem energy0_congr {u u' : FinPot b} (h : FinPot.Eqv u u') : energy0 u = energy0 u' :=
  ebil0_congr h h

/-- Expansion of the energy of a difference. -/
theorem energy0_sub (u v : FinPot b) :
    energy0 (u.sub v) = energy0 u + -ebil0 u v + -ebil0 u v + energy0 v := by
  unfold energy0
  rw [ebil0_sub_left, ebil0_sub_right, ebil0_sub_right, ebil0_comm v u, neg_add, neg_neg,
    ← add_assoc]

/-- Expansion of the energy of a sum. -/
theorem energy0_add (u v : FinPot b) :
    energy0 (u.add v) = energy0 u + ebil0 u v + ebil0 u v + energy0 v := by
  unfold energy0
  rw [ebil0_add_left, ebil0_add_right, ebil0_add_right, ebil0_comm v u, ← add_assoc]

/-- The energy of a difference is symmetric. -/
theorem energy0_sub_comm (u v : FinPot b) : energy0 (u.sub v) = energy0 (v.sub u) := by
  rw [energy0_sub, energy0_sub, ebil0_comm v u]
  exact add4_swap _ _ _

/-- `E₀(u − u) = 0`. -/
theorem energy0_sub_self (u : FinPot b) : energy0 (u.sub u) = 𝟘 := by
  rw [energy0_sub]
  unfold energy0
  exact add4_cancel _

/-- **Parallelogram identity** `E₀(u + v) + E₀(u − v) = 2E₀(u) + 2E₀(v)`. -/
theorem energy0_parallelogram (u v : FinPot b) :
    energy0 (u.add v) + energy0 (u.sub v) = (𝟙 + 𝟙) * energy0 u + (𝟙 + 𝟙) * energy0 v := by
  rw [energy0_add, energy0_sub, two_mul', two_mul']
  exact par_aux _ _ _

/-- **Quadratic triangle inequality** `E₀(u + v) ≤ 2E₀(u) + 2E₀(v)`. -/
theorem energy0_add_le (u v : FinPot b) :
    energy0 (u.add v) ≤ (𝟙 + 𝟙) * energy0 u + (𝟙 + 𝟙) * energy0 v := by
  rw [← energy0_parallelogram]
  have h := add_le_add_left (energy0 (u.add v)) (energy0_nonneg (u.sub v))
  rw [add_zero] at h
  exact h

/-- Carrier independence of the vertex pairing. -/
theorem pair0_eq {u v : FinPot b} {n : TreeN} (hu : VanishFrom u.fn (succ n)) :
    pair0 u v = pairT (Tfull b n) u.fn v.fn := by
  have h1 : VanishFrom u.fn (succ (TreeN.maxN u.dep v.dep)) :=
    vanishFrom_mono u.vanishFrom (succ_le_succ' (TreeN.le_maxN_left _ _))
  unfold pair0
  rw [← pairT_Tfull_extend h1 (TreeN.le_maxN_left (TreeN.maxN u.dep v.dep) n),
    ← pairT_Tfull_extend hu (TreeN.le_maxN_right (TreeN.maxN u.dep v.dep) n)]

theorem pair0_comm (u v : FinPot b) : pair0 u v = pair0 v u := by
  have hv : VanishFrom v.fn (succ (TreeN.maxN u.dep v.dep)) :=
    vanishFrom_mono v.vanishFrom (succ_le_succ' (TreeN.le_maxN_right _ _))
  rw [pair0_eq hv]
  exact sumL_congr fun x _ => mul_comm _ _

theorem pair0_nonneg (u : FinPot b) : 𝟘 ≤ pair0 u u :=
  sumL_nonneg fun _ _ => mul_self_nonneg _

/-! ## Zero extension of grounded finite-tree potentials -/

/-- The zero extension of a potential on `T_n` to all global addresses. -/
def zext (n : TreeN) (U : Word (Child b) → QStar) : FinPot b where
  fn := fun x => ind (memB x (ballL b n)) * U x
  supp := ballL b n
  vanish := fun x hx => by rw [memB_false hx, ind_false, zero_mul]

theorem zext_on {n : TreeN} {U : Word (Child b) → QStar} {x : Word (Child b)}
    (hx : InL x (Tfull b n).verts) : (zext n U).fn x = U x := by
  show ind (memB x (ballL b n)) * U x = U x
  rw [memB_true (show InL x (ballL b n) from hx), ind_true, one_mul]

/-- A potential on `T_n` vanishing on the last level extends by zero to a potential vanishing from
depth `n`. -/
theorem zext_vanish {n : TreeN} {U : Word (Child b) → QStar} (hU : ∀ x, depth x = n → U x = 𝟘) :
    VanishFrom (zext n U).fn n := fun x hx => by
  cases TreeN.eq_or_lt_of_le hx with
  | inl e =>
    rw [zext_on (level_mem_Tfull n e.symm), hU x e.symm]
  | inr h =>
    show ind (memB x (ballL b n)) * U x = 𝟘
    rw [memB_false (l := ballL b n) (fun hm => TreeN.not_lt_of_le ((Tfull_mem (b := b) n x).mp hm) h), ind_false, zero_mul]

/-- **Zero-extension invariance**: the global energy of the zero extension of a grounded potential
on `T_n` (zero on the last level) is its finite Dirichlet energy. -/
theorem energy0_zext {n : TreeN} {U : Word (Child b) → QStar} (hU : ∀ x, depth x = n → U x = 𝟘) :
    energy0 (zext n U) = energyT (Tfull b n) U := by
  rw [energy0_eq_energyT (zext_vanish hU)]
  exact ebilT_congr _ (fun x hx => zext_on hx) (fun x hx => zext_on hx)

/-! ## Positive definiteness on `F₀(b)` for `b ≥ 1` -/

/-- The word `c^n` (a witness address of depth `n`). -/
def rayW (c : Child b) : TreeN → Word (Child b)
  | [] => []
  | _ :: n => c :: rayW c n

theorem depth_rayW (c : Child b) : (n : TreeN) → depth (rayW c n) = n
  | [] => rfl
  | u :: n => by
    cases u
    exact congrArg succ (depth_rayW c n)

/-- **Positive definiteness** on finitely supported potentials (`b ≥ 1`, witnessed by a child
symbol `c`): zero energy forces the zero potential. -/
theorem energy0_pos_def (c : Child b) {u : FinPot b} (h : energy0 u = 𝟘) : ∀ x, u.fn x = 𝟘 := by
  have hv := u.vanishFrom
  rw [energy0_eq_energyT hv] at h
  have hr : u.fn (rayW c (succ u.dep)) = 𝟘 := hv _ (by rw [depth_rayW]; exact TreeN.le_refl _)
  intro x
  cases TreeN.le_or_lt (depth x) (succ u.dep) with
  | inl hx =>
    rw [eq_of_energy_zero _ h ((Tfull_mem _ x).mpr hx)
      ((Tfull_mem _ (rayW c (succ u.dep))).mpr (by rw [depth_rayW]; exact TreeN.le_refl _)), hr]
  | inr hx => exact hv x (TreeN.le_of_lt hx)

theorem energy0_pos (c : Child b) {u : FinPot b} {x : Word (Child b)} (hx : u.fn x ≠ 𝟘) :
    𝟘 < energy0 u :=
  lt_of_le_of_ne (energy0_nonneg u) (fun e => hx (energy0_pos_def c e.symm x))

end Energy

end LocalStar
end
