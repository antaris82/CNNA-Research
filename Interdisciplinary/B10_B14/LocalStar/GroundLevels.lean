module

public import LocalStar.TreeLaplacian
public import LocalStar.WiredDtN

@[expose] public section

/-!
# Task 04 — A1–A2. Full finite exhaustions `T_n` and fixed terminal carriers

All vertices are ambient words `Word (Child b)`; nothing is relabelled.

* `kids w` — the `b` children `c :: w` of `w` (in the order of `Child.enum b`);
* `levelL b n` — the duplicate-free list of **all** words of depth exactly `n`
  (`mem_levelL`, `nodup_levelL`); `ballL b n` — all words of depth `≤ n` (`mem_ballL`,
  `nodup_ballL`);
* `Tfull b n : FTree b` — the full rooted `b`-ary subtree of depth `n` (anchor = the ambient root,
  vertex list `ballL b n`); `Tfull_mem` (exact membership), `Tfull_nested` (nesting),
  `Tfull_edge_iff` (an ambient primitive edge belongs to `T_n` iff its parent has depth `< n`);
* `sumL_levelL` — list sums over a level agree with the Task 02 level sums `Wired.lvl`;
  `level_count` — the level has `b^n` vertices (`natCast (Wired.powN b n)`);
* `actT_local` — the Kirchhoff current of any `FTree` at a vertex, as the sum over its present
  children plus the current through its own parent edge; for `T_n`:
  `actT_Tfull_interior` (= Task 02 `netOut`, at depth `< n`) and `actT_Tfull_level` (at depth `n`).
* `Terminals b` — a finite nonempty duplicate-free enumeration of ambient words; `Admissible B N`
  — every terminal has depth `< N`; `cutoff B` — an explicit admissible cutoff
  (`cutoff_admissible`); admissibility is inherited by deeper cutoffs (`admissible_mono`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree

variable {b : TreeN}

/-! ## Small facts on unary paths -/

theorem le_succ_cases {a n : TreeN} (h : PathLE a (succ n)) : PathLE a n ∨ a = succ n := by
  cases TreeN.eq_or_lt_of_le h with
  | inl e => exact Or.inr e
  | inr h' => exact Or.inl (TreeN.le_of_lt_succ h')

theorem depth_cons (c : Child b) (w : Word (Child b)) : depth (c :: w) = succ (depth w) := rfl

theorem depth_eq_zero {w : Word (Child b)} (h : depth w = TreeN.zero) : w = [] := by
  cases w with
  | nil => rfl
  | cons c p => exact absurd h (TreeN.succ_ne_zero _)

theorem le_zero_eq {a : TreeN} (h : PathLE a TreeN.zero) : a = TreeN.zero :=
  TreeN.le_antisymm h (TreeN.zero_le a)

/-! ## Children, levels and balls -/

/-- The children `c :: w` of `w`, in the order of `Child.enum b`. -/
def kids (w : Word (Child b)) : List (Word (Child b)) := mapL (fun c => c :: w) (Child.enum b)

/-- All words of depth exactly `n`. -/
def levelL (b : TreeN) : TreeN → List (Word (Child b))
  | [] => [[]]
  | _ :: n => bindL kids (levelL b n)

/-- All words of depth at most `n`. -/
def ballL (b : TreeN) : TreeN → List (Word (Child b))
  | [] => [[]]
  | c :: n => appL (ballL b n) (levelL b (c :: n))

theorem mem_kids {w x : Word (Child b)} : InL x (kids w) ↔ ∃ c : Child b, x = c :: w := by
  constructor
  · intro h
    obtain ⟨c, _, e⟩ := inL_mapL_inv h
    exact ⟨c, e⟩
  · intro ⟨c, e⟩
    rw [e]
    exact inL_mapL (fun c => c :: w) (Child.mem_enum b c)

theorem nodup_mapL_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    {l : List α} → NodupL l → NodupL (mapL f l)
  | [], _ => trivial
  | a :: l, h => ⟨fun hm => by
      obtain ⟨a', ha', e⟩ := inL_mapL_inv hm
      rw [hf a a' e] at h
      exact h.1 ha', nodup_mapL_of_inj hf h.2⟩

theorem nodup_kids (w : Word (Child b)) : NodupL (kids w) :=
  nodup_mapL_of_inj (fun _ _ e => (List.cons.inj e).1) (Child.nodup_enum b)

theorem mem_levelL : (n : TreeN) → (x : Word (Child b)) → (InL x (levelL b n) ↔ depth x = n)
  | [], x => by
    constructor
    · intro h
      cases h with
      | inl e => rw [e]; rfl
      | inr h => exact h.elim
    · intro h
      exact Or.inl (depth_eq_zero h)
  | c :: n, x => by
    cases c
    show InL x (bindL kids (levelL b n)) ↔ depth x = succ n
    rw [inL_bindL_iff]
    constructor
    · intro ⟨w, hw, hx⟩
      obtain ⟨d, e⟩ := mem_kids.mp hx
      rw [e, depth_cons, (mem_levelL n w).mp hw]
    · intro h
      cases x with
      | nil => exact absurd h.symm (TreeN.succ_ne_zero n)
      | cons d w =>
        exact ⟨w, (mem_levelL n w).mpr (TreeN.succ_injective h), mem_kids.mpr ⟨d, rfl⟩⟩

theorem nodup_levelL : (n : TreeN) → NodupL (levelL b n)
  | [] => ⟨fun h => h, trivial⟩
  | c :: n => by
    cases c
    show NodupL (bindL kids (levelL b n))
    refine nodup_bindL kids (nodup_levelL n) nodup_kids (fun _ _ e h1 h2 => ?_)
    obtain ⟨c1, e1⟩ := mem_kids.mp h1
    obtain ⟨c2, e2⟩ := mem_kids.mp h2
    rw [e1] at e2
    exact (List.cons.inj e2).2

theorem mem_ballL : (n : TreeN) → (x : Word (Child b)) → (InL x (ballL b n) ↔ PathLE (depth x) n)
  | [], x => by
    constructor
    · intro h
      cases h with
      | inl e => rw [e]; exact TreeN.le_refl _
      | inr h => exact h.elim
    · intro h
      exact Or.inl (depth_eq_zero (le_zero_eq h))
  | c :: n, x => by
    cases c
    show InL x (appL (ballL b n) (levelL b (succ n))) ↔ PathLE (depth x) (succ n)
    constructor
    · intro h
      cases inL_appL_cases _ _ h with
      | inl h' => exact TreeN.le_trans ((mem_ballL n x).mp h') (TreeN.le_of_lt (TreeN.lt_succ_self n))
      | inr h' => rw [(mem_levelL (succ n) x).mp h']; exact TreeN.le_refl _
    · intro h
      cases le_succ_cases h with
      | inl h' => exact inL_appL_left _ ((mem_ballL n x).mpr h')
      | inr e => exact inL_appL_right _ ((mem_levelL (succ n) x).mpr e)

theorem nodup_ballL : (n : TreeN) → NodupL (ballL b n)
  | [] => ⟨fun h => h, trivial⟩
  | c :: n => by
    cases c
    show NodupL (appL (ballL b n) (levelL b (succ n)))
    refine nodup_appL_of_disj _ _ (nodup_ballL n) (nodup_levelL (succ n)) (fun x h1 h2 => ?_)
    have a1 := (mem_ballL n x).mp h1
    rw [(mem_levelL (succ n) x).mp h2] at a1
    exact TreeN.not_lt_of_le a1 (TreeN.lt_succ_self n)

/-! ## The full finite subtree `T_n` -/

/-- **The full rooted `b`-ary subtree of depth `n`**: all ambient words of depth `≤ n`, anchored
at the ambient root. -/
def Tfull (b n : TreeN) : FTree b where
  anchor := []
  verts := ballL b n
  nodup := nodup_ballL n
  anchor_mem := (mem_ballL n []).mpr (TreeN.zero_le n)
  desc := fun x _ => ⟨x, (appL_nil x).symm⟩
  closed := fun c p h _ => (mem_ballL n p).mpr (TreeN.le_trans
    (TreeN.le_of_lt (TreeN.lt_succ_self (depth p))) ((mem_ballL n (c :: p)).mp h))

/-- **Exact membership** of `T_n`. -/
theorem Tfull_mem (n : TreeN) (x : Word (Child b)) : InL x (Tfull b n).verts ↔ PathLE (depth x) n :=
  mem_ballL n x

theorem Tfull_anchor (n : TreeN) : (Tfull b n).anchor = [] := rfl

/-- **Nesting** `T_n ⊆ T_m` for `n ≤ m`. -/
theorem Tfull_nested {n m : TreeN} (h : PathLE n m) {x : Word (Child b)}
    (hx : InL x (Tfull b n).verts) : InL x (Tfull b m).verts :=
  (Tfull_mem m x).mpr (TreeN.le_trans ((Tfull_mem n x).mp hx) h)

/-- **Primitive edge incidence of `T_n`**: an ambient edge belongs to `T_n` iff its parent has
depth `< n` (its child then has depth `≤ n`). -/
theorem Tfull_edge_iff (n : TreeN) (e : Word.Edge (Child b)) :
    InL e (Tfull b n).edges ↔ PathLT (depth e.parent) n := by
  rw [mem_edges_iff]
  unfold IsEdge
  rw [Tfull_mem, Tfull_mem, e.incid]
  constructor
  · intro ⟨_, h⟩
    exact TreeN.lt_of_succ_le h
  · intro h
    exact ⟨TreeN.le_of_lt h, TreeN.succ_le_of_lt h⟩

theorem level_mem_Tfull (n : TreeN) {x : Word (Child b)} (h : depth x = n) :
    InL x (Tfull b n).verts := by
  rw [Tfull_mem, h]
  exact TreeN.le_refl n

theorem present_Tfull {n : TreeN} {x : Word (Child b)} (h : PathLT (depth x) n) (c : Child b) :
    present (Tfull b n) x c = true :=
  memB_true ((Tfull_mem n (c :: x)).mpr (TreeN.succ_le_of_lt h))

theorem present_Tfull_level {n : TreeN} {x : Word (Child b)} (h : depth x = n) (c : Child b) :
    present (Tfull b n) x c = false := by
  refine memB_false (fun hm => ?_)
  have h2 := (Tfull_mem n (c :: x)).mp hm
  rw [depth_cons, h] at h2
  exact TreeN.not_lt_of_le h2 (TreeN.lt_succ_self n)

/-! ## Level sums and the level count -/

theorem sumL_mapL {α β : Type} (f : α → β) (l : List α) (g : β → QStar) :
    sumL (mapL f l) g = sumL l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show g (f a) + sumL (mapL f l) g = g (f a) + sumL l (fun a => g (f a))
    rw [ih]

theorem sumL_kids (w : Word (Child b)) (g : Word (Child b) → QStar) :
    sumL (kids w) g = sumC b (fun c => g (c :: w)) := by
  unfold kids
  rw [sumL_mapL, sumC_eq_sumL]

/-- List sums over a level are the Task 02 level sums. -/
theorem sumL_levelL : (n : TreeN) → (g : Word (Child b) → QStar) →
    sumL (levelL b n) g = Wired.lvl b n g
  | [], g => add_zero (g [])
  | c :: n, g => by
    cases c
    show sumL (bindL kids (levelL b n)) g = Wired.lvl b n (fun w => sumC b (fun c => g (c :: w)))
    rw [sumL_bindL, sumL_congr (fun w _ => sumL_kids w g)]
    exact sumL_levelL n _

/-- **The level count**: the depth-`n` level has `b^n` vertices. -/
theorem level_count (n : TreeN) :
    sumL (levelL b n) (fun _ => (𝟙 : QStar)) = natCast (Wired.powN b n) := by
  rw [sumL_levelL, Wired.lvl_const, mul_one, Wired.natCast_powN]

/-! ## Local form of the Kirchhoff current -/

/-- The current through the parent edge of `x` (zero at the anchor-free root word, and zero if the
parent is not listed). -/
def upT (T : FTree b) (U : Word (Child b) → QStar) : Word (Child b) → QStar
  | [] => 𝟘
  | c :: p => ind (memV T p) * (U (c :: p) + -U p)

theorem starCurrent_split (T : FTree b) (v : Word (Child b)) (U : Word (Child b) → QStar)
    (x : Word (Child b)) :
    starCurrent T v U x = sumC b (fun c => pt (c :: v) x * (ind (present T v c) *
        dE (Word.edgeTo v c) U)) +
      pt v x * sumC b (fun c => ind (present T v c) * (U v + -U (c :: v))) := by
  unfold starCurrent
  rw [← sumC_mul_left, ← sumC_add]
  refine sumC_congr fun c => ?_
  show ind (present T v c) * ((pt (c :: v) x + -pt v x) * (U (c :: v) + -U v)) =
    pt (c :: v) x * (ind (present T v c) * (U (c :: v) + -U v)) +
      pt v x * (ind (present T v c) * (U v + -U (c :: v)))
  rw [(neg_sub' (U v) (U (c :: v))).symm, mul_neg, mul_neg, right_distrib, neg_mul, left_distrib,
    mul_neg, mul_left_comm (ind (present T v c)) (pt (c :: v) x),
    mul_left_comm (ind (present T v c)) (pt v x)]

/-- **Local form of the Kirchhoff current** of a finite addressed subtree at a listed vertex:
the currents through the edges to the present children plus the current through the parent edge. -/
theorem actT_local (T : FTree b) (U : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : InL x T.verts) :
    actT T U x = sumC b (fun c => ind (present T x c) * (U x + -U (c :: x))) + upT T U x := by
  rw [actT_assembly, sumL_congr (fun v _ => starCurrent_split T v U x), sumL_add]
  have h2 : sumL T.verts (fun v => pt v x * sumC b (fun c => ind (present T v c) *
      (U v + -U (c :: v)))) = sumC b (fun c => ind (present T x c) * (U x + -U (c :: x))) := by
    rw [sumL_congr (g := fun v => pt x v * sumC b (fun c => ind (present T v c) *
      (U v + -U (c :: v)))) (fun v _ => by rw [pt_comm]), sumL_pt_mem T.nodup hx]
  rw [h2, add_comm]
  refine congrArg _ ?_
  cases x with
  | nil =>
    refine sumL_eq_zero fun v _ => sumC_eq_zero fun c => ?_
    rw [pt_cons_nil, zero_mul]
  | cons c0 p =>
    rw [sumL_congr (g := fun v => pt p v * (ind (present T v c0) * dE (Word.edgeTo v c0) U))
      (fun v _ => by
        rw [sumC_congr (g := fun c => pt v p * (pt c c0 * (ind (present T v c) *
          dE (Word.edgeTo v c) U))) (fun c => by rw [pt_cons_cons, mul_assoc]), sumC_mul_left,
          sumC_pt_child, pt_comm]), sumL_pt T.nodup]
    show ind (memB p T.verts) * (ind (memB (c0 :: p) T.verts) * (U (c0 :: p) + -U p)) =
      ind (memB p T.verts) * (U (c0 :: p) + -U p)
    rw [memB_true hx, ind_true, one_mul]

/-- In `T_n` a listed nonroot vertex has its parent listed. -/
theorem upT_Tfull (n : TreeN) (U : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : InL x (Tfull b n).verts) : upT (Tfull b n) U x = Wired.up U x := by
  cases x with
  | nil => rfl
  | cons c p =>
    show ind (memB p (Tfull b n).verts) * (U (c :: p) + -U p) = U (c :: p) + -U p
    rw [memB_true ((Tfull b n).closed c p hx (fun e => nomatch e)), ind_true, one_mul]

/-- **At an interior vertex of `T_n` (depth `< n`) the Kirchhoff current is the Task 02 net
current** `netOut` (all `b` children present, plus the parent edge). -/
theorem actT_Tfull_interior {n : TreeN} (U : Word (Child b) → QStar) {x : Word (Child b)}
    (h : PathLT (depth x) n) : actT (Tfull b n) U x = Wired.netOut U x := by
  have hx : InL x (Tfull b n).verts := (Tfull_mem n x).mpr (TreeN.le_of_lt h)
  rw [actT_local _ U hx, upT_Tfull n U hx]
  unfold Wired.netOut Wired.down
  rw [sumC_congr (g := fun c => U x + -U (c :: x)) (fun c => by
    rw [present_Tfull h, ind_true, one_mul])]

/-- At a level-`n` vertex of `T_n` only the parent edge carries current. -/
theorem actT_Tfull_level {n : TreeN} (U : Word (Child b) → QStar) {x : Word (Child b)}
    (h : depth x = n) : actT (Tfull b n) U x = Wired.up U x := by
  have hx := level_mem_Tfull (b := b) n h
  rw [actT_local _ U hx, upT_Tfull n U hx, sumC_eq_zero (fun c => by
    rw [present_Tfull_level h, ind_false, zero_mul]), zero_add]

/-- Comparing `T_{m+1}` with `T_m` at a vertex of depth `< m`: the same current. -/
theorem actT_Tfull_succ_interior {m : TreeN} (U : Word (Child b) → QStar) {x : Word (Child b)}
    (h : PathLT (depth x) m) : actT (Tfull b (succ m)) U x = actT (Tfull b m) U x := by
  rw [actT_Tfull_interior U h, actT_Tfull_interior U (TreeN.lt_trans h (TreeN.lt_succ_self m))]

/-- Comparing `T_{m+1}` with `T_m` at a vertex of depth `m`: the extra current through the `b`
new edges to its children. -/
theorem actT_Tfull_succ_level {m : TreeN} (U : Word (Child b) → QStar) {x : Word (Child b)}
    (h : depth x = m) :
    actT (Tfull b (succ m)) U x = actT (Tfull b m) U x + Wired.down U x := by
  have h' : PathLT (depth x) (succ m) := by rw [h]; exact TreeN.lt_succ_self m
  rw [actT_Tfull_interior U h', actT_Tfull_level U h]
  exact add_comm _ _

/-! ## Terminal enumerations and admissible cutoffs -/

/-- **A finite nonempty duplicate-free enumeration of ambient terminal words.** -/
structure Terminals (b : TreeN) where
  list : List (Word (Child b))
  nodup : NodupL list
  nonempty : ∃ x, InL x list

/-- Boolean terminal membership. -/
def Terminals.memB (B : Terminals b) (x : Word (Child b)) : Bool := LocalStar.memB x B.list

/-- `N` is an **admissible cutoff** for `B`: every terminal has depth strictly below `N`. -/
def Admissible (B : Terminals b) (N : TreeN) : Prop := ∀ x, InL x B.list → PathLT (depth x) N

/-- Larger cutoffs stay admissible. -/
theorem admissible_mono {B : Terminals b} {N M : TreeN} (hN : Admissible B N) (h : PathLE N M) :
    Admissible B M :=
  fun x hx => TreeN.lt_of_lt_of_le (hN x hx) h

/-- The maximum of two unary paths. -/
def maxN (m n : TreeN) : TreeN := if PathLE m n then n else m

theorem le_maxN_left (m n : TreeN) : PathLE m (maxN m n) := by
  unfold maxN
  by_cases h : PathLE m n
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact TreeN.le_refl m

theorem le_maxN_right (m n : TreeN) : PathLE n (maxN m n) := by
  unfold maxN
  by_cases h : PathLE m n
  · rw [ite_eq_left h]; exact TreeN.le_refl n
  · rw [ite_eq_right h]
    cases TreeN.le_or_lt m n with
    | inl h' => exact absurd h' h
    | inr h' => exact TreeN.le_of_lt h'

/-- The maximal depth of a list of words. -/
def maxDepth : List (Word (Child b)) → TreeN
  | [] => TreeN.zero
  | x :: l => maxN (depth x) (maxDepth l)

theorem depth_le_maxDepth : (l : List (Word (Child b))) → ∀ x, InL x l → PathLE (depth x) (maxDepth l)
  | [], _, h => h.elim
  | y :: l, x, h => by
    cases h with
    | inl e => rw [e]; exact le_maxN_left _ _
    | inr h => exact TreeN.le_trans (depth_le_maxDepth l x h) (le_maxN_right _ _)

/-- **The witnessed cutoff** `1 + max depth`. -/
def cutoff (B : Terminals b) : TreeN := succ (maxDepth B.list)

theorem cutoff_admissible (B : Terminals b) : Admissible B (cutoff B) :=
  fun x hx => TreeN.lt_succ_of_le (depth_le_maxDepth B.list x hx)

end Ground

end LocalStar
end
