module

public import LocalStar.BarycentricMetric
public import LocalStar.TreeRBounds
public import TreeAnalysis.ApproxClosure

@[expose] public section

/-!
# Task 32C — independent real edge flows

Scalars: the existing real carrier `TreeR QStar` with its order and the finite real sums `sumRL`
and absolute value `absR` (relocated unchanged to `LocalStar.BarycentricMetric`).  Vertices are the
words `Word (Child b)`, the root is `[]`, the children of `v` are `c :: v`, a nonempty word names its
incoming edge.  Everything holds for an arbitrary arity `b : TreeN`, including `b = 0`.

Nothing in this module refers to the completion `BaryComplete b`: the real-flow carrier, its weights,
tails, finite truncation coefficients and the rational approximation lemmas are stated independently.

**Task 32D additions (§D, explicit approximation from supplied data):** `LowerApprox`,
`lowDeficit` (nonnegative by `lowDeficit_nonneg`), the explicit simplex point `ratSimplexPt` with its
coefficient `L¹` estimate `ratSimplexPt_err`; `ratVal`, `lowQ` (explicit lower rational
approximants of a Cauchy representative, `lowQ_spec`); `RealFlowRep` (supplied edge
representatives), `repSumSeq`, `childSeq`, `weightSeq`, `truncCoefSeq` (representatives of the
truncation coefficients, `mkR_truncCoefSeq`); the explicit approximation `repApproxPt` (mass one
`repApproxPt_total`, uniform global estimate `repApproxPt_err`) and the explicit sequence
`repApproxSeq` with `repApproxSeq_err`.  These are definitions computed from the supplied data; no
existential density statement is used to define them.

**Task 32E additions (§E, intrinsic finite `L¹` distances; still independent of the completion):**
`BijectiveMap` (proposition-level bijectivity); the independent carrier `SummableRealFlow b`
(a `RealFlow b` with `RealTailCond`), `realFlow_ext`, `summableRealFlow_ext`; the finite partial
distance `FlowDistN F G N` of two arbitrary real coordinate functions over `shellL b 0 N` with D1–D5
(`flowDistN_nonneg`, `flowDistN_symm`, `flowDistN_self`, `flowDistN_triangle`, `flowDistN_mono`);
the generic dyadic finite-sum limit `DyadicSupLimit` with uniqueness `dyadicSupLimit_unique`; the
intrinsic relation `FlowL1Distance F G r` (all partial sums `≤ r`, and `r ≤` some partial sum
`+ eps k` for every `k`) with uniqueness `flowL1Distance_unique`, nonnegativity, symmetry, diagonal,
triangle inequality, one-edge bounds `absR_le_flowDistN`, `absR_le_of_flowL1Distance`, and the
zero-distance criterion `flowL1Distance_zero_coord` / `flowL1Distance_of_eq`.  No supremum or
infinite-summation operator is introduced.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ maxN)
open Word (depth)

namespace LocalStar

namespace SComplex

open FTree Ground Energy

variable {b : TreeN}

/-! ## §0. Finite real sums -/

/-! The RealSums laws are provided by Foundation.RealListSums. -/

/-! ## §0'. Absolute values and order in `TreeR QStar` -/

section RealAbs

theorem absR_mk (c : CSeq QStar) : absR (TreeR.mkR c) = TreeR.mkR (absSeq c) := rfl

theorem absR_nonneg (x : TreeR QStar) : 𝟘 ≤ absR x := by
  induction x using TreeR.ind_mkR with
  | h c => exact RBound.zero_le_mkR (absSeq c) fun n => abs_nonneg (c.seq n)

theorem le_absR (x : TreeR QStar) : x ≤ absR x := by
  induction x using TreeR.ind_mkR with
  | h c => exact RBound.mkR_le_mkR c (absSeq c) TreeN.zero fun n _ => le_abs_self (c.seq n)

theorem neg_le_absR (x : TreeR QStar) : -x ≤ absR x := by
  induction x using TreeR.ind_mkR with
  | h c => exact RBound.mkR_le_mkR (negSeq c) (absSeq c) TreeN.zero fun n _ => neg_le_abs (c.seq n)

theorem absR_add_le (x y : TreeR QStar) : absR (x + y) ≤ absR x + absR y := by
  induction x using TreeR.ind_mkR with | h a => ?_
  induction y using TreeR.ind_mkR with | h c => ?_
  exact RBound.mkR_le_mkR (absSeq (addSeq a c)) (addSeq (absSeq a) (absSeq c)) TreeN.zero
    fun n _ => abs_add (a.seq n) (c.seq n)

theorem absR_neg (x : TreeR QStar) : absR (-x) = absR x := by
  induction x using TreeR.ind_mkR with
  | h c => exact TreeR.mkR_sound (seqEquiv_of_eq fun n => abs_neg (c.seq n))

theorem absR_sub_comm (x y : TreeR QStar) : absR (x + -y) = absR (y + -x) := by
  rw [← absR_neg, neg_sub']

theorem absR_mul_ofQ (x : TreeR QStar) {a : QStar} (ha : 𝟘 ≤ a) :
    absR (x * TreeR.ofQ a) = absR x * TreeR.ofQ a := by
  induction x using TreeR.ind_mkR with
  | h c => exact TreeR.mkR_sound (seqEquiv_of_eq fun n => by
      show abs (c.seq n * a) = abs (c.seq n) * a
      rw [abs_mul, abs_of_zero_le ha])

/-- A nonnegative real is its own absolute value. -/
theorem absR_of_nonneg {x : TreeR QStar} (h : 𝟘 ≤ x) : absR x = x := by
  obtain ⟨c, rfl, hc⟩ := (TreeR.nonneg_iff x).1 h
  refine TreeR.mkR_sound fun k => ?_
  obtain ⟨N, hN⟩ := hc (succ k)
  refine ⟨N, fun n hn => ?_⟩
  show abs (abs (c.seq n) + -c.seq n) ≤ eps k
  cases TOField.le_total 𝟘 (c.seq n) with
  | inl h0 => rw [abs_of_zero_le h0, add_neg_cancel, abs_zero]; exact eps_nonneg k
  | inr h0 =>
    have hneg : 𝟘 ≤ -c.seq n := by
      have h1 := neg_le_neg h0
      rw [neg_zero] at h1
      exact h1
    rw [abs_of_nonpos (nonneg_of_zero_le hneg), abs_of_zero_le (add_nonneg' hneg hneg),
      ← eps_succ_add k]
    have h2 : -c.seq n ≤ eps (succ k) := by
      have h3 := neg_le_neg (hN n hn)
      rw [neg_neg] at h3
      exact h3
    exact add_le_add h2 h2

theorem absR_zero : absR (𝟘 : TreeR QStar) = 𝟘 := absR_of_nonneg (TreeR.le_refl _)

/-- `x - y ≤ e` gives `x ≤ e + y`. -/
theorem real_le_add_of_sub_le {x y e : TreeR QStar} (h : x + -y ≤ e) : x ≤ e + y := by
  have h1 := TreeR.add_le_add_right y h
  rw [add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

/-- `y ≤ x` gives `0 ≤ x - y`. -/
theorem real_sub_nonneg {x y : TreeR QStar} (h : y ≤ x) : 𝟘 ≤ x + -y := by
  have h1 := TreeR.add_le_add_right (-y) h
  rw [add_neg_cancel] at h1
  exact h1

/-- `x ≤ e + y` gives `x - y ≤ e`. -/
theorem real_sub_le_of_le_add {x y e : TreeR QStar} (h : x ≤ e + y) : x + -y ≤ e := by
  have h1 := TreeR.add_le_add_right (-y) h
  rw [add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

/-- One-coordinate upper estimate from an absolute-value bound. -/
theorem le_of_absR_sub_le {x y : TreeR QStar} {e : TreeR QStar} (h : absR (x + -y) ≤ e) :
    x ≤ e + y :=
  real_le_add_of_sub_le (TreeR.le_trans (le_absR _) h)

/-- One-coordinate lower estimate from an absolute-value bound. -/
theorem ge_of_absR_sub_le {x y : TreeR QStar} {e : TreeR QStar} (h : absR (x + -y) ≤ e) :
    y ≤ e + x := by
  rw [absR_sub_comm] at h
  exact le_of_absR_sub_le h

/-- An absolute value bound from two one-sided bounds of a difference of known sign. -/
theorem absR_sub_le_of_between {x y e : TreeR QStar} (h1 : y ≤ x) (h2 : x ≤ e + y) :
    absR (x + -y) ≤ e := by
  rw [absR_of_nonneg (real_sub_nonneg h1)]
  exact real_sub_le_of_le_add h2

/-- The triangle inequality for real differences. -/
theorem absR_sub_triangle (x y z : TreeR QStar) : absR (x + -z) ≤ absR (x + -y) + absR (y + -z) := by
  rw [← sub_add_sub x y z]
  exact absR_add_le _ _

/-- **Rational approximation from below** of a nonnegative real (a proposition-level existence
statement, obtained from a Cauchy representative; no selection function). -/
theorem exists_rat_below {x : TreeR QStar} (hx : 𝟘 ≤ x) (k : TreeN) :
    ∃ r : QStar, 𝟘 ≤ r ∧ TreeR.ofQ r ≤ x ∧ x ≤ TreeR.ofQ r + TreeR.ofQ (eps k) := by
  obtain ⟨q, hq1, hq2⟩ := TreeR.rat_dense x (succ k)
  have hlow : TreeR.ofQ (q + -eps (succ k)) ≤ x := by
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]
    exact real_sub_le_of_le_add hq1
  have hup : x ≤ TreeR.ofQ (q + -eps (succ k)) + TreeR.ofQ (eps k) := by
    rw [← TreeR.ofQ_add, add_assoc, ← eps_succ_add k, ← add_assoc (-eps (succ k)), neg_add_cancel,
      zero_add, TreeR.ofQ_add]
    exact hq2
  cases TOField.le_total 𝟘 (q + -eps (succ k)) with
  | inl h0 => exact ⟨_, h0, hlow, hup⟩
  | inr h0 =>
    refine ⟨𝟘, TOField.le_refl _, hx, TreeR.le_trans hup ?_⟩
    exact TreeR.add_le_add_right _ (TreeR.ofQ_le_ofQ h0)

end RealAbs

/-! ## §0''. Finite choice on a list (no choice principle: induction on the list) -/

/-- **Finite choice**: proposition-level choices at the members of a finite list assemble into one
rational function (by induction on the list, using decidable equality of the index type). -/
theorem exists_fun_on_list {α : Type} [DecidableEq α] {P : α → QStar → Prop} :
    (l : List α) → (∀ x, InL x l → ∃ r, P x r) → ∃ f : α → QStar, ∀ x, InL x l → P x (f x)
  | [], _ => ⟨fun _ => 𝟘, fun _ h => h.elim⟩
  | a :: l, h => by
    obtain ⟨r, hr⟩ := h a (Or.inl rfl)
    obtain ⟨f, hf⟩ := exists_fun_on_list l (fun x hx => h x (Or.inr hx))
    refine ⟨fun x => if x = a then r else f x, fun x hx => ?_⟩
    match decEq x a with
    | isTrue e =>
      show P x (if x = a then r else f x)
      rw [ite_eq_left e, e]
      exact hr
    | isFalse ne =>
      show P x (if x = a then r else f x)
      rw [ite_eq_right ne]
      exact hf x (hx.resolve_left ne)


/-! ## §1. The independent real-flow carrier (F1–F4) -/

/-- The total outgoing real flow of a vertex: `Σ_c F (c :: v)` over `Child.enum b`. -/
def childR (F : Word (Child b) → TreeR QStar) (v : Word (Child b)) : TreeR QStar :=
  sumRL (Child.enum b) (fun c => F (c :: v))

/-- **Real edge flows**, stated independently of any barycentric point or completion point:
F1 zero root coordinate, F2 nonnegativity, F3 root outflow `≤ 1`, F4 nonroot conservation
inequality `Σ_c F (c :: v) ≤ F v`. -/
structure RealFlow (b : TreeN) where
  fn : Word (Child b) → TreeR QStar
  root_zero : fn [] = 𝟘
  nonneg : ∀ e, 𝟘 ≤ fn e
  root_out : sumRL (Child.enum b) (fun c => fn [c]) ≤ 𝟙
  flow_le : ∀ v, v ≠ [] → sumRL (Child.enum b) (fun c => fn (c :: v)) ≤ fn v

theorem real_add_nonneg {x y : TreeR QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x + y := by
  have h := TreeR.add_le_add hx hy
  rw [add_zero] at h
  exact h

theorem real_mul_nonneg {x y : TreeR QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x * y := by
  have h := TreeR.mul_le_mul_of_nonneg_left hx hy
  rw [mul_zero] at h
  exact h

theorem childR_nonneg (F : RealFlow b) (v : Word (Child b)) : 𝟘 ≤ childR F.fn v :=
  sumRL_nonneg _ fun _ _ => F.nonneg _

/-! ## §2. Reconstructed real vertex weights (W1–W3) -/

/-- **Reconstructed real vertex weights**: `w([]) = 1 − Σ_c F [c]`, `w(v) = F v − Σ_c F (c :: v)`. -/
def weightR (F : Word (Child b) → TreeR QStar) : Word (Child b) → TreeR QStar
  | [] => 𝟙 + -childR F []
  | c :: v => F (c :: v) + -childR F (c :: v)

/-- **W1.** Every reconstructed weight of a real flow is nonnegative. -/
theorem weightR_nonneg (F : RealFlow b) : (v : Word (Child b)) → 𝟘 ≤ weightR F.fn v
  | [] => real_sub_nonneg F.root_out
  | c :: v => real_sub_nonneg (F.flow_le (c :: v) (fun h => nomatch h))

/-- **W2.** Nonroot conservation identity `w(v) + Σ_c F (c :: v) = F v`. -/
theorem weightR_add_child (F : Word (Child b) → TreeR QStar) {v : Word (Child b)} (hv : v ≠ []) :
    weightR F v + childR F v = F v := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c w =>
    show F (c :: w) + -childR F (c :: w) + childR F (c :: w) = F (c :: w)
    rw [add_assoc, neg_add_cancel, add_zero]

/-- **W3.** Root normalization `w([]) + Σ_c F [c] = 1`. -/
theorem weightR_root_add (F : Word (Child b) → TreeR QStar) : weightR F [] + childR F [] = 𝟙 := by
  show 𝟙 + -childR F [] + childR F [] = 𝟙
  rw [add_assoc, neg_add_cancel, add_zero]

/-! ## §3. Finite levels: mass conservation and telescoping (W4) -/

theorem sumRL_mapL {α β : Type} (f : α → β) (g : β → TreeR QStar) : (l : List α) →
    sumRL (mapL f l) g = sumRL l (fun x => g (f x))
  | [] => rfl
  | x :: l => by
    show g (f x) + sumRL (mapL f l) g = g (f x) + sumRL l (fun x => g (f x))
    rw [sumRL_mapL f g l]

theorem sumRL_kids (w : Word (Child b)) (F : Word (Child b) → TreeR QStar) :
    sumRL (kids w) F = childR F w :=
  sumRL_mapL _ _ _

/-- **The finite real level flow** `Σ_{depth e = n} F e`. -/
def levelR (F : Word (Child b) → TreeR QStar) (n : TreeN) : TreeR QStar := sumRL (levelL b n) F

theorem sumRL_levelL_succ (F : Word (Child b) → TreeR QStar) (n : TreeN) :
    sumRL (levelL b (succ n)) F = sumRL (levelL b n) (childR F) := by
  show sumRL (bindL kids (levelL b n)) F = _
  rw [sumRL_bindL]
  exact sumRL_congr _ fun w _ => sumRL_kids w F

/-- **W4. The finite-level real mass identity** (for an arbitrary real edge function):
`Σ_{depth v ≤ N} w(v) + Σ_{depth v = N} Σ_c F (c :: v) = 1`. -/
theorem realMass_identity (F : Word (Child b) → TreeR QStar) :
    (N : TreeN) → sumRL (ballL b N) (weightR F) + sumRL (levelL b N) (childR F) = 𝟙
  | [] => by
    show weightR F [] + 𝟘 + (childR F [] + 𝟘) = 𝟙
    rw [add_zero, add_zero]
    exact weightR_root_add F
  | u :: N => by
    cases u
    show sumRL (appL (ballL b N) (levelL b (succ N))) (weightR F) +
      sumRL (levelL b (succ N)) (childR F) = 𝟙
    rw [sumRL_appL, add_assoc, ← sumRL_add,
      sumRL_congr (g := F) _ (fun v hv => weightR_add_child F (nonempty_of_level hv)),
      sumRL_levelL_succ]
    exact realMass_identity F N

/-- **W4 (telescoped form).** `Σ_{depth v ≤ N} w(v) + Σ_{depth e = N+1} F e = 1`. -/
theorem realMass_telescope (F : Word (Child b) → TreeR QStar) (N : TreeN) :
    sumRL (ballL b N) (weightR F) + levelR F (succ N) = 𝟙 := by
  unfold levelR
  rw [sumRL_levelL_succ]
  exact realMass_identity F N

/-- **W4 (one-level conservation).** The flow into level `n+1` splits into the weights on that level
and the flow into level `n+2`. -/
theorem realLevel_conservation (F : Word (Child b) → TreeR QStar) (n : TreeN) :
    levelR F (succ n) = sumRL (levelL b (succ n)) (weightR F) + levelR F (succ (succ n)) := by
  unfold levelR
  rw [sumRL_levelL_succ F (succ n), ← sumRL_add]
  exact sumRL_congr _ fun v hv => (weightR_add_child F (nonempty_of_level hv)).symm

theorem levelR_nonneg (F : RealFlow b) (n : TreeN) : 𝟘 ≤ levelR F.fn n :=
  sumRL_nonneg _ fun _ _ => F.nonneg _

/-- The level flows of a real flow are nonincreasing. -/
theorem levelR_succ_le (F : RealFlow b) (n : TreeN) :
    levelR F.fn (succ (succ n)) ≤ levelR F.fn (succ n) := by
  unfold levelR
  rw [sumRL_levelL_succ F.fn (succ n)]
  exact sumRL_le _ fun v hv => F.flow_le v (nonempty_of_level hv)

theorem levelR_one_le (F : RealFlow b) : levelR F.fn (succ TreeN.zero) ≤ 𝟙 := by
  unfold levelR
  rw [sumRL_levelL_succ]
  show childR F.fn [] + 𝟘 ≤ 𝟙
  rw [add_zero]
  exact F.root_out

/-- Every level flow of a real flow is at most `1`. -/
theorem levelR_le_one (F : RealFlow b) : (n : TreeN) → levelR F.fn (succ n) ≤ 𝟙
  | [] => levelR_one_le F
  | u :: n => by
    cases u
    exact TreeR.le_trans (levelR_succ_le F n) (levelR_le_one F n)

/-! ## §4. Real-flow tail conditions -/

/-- **Finite real shell mass** `T_{N,j}(F) = Σ_{N < depth e ≤ N + j} F e`. -/
def realShell (F : Word (Child b) → TreeR QStar) (N j : TreeN) : TreeR QStar :=
  sumRL (shellL b N j) F

/-- **The propositional real tail condition**: for every precision `k` there is a depth `N` beyond
which every finite deeper shell carries mass in `[0, eps k]`.  No cutoff function is asserted. -/
def RealTailCond (F : Word (Child b) → TreeR QStar) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ M j, PathLE N M →
    𝟘 ≤ realShell F M j ∧ realShell F M j ≤ TreeR.ofQ (eps k)

/-- **The tracked real tail condition** with a supplied cutoff function `μ`. -/
def RealTailMod (F : Word (Child b) → TreeR QStar) (μ : TreeN → TreeN) : Prop :=
  ∀ k M j, PathLE (μ k) M → realShell F M j ≤ TreeR.ofQ (eps k)

theorem realShell_nonneg (F : RealFlow b) (N j : TreeN) : 𝟘 ≤ realShell F.fn N j :=
  sumRL_nonneg _ fun _ _ => F.nonneg _

/-- A supplied cutoff function gives the propositional tail condition. -/
theorem realTailCond_of_mod (F : RealFlow b) {μ : TreeN → TreeN} (h : RealTailMod F.fn μ) :
    RealTailCond F.fn :=
  fun k => ⟨μ k, fun M j hM => ⟨realShell_nonneg F M j, h k M j hM⟩⟩

/-- The one-level shell is the next level. -/
theorem realShell_one (F : Word (Child b) → TreeR QStar) (N : TreeN) :
    realShell F N (succ TreeN.zero) = levelR F (succ N) := rfl

/-- **W5 (level form).** Under the tail condition the flow through deep levels is small. -/
theorem realTail_level_small {F : Word (Child b) → TreeR QStar} (hT : RealTailCond F) (k : TreeN) :
    ∃ N : TreeN, ∀ n, PathLE N n → levelR F (succ n) ≤ TreeR.ofQ (eps k) := by
  obtain ⟨N, hN⟩ := hT k
  exact ⟨N, fun n hn => by rw [← realShell_one]; exact (hN n _ hn).2⟩

/-- **W5 (weight form).** Under the tail condition, the weights inside deep balls carry mass
between `1 − eps k` and `1` (a finite-level statement; no infinite sum is formed). -/
theorem realTail_weight_mass (F : RealFlow b) (hT : RealTailCond F.fn) (k : TreeN) :
    ∃ N : TreeN, ∀ n, PathLE N n →
      𝟙 ≤ sumRL (ballL b n) (weightR F.fn) + TreeR.ofQ (eps k) ∧
        sumRL (ballL b n) (weightR F.fn) ≤ 𝟙 := by
  obtain ⟨N, hN⟩ := realTail_level_small hT k
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · rw [← realMass_telescope F.fn n]
    exact TreeR.add_le_add_left _ (hN n hn)
  · have h := TreeR.add_le_add_left (sumRL (ballL b n) (weightR F.fn)) (levelR_nonneg F (succ n))
    rw [add_zero, realMass_telescope] at h
    exact h

/-! ## §4'. Real coefficient realizations -/

/-- **The real edge realization of finitely listed real coefficients**:
`R_{S,c}(e) = Σ_{u ∈ S} c(u) · ecoord u e`.  (On a finite real barycentric point `p`, with
`S = dedupL p.supp` and `c = p.coef`, this is literally `realizeR p`.) -/
def coefRealize (S : List (Word (Child b))) (c : Word (Child b) → TreeR QStar) (e : Word (Child b)) :
    TreeR QStar :=
  sumRL S (fun u => c u * TreeR.ofQ (ecoord u e))

/-- One-vertex conservation of a coefficient realization. -/
theorem coefRealize_flow {S : List (Word (Child b))} (hS : NodupL S) (c : Word (Child b) → TreeR QStar)
    {v : Word (Child b)} (hv : v ≠ []) :
    coefRealize S c v = TreeR.ofQ (ind (memB v S)) * c v + childR (coefRealize S c) v := by
  unfold coefRealize childR
  rw [sumRL_congr (g := fun u => TreeR.ofQ (pt v u) * c u +
      sumRL (Child.enum b) (fun d => c u * TreeR.ofQ (ecoord u (d :: v)))) _
      (fun u _ => by
        rw [ecoord_flow hv u, TreeR.ofQ_add, left_distrib, sumC_eq_sumL, ← sumRL_ofQ,
          ← sumRL_mul_left, mul_comm (c u) (TreeR.ofQ (pt v u))]),
    sumRL_add, sumRL_pt hS, sumRL_swap]

/-- Root normalization of a coefficient realization. -/
theorem coefRealize_root_flow {S : List (Word (Child b))} (hS : NodupL S)
    (c : Word (Child b) → TreeR QStar) :
    sumRL S c = TreeR.ofQ (ind (memB [] S)) * c [] + childR (coefRealize S c) [] := by
  unfold coefRealize childR
  rw [sumRL_congr (g := fun u => TreeR.ofQ (pt [] u) * c u +
      sumRL (Child.enum b) (fun d => c u * TreeR.ofQ (ecoord u [d]))) _
      (fun u _ => by
        show c u = TreeR.ofQ (pt [] u) * c u +
          sumRL (Child.enum b) (fun d => c u * TreeR.ofQ (ecoord u [d]))
        rw [sumRL_mul_left, mul_comm (TreeR.ofQ (pt [] u)) (c u), ← left_distrib, sumRL_ofQ,
          ← sumC_eq_sumL, ← TreeR.ofQ_add, ← ecoord_root_flow u, TreeR.ofQ_one, mul_one]),
    sumRL_add, sumRL_pt hS, sumRL_swap]

theorem coefRealize_root (S : List (Word (Child b))) (c : Word (Child b) → TreeR QStar) :
    coefRealize S c [] = 𝟘 :=
  sumRL_eq_zero _ fun u _ => by
    rw [ecoord_not_mem (fun h => ((mem_sufs [] u).mp h).1 rfl), TreeR.ofQ_zero, mul_zero]

theorem coefRealize_nonneg (S : List (Word (Child b))) {c : Word (Child b) → TreeR QStar}
    (hc : ∀ v, 𝟘 ≤ c v) (e : Word (Child b)) : 𝟘 ≤ coefRealize S c e :=
  sumRL_nonneg _ fun u _ => real_mul_nonneg (hc u) (TreeR.ofQ_le_ofQ (flow_ecoord_nonneg u e))

/-- A coefficient realization vanishes on edges deeper than every listed vertex. -/
theorem coefRealize_deep (S : List (Word (Child b))) (c : Word (Child b) → TreeR QStar)
    {e : Word (Child b)} (h : PathLT (maxDepth S) (depth e)) : coefRealize S c e = 𝟘 :=
  sumRL_eq_zero _ fun u hu => by
    rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt (depth_le_maxDepth S u hu) h),
      TreeR.ofQ_zero, mul_zero]

/-! ## §5. Real truncation coefficients and their exact realization -/

/-- **Truncation coefficients** at depth `N`: the weight below depth `N`, the full incoming flow
(`w + Σ_c F (c :: v)`) at depth `N` (so the root has coefficient `1` when `N = 0`), zero deeper. -/
def truncCoefR (F : Word (Child b) → TreeR QStar) (N : TreeN) (v : Word (Child b)) : TreeR QStar :=
  TreeR.ofQ (ind (decide (PathLE (depth v) N))) * weightR F v +
    TreeR.ofQ (ind (decide (depth v = N))) * childR F v

theorem truncCoefR_lt (F : Word (Child b) → TreeR QStar) {N : TreeN} {v : Word (Child b)}
    (h : PathLT (depth v) N) : truncCoefR F N v = weightR F v := by
  unfold truncCoefR
  rw [decide_eq_true (TreeN.le_of_lt h), decide_eq_false (TreeN.ne_of_lt h), ind_true, ind_false,
    TreeR.ofQ_one, TreeR.ofQ_zero, one_mul, zero_mul, add_zero]

theorem truncCoefR_eq (F : Word (Child b) → TreeR QStar) {N : TreeN} {v : Word (Child b)}
    (h : depth v = N) : truncCoefR F N v = weightR F v + childR F v := by
  unfold truncCoefR
  rw [decide_eq_true (h ▸ TreeN.le_refl (depth v)), decide_eq_true h, ind_true, TreeR.ofQ_one,
    one_mul, one_mul]

theorem truncCoefR_gt (F : Word (Child b) → TreeR QStar) {N : TreeN} {v : Word (Child b)}
    (h : PathLT N (depth v)) : truncCoefR F N v = 𝟘 := by
  unfold truncCoefR
  rw [decide_eq_false (fun h' => TreeN.not_lt_of_le h' h),
    decide_eq_false (fun e => TreeN.ne_of_lt h e.symm), ind_false, TreeR.ofQ_zero, zero_mul,
    zero_mul, add_zero]

/-- At depth `N` a nonroot vertex carries its incoming flow. -/
theorem truncCoefR_level (F : Word (Child b) → TreeR QStar) {N : TreeN} {v : Word (Child b)}
    (hv : v ≠ []) (h : depth v = N) : truncCoefR F N v = F v := by
  rw [truncCoefR_eq F h]
  exact weightR_add_child F hv

/-- For `N = 0` the root has coefficient one. -/
theorem truncCoefR_zero_root (F : Word (Child b) → TreeR QStar) : truncCoefR F TreeN.zero [] = 𝟙 := by
  rw [truncCoefR_eq F (N := TreeN.zero) (v := []) rfl]
  exact weightR_root_add F

theorem truncCoefR_nonneg (F : RealFlow b) (N : TreeN) (v : Word (Child b)) :
    𝟘 ≤ truncCoefR F.fn N v :=
  real_add_nonneg (real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (weightR_nonneg F v))
    (real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (childR_nonneg F v))

theorem truncCoefR_vanish (F : Word (Child b) → TreeR QStar) (N : TreeN) (v : Word (Child b))
    (hv : ¬ InL v (ballL b N)) : truncCoefR F N v = 𝟘 := by
  cases TreeN.le_or_lt (depth v) N with
  | inl h => exact absurd ((mem_ballL N v).mpr h) hv
  | inr h => exact truncCoefR_gt F h

/-- **Total mass one** of the truncation coefficients. -/
theorem truncCoefR_total (F : Word (Child b) → TreeR QStar) (N : TreeN) :
    sumRL (ballL b N) (truncCoefR F N) = 𝟙 := by
  have h1 : sumRL (ballL b N) (fun v => TreeR.ofQ (ind (decide (PathLE (depth v) N))) * weightR F v) =
      sumRL (ballL b N) (weightR F) :=
    sumRL_congr _ fun v hv => by
      rw [decide_eq_true ((mem_ballL N v).mp hv), ind_true, TreeR.ofQ_one, one_mul]
  have h2 : sumRL (ballL b N) (fun v => TreeR.ofQ (ind (decide (depth v = N))) * childR F v) =
      sumRL (levelL b N) (childR F) := by
    rw [← sumRL_sub_carrier (f := fun v => TreeR.ofQ (ind (decide (depth v = N))) * childR F v)
      (nodup_levelL N) (nodup_ballL N)
      (fun v hv => (mem_ballL N v).mpr ((mem_levelL N v).mp hv ▸ TreeN.le_refl _))
      (fun v _ hv => by
        show TreeR.ofQ (ind (decide (depth v = N))) * childR F v = 𝟘
        rw [decide_eq_false (fun e => hv ((mem_levelL N v).mpr e)), ind_false, TreeR.ofQ_zero,
          zero_mul])]
    exact sumRL_congr _ fun v hv => by
      rw [decide_eq_true ((mem_levelL N v).mp hv), ind_true, TreeR.ofQ_one, one_mul]
  unfold truncCoefR
  rw [sumRL_add, h1, h2]
  exact realMass_identity F N

/-- **The real realization of the truncation coefficients** at an edge `e`:
`Σ_{depth u ≤ N} c_N(u) · ecoord u e`. -/
def truncRealize (F : Word (Child b) → TreeR QStar) (N : TreeN) (e : Word (Child b)) : TreeR QStar :=
  coefRealize (ballL b N) (truncCoefR F N) e

/-- One-vertex conservation of the truncation realization. -/
theorem truncRealize_flow (F : Word (Child b) → TreeR QStar) (N : TreeN) {v : Word (Child b)}
    (hv : v ≠ []) :
    truncRealize F N v = TreeR.ofQ (ind (memB v (ballL b N))) * truncCoefR F N v +
      childR (truncRealize F N) v :=
  coefRealize_flow (nodup_ballL N) _ hv

theorem truncRealize_deep (F : Word (Child b) → TreeR QStar) {N : TreeN} {e : Word (Child b)}
    (h : PathLT N (depth e)) : truncRealize F N e = 𝟘 :=
  sumRL_eq_zero _ fun u hu => by
    rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt ((mem_ballL N u).mp hu) h),
      TreeR.ofQ_zero, mul_zero]

theorem truncRealize_root (F : Word (Child b) → TreeR QStar) (N : TreeN) :
    truncRealize F N [] = 𝟘 :=
  coefRealize_root _ _

theorem truncRealize_aux (F : Word (Child b) → TreeR QStar) (N : TreeN) : (j : TreeN) →
    (v : Word (Child b)) → v ≠ [] → j + depth v = N → truncRealize F N v = F v
  | [], v, hv, hj => by
    have hd : depth v = N := hj
    rw [truncRealize_flow F N hv, memB_true ((mem_ballL N v).mpr (hd ▸ TreeN.le_refl _)), ind_true,
      TreeR.ofQ_one, one_mul, truncCoefR_eq F hd]
    have h0 : childR (truncRealize F N) v = 𝟘 := sumRL_eq_zero _ fun c _ =>
      truncRealize_deep F (by rw [depth_cons, hd]; exact TreeN.lt_succ_self N)
    rw [h0, add_zero]
    exact weightR_add_child F hv
  | u :: j, v, hv, hj => by
    cases u
    have hlt : PathLT (depth v) N := by
      rw [← hj]
      exact TreeN.lt_succ_of_le (TreeN.le_add_left _ _)
    rw [truncRealize_flow F N hv, memB_true ((mem_ballL N v).mpr (TreeN.le_of_lt hlt)), ind_true,
      TreeR.ofQ_one, one_mul, truncCoefR_lt F hlt]
    have h1 : childR (truncRealize F N) v = childR F v := sumRL_congr _ fun c _ =>
      truncRealize_aux F N j (c :: v) (fun h => nomatch h) (by rw [depth_cons, TreeN.add_succ]; exact hj)
    rw [h1]
    exact weightR_add_child F hv

/-- **Exact realization up to depth `N`** (the real counterpart of `realize_trunc_le`). -/
theorem truncRealize_le (F : Word (Child b) → TreeR QStar) {N : TreeN} {e : Word (Child b)}
    (he : e ≠ []) (h : PathLE (depth e) N) : truncRealize F N e = F e := by
  obtain ⟨j, hj⟩ := TreeN.exists_of_le h
  exact truncRealize_aux F N j e he (by rw [hj, TreeN.add_comm])

/-! ## §6. Finite rational approximation of real flows -/

theorem real_le_of_eq {x y : TreeR QStar} (h : x = y) : x ≤ y := h ▸ TreeR.le_refl x

theorem absR_sumRL_le {α : Type} (f : α → TreeR QStar) : (l : List α) →
    absR (sumRL l f) ≤ sumRL l (fun x => absR (f x))
  | [] => by rw [sumRL_nil, absR_zero]; exact TreeR.le_refl _
  | x :: l => TreeR.le_trans (absR_add_le _ _) (TreeR.add_le_add_left _ (absR_sumRL_le f l))

/-- The root path of `u` has `depth u` edges. -/
theorem sumL_sufs_ecoord : (u : Word (Child b)) → sumL (sufs u) (fun e => ecoord u e) = depthQ u
  | [] => rfl
  | c :: u => by
    show ecoord (c :: u) (c :: u) + sumL (sufs u) (fun e => ecoord (c :: u) e) = 𝟙 + depthQ u
    rw [← sumL_sufs_ecoord u, ecoord_mem (show InL (c :: u) (sufs (c :: u)) from Or.inl rfl)]
    refine congrArg (fun t => 𝟙 + t) ?_
    exact sumL_congr fun e he => by
      rw [ecoord_mem (show InL e (sufs (c :: u)) from Or.inr he), ecoord_mem he]

/-- Over any duplicate-free list of edges, the root path of `u` contributes at most `depth u`. -/
theorem sumRL_ecoord_le (u : Word (Child b)) {L : List (Word (Child b))} (hL : NodupL L) :
    sumRL L (fun e => TreeR.ofQ (ecoord u e)) ≤ TreeR.ofQ (depthQ u) := by
  refine TreeR.le_trans (sumRL_le_carrier hL (nodup_sufs u)
    (fun e _ hn => by rw [ecoord_not_mem hn, TreeR.ofQ_zero])
    (fun e _ => TreeR.ofQ_le_ofQ (flow_ecoord_nonneg u e))) ?_
  rw [sumRL_ofQ, sumL_sufs_ecoord]
  exact TreeR.le_refl _

/-- The deep part of a finite edge sum is bounded by one finite shell. -/
theorem sumRL_deep_le (F : RealFlow b) (N : TreeN) {L : List (Word (Child b))} (hL : NodupL L) :
    sumRL L (fun e => TreeR.ofQ (ind (decide (PathLT N (depth e)))) * F.fn e) ≤
      realShell F.fn N (maxDepth L) := by
  refine TreeR.le_trans (sumRL_le_carrier hL (nodup_shellL N (maxDepth L)) ?_ ?_) (real_le_of_eq ?_)
  · intro e he hn
    cases TreeN.le_or_lt (depth e) N with
    | inl h =>
      show TreeR.ofQ (ind (decide (PathLT N (depth e)))) * F.fn e = 𝟘
      rw [decide_eq_false (fun h' => TreeN.not_lt_of_le h h'), ind_false, TreeR.ofQ_zero, zero_mul]
    | inr h =>
      exact absurd ((mem_shellL N (maxDepth L)).mpr
        ⟨h, TreeN.le_trans (depth_le_maxDepth L e he) (TreeN.le_add_right _ _)⟩) hn
  · intro e _
    exact real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (F.nonneg e)
  · exact sumRL_congr _ fun e he => by
      rw [decide_eq_true ((mem_shellL N (maxDepth L)).mp he).1, ind_true, TreeR.ofQ_one, one_mul]

/-- **Finite real-simplex rational density** (coefficient form, S3): nonnegative real coefficients
of total `1` on a duplicate-free finite list `S` with a member `a` are approximated by a rational
barycentric point supported on `S`, within `2 · |S| · eps d` in coefficient `L¹`.  The proof chooses
rational approximations from below at each member (finite choice by induction on `S`) and puts the
rational deficit on `a`; it is a proposition-level existence statement. -/
theorem exists_rat_simplex_approx {S : List (Word (Child b))} (hS : NodupL S) {a : Word (Child b)}
    (ha : InL a S) {c : Word (Child b) → TreeR QStar} (hc : ∀ v, 𝟘 ≤ c v) (htot : sumRL S c = 𝟙)
    (d : TreeN) :
    ∃ q : BaryPt b, q.coef.supp = S ∧ (∀ v, ¬ InL v S → q.coef.fn v = 𝟘) ∧
      sumRL S (fun v => absR (c v + -TreeR.ofQ (q.coef.fn v))) ≤
        TreeR.ofQ (natCast (countL S) * eps d + natCast (countL S) * eps d) := by
  obtain ⟨f, hf⟩ := exists_fun_on_list S (fun u _ => exists_rat_below (hc u) d)
  have hg : ∀ u, InL u S → ind (memB u S) * f u = f u := fun u hu => by
    rw [memB_true hu, ind_true, one_mul]
  have hgn : ∀ u, ¬ InL u S → ind (memB u S) * f u = 𝟘 := fun u hu => by
    rw [memB_false hu, ind_false, zero_mul]
  have hg0 : ∀ u, 𝟘 ≤ ind (memB u S) * f u := fun u => by
    cases e : memB u S with
    | true => rw [ind_true, one_mul]; exact (hf u ((memB_iff u S).mp e)).1
    | false => rw [ind_false, zero_mul]; exact TOField.le_refl _
  have hD0R : TreeR.ofQ (𝟙 + -sumL S (fun u => ind (memB u S) * f u)) =
      sumRL S (fun u => c u + -TreeR.ofQ (ind (memB u S) * f u)) := by
    rw [sumRL_add, sumRL_neg, htot, sumRL_ofQ, TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_one]
  have hdiff : ∀ u, InL u S → 𝟘 ≤ c u + -TreeR.ofQ (ind (memB u S) * f u) := fun u hu =>
    real_sub_nonneg (by rw [hg u hu]; exact (hf u hu).2.1)
  have hD0 : 𝟘 ≤ 𝟙 + -sumL S (fun u => ind (memB u S) * f u) :=
    TreeR.le_of_ofQ_le (by rw [TreeR.ofQ_zero, hD0R]; exact sumRL_nonneg _ hdiff)
  have hcount : sumL S (fun _ => eps (K := QStar) d) = natCast (countL S) * eps d := by
    rw [← sumL_one_count, ← sumL_mul_right]
    exact sumL_congr fun _ _ => (one_mul _).symm
  have hD0le : TreeR.ofQ (𝟙 + -sumL S (fun u => ind (memB u S) * f u)) ≤
      TreeR.ofQ (natCast (countL S) * eps d) := by
    rw [hD0R, ← hcount, ← sumRL_ofQ]
    refine sumRL_le _ fun u hu => real_sub_le_of_le_add ?_
    rw [hg u hu, add_comm]
    exact (hf u hu).2.2
  refine ⟨⟨⟨fun u => ind (memB u S) * f u + pt a u * (𝟙 + -sumL S (fun u => ind (memB u S) * f u)),
      S, fun u hu => by
        show ind (memB u S) * f u + pt a u * _ = 𝟘
        rw [hgn u hu, pt_ne (fun e => hu (by rw [e]; exact ha)), zero_mul, add_zero]⟩,
      fun u => add_nonneg' (hg0 u) (mul_nonneg (pt_nonneg _ _) hD0), ?_⟩, rfl, ?_, ?_⟩
  · rw [total_witness _ hS (fun u hu => by
        show ind (memB u S) * f u + pt a u * _ = 𝟘
        rw [hgn u hu, pt_ne (fun e => hu (by rw [e]; exact ha)), zero_mul, add_zero])]
    show sumL S (fun u => ind (memB u S) * f u + pt a u * (𝟙 + -sumL S (fun u => ind (memB u S) * f u)))
      = 𝟙
    rw [sumL_add, sumL_pt_mem hS ha (fun _ => 𝟙 + -sumL S (fun u => ind (memB u S) * f u)),
      add_left_comm, add_neg_cancel, add_zero]
  · intro u hu
    show ind (memB u S) * f u + pt a u * _ = 𝟘
    rw [hgn u hu, pt_ne (fun e => hu (by rw [e]; exact ha)), zero_mul, add_zero]
  · refine TreeR.le_trans (sumRL_le (g := fun u => (c u + -TreeR.ofQ (ind (memB u S) * f u)) +
        TreeR.ofQ (pt a u * (𝟙 + -sumL S (fun u => ind (memB u S) * f u)))) _ fun u hu => ?_) ?_
    · show absR (c u + -TreeR.ofQ (ind (memB u S) * f u +
          pt a u * (𝟙 + -sumL S (fun u => ind (memB u S) * f u)))) ≤ _
      rw [TreeR.ofQ_add, neg_add, ← add_assoc]
      refine TreeR.le_trans (absR_add_le _ _) (real_le_of_eq ?_)
      rw [absR_of_nonneg (hdiff u hu), absR_neg, absR_ofQ,
        abs_of_zero_le (mul_nonneg (pt_nonneg _ _) hD0)]
    · rw [sumRL_add, ← hD0R, sumRL_ofQ, sumL_pt_mem hS ha, TreeR.ofQ_add]
      exact TreeR.add_le_add hD0le hD0le

/-- **Pointwise approximation estimate** for a rational point supported in depth `≤ N`: the edge
error splits into a coefficient part (through the truncation realization) and the deep flow. -/
theorem approx_pointwise (F : RealFlow b) (N : TreeN) (q : BaryPt b)
    (hvan : ∀ u, ¬ InL u (ballL b N) → q.coef.fn u = 𝟘) (e : Word (Child b)) :
    absR (F.fn e + -TreeR.ofQ (realize q e)) ≤
      sumRL (ballL b N) (fun u => absR (truncCoefR F.fn N u + -TreeR.ofQ (q.coef.fn u)) *
        TreeR.ofQ (ecoord u e)) + TreeR.ofQ (ind (decide (PathLT N (depth e)))) * F.fn e := by
  have hA0 : 𝟘 ≤ sumRL (ballL b N) (fun u => absR (truncCoefR F.fn N u + -TreeR.ofQ (q.coef.fn u)) *
      TreeR.ofQ (ecoord u e)) :=
    sumRL_nonneg _ fun u _ => real_mul_nonneg (absR_nonneg _) (TreeR.ofQ_le_ofQ (flow_ecoord_nonneg u e))
  have hD0 : 𝟘 ≤ TreeR.ofQ (ind (decide (PathLT N (depth e)))) * F.fn e :=
    real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (F.nonneg e)
  have hreal : TreeR.ofQ (realize q e) =
      sumRL (ballL b N) (fun u => TreeR.ofQ (q.coef.fn u) * TreeR.ofQ (ecoord u e)) := by
    rw [realize_witness q (nodup_ballL N) hvan e, ← sumRL_ofQ]
    exact sumRL_congr _ fun u _ => TreeR.ofQ_mul _ _
  cases e with
  | nil =>
    refine TreeR.le_trans (real_le_of_eq ?_) (real_add_nonneg hA0 hD0)
    rw [F.root_zero, realize_root_zero, TreeR.ofQ_zero, neg_zero, add_zero, absR_zero]
  | cons c w =>
    cases TreeN.le_or_lt (depth (c :: w)) N with
    | inl h =>
      have hsh : absR (F.fn (c :: w) + -TreeR.ofQ (realize q (c :: w))) ≤
          sumRL (ballL b N) (fun u => absR (truncCoefR F.fn N u + -TreeR.ofQ (q.coef.fn u)) *
            TreeR.ofQ (ecoord u (c :: w))) := by
        rw [← truncRealize_le F.fn (List.cons_ne_nil c w) h, hreal]
        unfold truncRealize coefRealize
        rw [← sumRL_neg, ← sumRL_add]
        refine TreeR.le_trans (absR_sumRL_le _ _) (real_le_of_eq (sumRL_congr _ fun u _ => ?_))
        rw [← sub_mul, absR_mul_ofQ _ (flow_ecoord_nonneg u _)]
      have h2 := TreeR.add_le_add hsh hD0
      rw [add_zero] at h2
      exact h2
    | inr h =>
      have h0 : realize q (c :: w) = 𝟘 := by
        rw [realize_witness q (nodup_ballL N) hvan]
        exact sumL_eq_zero fun u hu => by
          rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt ((mem_ballL N u).mp hu) h), mul_zero]
      rw [h0, TreeR.ofQ_zero, neg_zero, add_zero, absR_of_nonneg (F.nonneg _),
        decide_eq_true h, ind_true, TreeR.ofQ_one, one_mul]
      have h2 := TreeR.add_le_add hA0 (TreeR.le_refl (F.fn (c :: w)))
      rw [zero_add] at h2
      exact h2

/-- Precision bookkeeping for the approximation. -/
theorem approx_precision (k M n c : TreeN) (hn : PathLE n M) (hc : PathLE c M) :
    natCast (K := QStar) n *
        (natCast c * eps (succ (succ (succ k) + M) + M) +
          natCast c * eps (succ (succ (succ k) + M) + M)) ≤ eps (succ k) := by
  have h1 : natCast (K := QStar) c * eps (succ (succ (succ k) + M) + M) ≤
      eps (succ (succ (succ k) + M)) := by
    rw [← TreeR.twoPow_mul_eps_shift (succ (succ k) + M) M]
    exact mul_le_mul_of_nonneg_right (eps_nonneg _) (TreeR.natCast_le_twoPow_of_le hc)
  have h2 := add_le_add h1 h1
  rw [eps_succ_add] at h2
  have h3 := mul_le_mul (natCast_nonneg n) (TreeR.natCast_le_twoPow_of_le hn)
    (add_nonneg' (mul_nonneg (natCast_nonneg c) (eps_nonneg _))
      (mul_nonneg (natCast_nonneg c) (eps_nonneg _))) h2
  rw [TreeR.twoPow_mul_eps_shift (succ k) M] at h3
  exact le_trans h3 (eps_succ_le (succ k))

/-- **Rational approximation of a real flow at one precision**: if the shells beyond depth `N` carry
mass at most `eps (k+1)`, some rational barycentric point approximates every finite duplicate-free
family of edge coordinates of `F` within `eps k` (uniformly in the family). -/
theorem realFlow_rat_approx (F : RealFlow b) {N k : TreeN}
    (hN : ∀ j, realShell F.fn N j ≤ TreeR.ofQ (eps (succ k))) :
    ∃ q : BaryPt b, ∀ L : List (Word (Child b)), NodupL L →
      sumRL L (fun e => absR (F.fn e + -TreeR.ofQ (realize q e))) ≤ TreeR.ofQ (eps k) := by
  obtain ⟨q, _, hvan, herr⟩ := exists_rat_simplex_approx (nodup_ballL N)
    ((mem_ballL N []).mpr (TreeN.zero_le N)) (truncCoefR_nonneg F N) (truncCoefR_total F.fn N)
    (succ (succ (succ k) + (countL (ballL b N) + N)) + (countL (ballL b N) + N))
  refine ⟨q, fun L hL => ?_⟩
  have hsumA : sumRL L (fun e => sumRL (ballL b N) (fun u =>
      absR (truncCoefR F.fn N u + -TreeR.ofQ (q.coef.fn u)) * TreeR.ofQ (ecoord u e))) ≤
      TreeR.ofQ (natCast N) *
        sumRL (ballL b N) (fun u => absR (truncCoefR F.fn N u + -TreeR.ofQ (q.coef.fn u))) := by
    rw [sumRL_swap, ← sumRL_mul_left]
    refine sumRL_le _ fun u hu => ?_
    rw [sumRL_mul_left, mul_comm (TreeR.ofQ (natCast N))]
    refine TreeR.mul_le_mul_of_nonneg_left (absR_nonneg _)
      (TreeR.le_trans (sumRL_ecoord_le u hL) (TreeR.ofQ_le_ofQ ?_))
    rw [depthQ_eq_natCast]
    exact natCast_le ((mem_ballL N u).mp hu)
  have hE := TreeR.le_trans hsumA (TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (natCast_nonneg N)) herr)
  rw [← TreeR.ofQ_mul] at hE
  have hA := TreeR.le_trans hE (TreeR.ofQ_le_ofQ (approx_precision k (countL (ballL b N) + N) N
    (countL (ballL b N)) (TreeN.le_add_left _ _) (TreeN.le_add_right _ _)))
  have hD := TreeR.le_trans (sumRL_deep_le F N hL) (hN (maxDepth L))
  refine TreeR.le_trans (sumRL_le _ fun e _ => approx_pointwise F N q hvan e) ?_
  rw [sumRL_add, ← eps_succ_add k, TreeR.ofQ_add]
  exact TreeR.add_le_add hA hD

/-- **Rational density for tail-controlled real flows** (S3 for flows): under the propositional tail
condition, for every precision `k` there exists a rational barycentric point approximating `F`
uniformly on all finite duplicate-free edge families within `eps k`.  This is a `∀ k, ∃ q`
statement; no function `k ↦ q` is constructed. -/
theorem realFlow_rat_dense (F : RealFlow b) (hT : RealTailCond F.fn) (k : TreeN) :
    ∃ q : BaryPt b, ∀ L : List (Word (Child b)), NodupL L →
      sumRL L (fun e => absR (F.fn e + -TreeR.ofQ (realize q e))) ≤ TreeR.ofQ (eps k) := by
  obtain ⟨N, hN⟩ := hT (succ k)
  exact realFlow_rat_approx F (fun j => (hN N j (TreeN.le_refl N)).2)

/-! ## §7. Real coefficient flows (finite real barycentric data) -/

theorem ind_memB_mul {S : List (Word (Child b))} {c : Word (Child b) → TreeR QStar}
    (hvan : ∀ v, ¬ InL v S → c v = 𝟘) (v : Word (Child b)) :
    TreeR.ofQ (ind (memB v S)) * c v = c v := by
  cases e : memB v S with
  | true => rw [ind_true, TreeR.ofQ_one, one_mul]
  | false => rw [ind_false, TreeR.ofQ_zero, zero_mul, hvan v ((memB_false_iff v S).mp e)]

/-- From `X = A + Y` with `0 ≤ A` conclude `Y ≤ X`. -/
theorem real_le_of_eq_add {X A Y : TreeR QStar} (hA : 𝟘 ≤ A) (h : X = A + Y) : Y ≤ X := by
  rw [h]
  have h1 := TreeR.add_le_add_right Y hA
  rw [zero_add] at h1
  exact h1

/-- **The real flow of finitely listed real barycentric coefficients** (nonnegative, vanishing off a
duplicate-free list `S`, total `1`). -/
def coefFlow {S : List (Word (Child b))} (hS : NodupL S) (c : Word (Child b) → TreeR QStar)
    (hc : ∀ v, 𝟘 ≤ c v) (htot : sumRL S c = 𝟙) : RealFlow b where
  fn := coefRealize S c
  root_zero := coefRealize_root S c
  nonneg := coefRealize_nonneg S hc
  root_out := real_le_of_eq_add (real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (hc _))
    (htot ▸ coefRealize_root_flow hS c)
  flow_le := fun _ hv => real_le_of_eq_add (real_mul_nonneg (TreeR.ofQ_le_ofQ (ind_nonneg _)) (hc _))
    (coefRealize_flow hS c hv)

/-- **The reconstructed weights of a coefficient flow are the coefficients.** -/
theorem weightR_coefRealize {S : List (Word (Child b))} (hS : NodupL S) {c : Word (Child b) → TreeR QStar}
    (hvan : ∀ v, ¬ InL v S → c v = 𝟘) (htot : sumRL S c = 𝟙) :
    (v : Word (Child b)) → weightR (coefRealize S c) v = c v
  | [] => by
    show 𝟙 + -childR (coefRealize S c) [] = c []
    rw [← htot, coefRealize_root_flow hS c, ind_memB_mul hvan, add_sub_cancel_right]
  | d :: w => by
    show coefRealize S c (d :: w) + -childR (coefRealize S c) (d :: w) = c (d :: w)
    rw [coefRealize_flow hS c (List.cons_ne_nil d w), ind_memB_mul hvan, add_sub_cancel_right]

/-- **Coefficient flows have a tracked tail cutoff** (the maximal listed depth). -/
theorem coefRealize_tailMod (S : List (Word (Child b))) (c : Word (Child b) → TreeR QStar) :
    RealTailMod (coefRealize S c) (fun _ => maxDepth S) := fun k M j hM => by
  have h0 : realShell (coefRealize S c) M j = 𝟘 := sumRL_eq_zero _ fun e he =>
    coefRealize_deep S c (TreeN.lt_of_le_of_lt hM ((mem_shellL M j).mp he).1)
  rw [h0]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

/-- **Truncations of a coefficient flow stabilize**: beyond the maximal listed depth they return the
original coefficients. -/
theorem truncCoefR_coefRealize {S : List (Word (Child b))} (hS : NodupL S)
    {c : Word (Child b) → TreeR QStar} (hvan : ∀ v, ¬ InL v S → c v = 𝟘) (htot : sumRL S c = 𝟙)
    {N : TreeN} (hN : PathLE (maxDepth S) N) (v : Word (Child b)) :
    truncCoefR (coefRealize S c) N v = c v := by
  cases TreeN.le_or_lt (depth v) N with
  | inl h =>
    cases TreeN.eq_or_lt_of_le h with
    | inr hlt => rw [truncCoefR_lt _ hlt, weightR_coefRealize hS hvan htot]
    | inl heq =>
      rw [truncCoefR_eq _ heq, weightR_coefRealize hS hvan htot]
      have h0 : childR (coefRealize S c) v = 𝟘 := sumRL_eq_zero _ fun d _ =>
        coefRealize_deep S c (by rw [depth_cons, heq]; exact TreeN.lt_succ_of_le hN)
      rw [h0, add_zero]
  | inr h =>
    rw [truncCoefR_gt _ h]
    exact (hvan v fun hv => TreeN.not_lt_of_le
      (TreeN.le_trans (depth_le_maxDepth S v hv) hN) h).symm

/-! ## Task 32D §D.1. The explicit rational simplex point from supplied lower approximants -/

/-- Explicit lower approximants `f` of real coefficients `c` on a list `S` at precision `d`
(a proposition about supplied data). -/
def LowerApprox (S : List (Word (Child b))) (c : Word (Child b) → TreeR QStar)
    (f : Word (Child b) → QStar) (d : TreeN) : Prop :=
  ∀ u, InL u S → 𝟘 ≤ f u ∧ TreeR.ofQ (f u) ≤ c u ∧ c u ≤ TreeR.ofQ (f u) + TreeR.ofQ (eps d)

/-- The rational mass not covered by the lower approximants (assigned to the base vertex). -/
def lowDeficit (S : List (Word (Child b))) (f : Word (Child b) → QStar) : QStar :=
  𝟙 + -sumL S (fun u => ind (memB u S) * f u)

/-- The coefficient function of the explicit simplex point. -/
def ratSimplexFn (S : List (Word (Child b))) (a : Word (Child b)) (f : Word (Child b) → QStar)
    (u : Word (Child b)) : QStar :=
  ind (memB u S) * f u + pt a u * lowDeficit S f

theorem ratSimplexFn_vanish {S : List (Word (Child b))} {a : Word (Child b)} (ha : InL a S)
    (f : Word (Child b) → QStar) (u : Word (Child b)) (hu : ¬ InL u S) : ratSimplexFn S a f u = 𝟘 := by
  unfold ratSimplexFn
  rw [memB_false hu, ind_false, zero_mul, pt_ne (fun e => hu (by rw [e]; exact ha)), zero_mul,
    add_zero]

theorem lowDeficit_real {S : List (Word (Child b))} {c : Word (Child b) → TreeR QStar}
    (htot : sumRL S c = 𝟙) (f : Word (Child b) → QStar) :
    TreeR.ofQ (lowDeficit S f) = sumRL S (fun u => c u + -TreeR.ofQ (ind (memB u S) * f u)) := by
  unfold lowDeficit
  rw [sumRL_add, sumRL_neg, htot, sumRL_ofQ, TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_one]

theorem lowDiff_nonneg {S : List (Word (Child b))} {c : Word (Child b) → TreeR QStar}
    {f : Word (Child b) → QStar} {d : TreeN} (hf : LowerApprox S c f d) {u : Word (Child b)}
    (hu : InL u S) : 𝟘 ≤ c u + -TreeR.ofQ (ind (memB u S) * f u) :=
  real_sub_nonneg (by rw [memB_true hu, ind_true, one_mul]; exact (hf u hu).2.1)

/-- **Normalization**: the deficit of lower approximants of a total-one family is nonnegative. -/
theorem lowDeficit_nonneg {S : List (Word (Child b))} {c : Word (Child b) → TreeR QStar}
    (htot : sumRL S c = 𝟙) {f : Word (Child b) → QStar} {d : TreeN} (hf : LowerApprox S c f d) :
    𝟘 ≤ lowDeficit S f :=
  TreeR.le_of_ofQ_le (by
    rw [TreeR.ofQ_zero, lowDeficit_real htot]
    exact sumRL_nonneg _ fun u hu => lowDiff_nonneg hf hu)

/-- The deficit is at most `|S| · eps d`. -/
theorem lowDeficit_le {S : List (Word (Child b))} {c : Word (Child b) → TreeR QStar}
    (htot : sumRL S c = 𝟙) {f : Word (Child b) → QStar} {d : TreeN} (hf : LowerApprox S c f d) :
    TreeR.ofQ (lowDeficit S f) ≤ TreeR.ofQ (natCast (countL S) * eps d) := by
  have hcount : sumL S (fun _ => eps (K := QStar) d) = natCast (countL S) * eps d := by
    rw [← sumL_one_count, ← sumL_mul_right]
    exact sumL_congr fun _ _ => (one_mul _).symm
  rw [lowDeficit_real htot, ← hcount, ← sumRL_ofQ]
  refine sumRL_le _ fun u hu => real_sub_le_of_le_add ?_
  rw [memB_true hu, ind_true, one_mul, add_comm]
  exact (hf u hu).2.2

theorem ratSimplexFn_nonneg {S : List (Word (Child b))} (a : Word (Child b))
    {f : Word (Child b) → QStar} (hf0 : ∀ u, InL u S → 𝟘 ≤ f u) (hD0 : 𝟘 ≤ lowDeficit S f)
    (u : Word (Child b)) : 𝟘 ≤ ratSimplexFn S a f u := by
  refine add_nonneg' ?_ (mul_nonneg (pt_nonneg _ _) hD0)
  cases e : memB u S with
  | true => rw [ind_true, one_mul]; exact hf0 u ((memB_iff u S).mp e)
  | false => rw [ind_false, zero_mul]; exact TOField.le_refl _

theorem ratSimplexFn_total {S : List (Word (Child b))} (hS : NodupL S) {a : Word (Child b)}
    (ha : InL a S) (f : Word (Child b) → QStar) : sumL S (ratSimplexFn S a f) = 𝟙 := by
  unfold ratSimplexFn
  rw [sumL_add, sumL_pt_mem hS ha (fun _ => lowDeficit S f)]
  unfold lowDeficit
  rw [add_left_comm, add_neg_cancel, add_zero]

/-- **The explicit rational simplex point** of supplied lower approximants: coefficients `f` on
`S`, the remaining rational mass on `a ∈ S`.  A definition (data), not an existence statement. -/
def ratSimplexPt {S : List (Word (Child b))} (hS : NodupL S) {a : Word (Child b)} (ha : InL a S)
    (f : Word (Child b) → QStar) (hf0 : ∀ u, InL u S → 𝟘 ≤ f u) (hD0 : 𝟘 ≤ lowDeficit S f) :
    BaryPt b where
  coef := ⟨ratSimplexFn S a f, S, ratSimplexFn_vanish ha f⟩
  nonneg := ratSimplexFn_nonneg a hf0 hD0
  total_one := by
    rw [total_witness _ hS (ratSimplexFn_vanish ha f)]
    exact ratSimplexFn_total hS ha f

/-- **Coefficient `L¹` error** of the explicit simplex point: at most `2 · |S| · eps d`. -/
theorem ratSimplexPt_err {S : List (Word (Child b))} (hS : NodupL S) {a : Word (Child b)}
    (ha : InL a S) {c : Word (Child b) → TreeR QStar} (htot : sumRL S c = 𝟙)
    {f : Word (Child b) → QStar} {d : TreeN} (hf : LowerApprox S c f d)
    (hf0 : ∀ u, InL u S → 𝟘 ≤ f u) (hD0 : 𝟘 ≤ lowDeficit S f) :
    sumRL S (fun v => absR (c v + -TreeR.ofQ ((ratSimplexPt hS ha f hf0 hD0).coef.fn v))) ≤
      TreeR.ofQ (natCast (countL S) * eps d + natCast (countL S) * eps d) := by
  refine TreeR.le_trans (sumRL_le (g := fun u => (c u + -TreeR.ofQ (ind (memB u S) * f u)) +
      TreeR.ofQ (pt a u * lowDeficit S f)) _ fun u hu => ?_) ?_
  · show absR (c u + -TreeR.ofQ (ind (memB u S) * f u + pt a u * lowDeficit S f)) ≤ _
    rw [TreeR.ofQ_add, neg_add, ← add_assoc]
    refine TreeR.le_trans (absR_add_le _ _) (real_le_of_eq ?_)
    rw [absR_of_nonneg (lowDiff_nonneg hf hu), absR_neg, absR_ofQ,
      abs_of_zero_le (mul_nonneg (pt_nonneg _ _) hD0)]
  · rw [sumRL_add, ← lowDeficit_real htot, sumRL_ofQ, sumL_pt_mem hS ha, TreeR.ofQ_add]
    exact TreeR.add_le_add (lowDeficit_le htot hf) (lowDeficit_le htot hf)

/-! ## Task 32D §D.2. Explicit rational lower approximants from Cauchy representatives -/

/-- The explicit rational value of a representative at precision `k`: its term at its own modulus. -/
def ratVal (c : CSeq QStar) (k : TreeN) : QStar := c.seq (c.mod k)

theorem ratVal_close (c : CSeq QStar) (k : TreeN) :
    TreeR.ofQ (ratVal c k) ≤ TreeR.mkR c + TreeR.ofQ (eps k) ∧
      TreeR.mkR c ≤ TreeR.ofQ (ratVal c k) + TreeR.ofQ (eps k) :=
  TreeR.mkR_close_seq c (TreeN.le_refl _)

/-- **Explicit lower approximant** at precision `k`: `max(0, ratVal c (k+1) − eps (k+1))`,
computed with the order decision procedure of `QStar`. -/
def lowQ (c : CSeq QStar) (k : TreeN) : QStar :=
  if 𝟘 ≤ ratVal c (succ k) + -eps (succ k) then ratVal c (succ k) + -eps (succ k) else 𝟘

theorem lowQ_spec (c : CSeq QStar) (hc : 𝟘 ≤ TreeR.mkR c) (k : TreeN) :
    𝟘 ≤ lowQ c k ∧ TreeR.ofQ (lowQ c k) ≤ TreeR.mkR c ∧
      TreeR.mkR c ≤ TreeR.ofQ (lowQ c k) + TreeR.ofQ (eps k) := by
  have hq := ratVal_close c (succ k)
  have hlow : TreeR.ofQ (ratVal c (succ k) + -eps (succ k)) ≤ TreeR.mkR c := by
    rw [TreeR.ofQ_add, TreeR.ofQ_neg]
    exact real_sub_le_of_le_add hq.1
  have hup : TreeR.mkR c ≤ TreeR.ofQ (ratVal c (succ k) + -eps (succ k)) + TreeR.ofQ (eps k) := by
    rw [← TreeR.ofQ_add, add_assoc, ← eps_succ_add k, ← add_assoc (-eps (succ k)), neg_add_cancel,
      zero_add, TreeR.ofQ_add]
    exact hq.2
  unfold lowQ
  by_cases h0 : 𝟘 ≤ ratVal c (succ k) + -eps (succ k)
  · rw [ite_eq_left h0]
    exact ⟨h0, hlow, hup⟩
  · rw [ite_eq_right h0]
    refine ⟨TOField.le_refl _, hc, TreeR.le_trans hup ?_⟩
    have h1 : ratVal c (succ k) + -eps (succ k) ≤ 𝟘 := by
      cases TOField.le_total 𝟘 (ratVal c (succ k) + -eps (succ k)) with
      | inl h => exact absurd h h0
      | inr h => exact h
    exact TreeR.add_le_add_right _ (TreeR.ofQ_le_ofQ h1)

/-! ## Task 32D §D.3. Representatives of the truncation coefficients -/

/-- **Explicit real-flow representation data**: a Cauchy representative (explicit modulus) of every
edge coordinate, with proofs identifying it with the given `TreeR` class.  This is supplied data; it
is not extracted from the quotient classes. -/
structure RealFlowRep (F : RealFlow b) where
  rep : Word (Child b) → CSeq QStar
  rep_eq : ∀ e, TreeR.mkR (rep e) = F.fn e

/-- Finite sums of representatives. -/
def repSumSeq {α : Type} : List α → (α → CSeq QStar) → CSeq QStar
  | [], _ => constSeq 𝟘
  | x :: l, g => addSeq (g x) (repSumSeq l g)

theorem mkR_repSumSeq {α : Type} (g : α → CSeq QStar) : (l : List α) →
    TreeR.mkR (repSumSeq l g) = sumRL l (fun x => TreeR.mkR (g x))
  | [] => rfl
  | x :: l => by
    show TreeR.mkR (addSeq (g x) (repSumSeq l g)) = TreeR.mkR (g x) + sumRL l (fun x => TreeR.mkR (g x))
    rw [← mkR_repSumSeq g l]
    rfl

/-- Representative of the outgoing flow `childR F v`. -/
def childSeq (r : Word (Child b) → CSeq QStar) (v : Word (Child b)) : CSeq QStar :=
  repSumSeq (Child.enum b) (fun c => r (c :: v))

/-- Representative of the reconstructed weight `weightR F v`. -/
def weightSeq (r : Word (Child b) → CSeq QStar) : Word (Child b) → CSeq QStar
  | [] => addSeq (constSeq 𝟙) (negSeq (childSeq r []))
  | c :: v => addSeq (r (c :: v)) (negSeq (childSeq r (c :: v)))

/-- Representative of the truncation coefficient `truncCoefR F N v`. -/
def truncCoefSeq (r : Word (Child b) → CSeq QStar) (N : TreeN) (v : Word (Child b)) : CSeq QStar :=
  addSeq (mulSeq (constSeq (ind (decide (PathLE (depth v) N)))) (weightSeq r v))
    (mulSeq (constSeq (ind (decide (depth v = N)))) (childSeq r v))

theorem mkR_childSeq {F : RealFlow b} (R : RealFlowRep F) (v : Word (Child b)) :
    TreeR.mkR (childSeq R.rep v) = childR F.fn v := by
  unfold childSeq childR
  rw [mkR_repSumSeq]
  exact sumRL_congr _ fun c _ => R.rep_eq _

theorem mkR_weightSeq {F : RealFlow b} (R : RealFlowRep F) :
    (v : Word (Child b)) → TreeR.mkR (weightSeq R.rep v) = weightR F.fn v
  | [] => by
    show TreeR.mkR (constSeq 𝟙) + -TreeR.mkR (childSeq R.rep []) = 𝟙 + -childR F.fn []
    rw [mkR_childSeq R]
    rfl
  | c :: v => by
    show TreeR.mkR (R.rep (c :: v)) + -TreeR.mkR (childSeq R.rep (c :: v)) =
      F.fn (c :: v) + -childR F.fn (c :: v)
    rw [mkR_childSeq R, R.rep_eq]

theorem mkR_truncCoefSeq {F : RealFlow b} (R : RealFlowRep F) (N : TreeN) (v : Word (Child b)) :
    TreeR.mkR (truncCoefSeq R.rep N v) = truncCoefR F.fn N v := by
  show TreeR.ofQ _ * TreeR.mkR (weightSeq R.rep v) + TreeR.ofQ _ * TreeR.mkR (childSeq R.rep v) = _
  rw [mkR_weightSeq R, mkR_childSeq R]
  rfl

/-! ## Task 32D §D.4. The explicit approximation at one precision -/

/-- The precision index used for the coefficients at truncation depth `N` and target precision `k`. -/
def coefPrec (b : TreeN) (N k : TreeN) : TreeN :=
  succ (succ (succ k) + (countL (ballL b N) + N)) + (countL (ballL b N) + N)

/-- **Explicit lower approximants of the truncation coefficients.** -/
def truncLow {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) (v : Word (Child b)) : QStar :=
  lowQ (truncCoefSeq R.rep N v) (coefPrec b N k)

theorem truncLow_spec {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) :
    LowerApprox (ballL b N) (truncCoefR F.fn N) (truncLow R N k) (coefPrec b N k) := fun v _ => by
  have h := lowQ_spec (truncCoefSeq R.rep N v)
    (by rw [mkR_truncCoefSeq R]; exact truncCoefR_nonneg F N v) (coefPrec b N k)
  rw [mkR_truncCoefSeq R] at h
  exact h

theorem truncLow_nonneg {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) (v : Word (Child b)) :
    𝟘 ≤ truncLow R N k v :=
  (lowQ_spec (truncCoefSeq R.rep N v)
    (by rw [mkR_truncCoefSeq R]; exact truncCoefR_nonneg F N v) (coefPrec b N k)).1

theorem root_mem_ballL (N : TreeN) : InL ([] : Word (Child b)) (ballL b N) :=
  (mem_ballL N []).mpr (TreeN.zero_le N)

/-- **The explicit rational approximation** of a represented real flow at truncation depth `N` and
precision `k`: the explicit simplex point of the lower approximants of the depth-`N` truncation
coefficients, with the remaining rational mass on the root. -/
def repApproxPt {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) : BaryPt b :=
  ratSimplexPt (nodup_ballL N) (root_mem_ballL N) (truncLow R N k)
    (fun v _ => truncLow_nonneg R N k v)
    (lowDeficit_nonneg (truncCoefR_total F.fn N) (truncLow_spec R N k))

/-- Its coefficients vanish beyond depth `N`. -/
theorem repApproxPt_vanish {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) (u : Word (Child b))
    (hu : ¬ InL u (ballL b N)) : (repApproxPt R N k).coef.fn u = 𝟘 :=
  ratSimplexFn_vanish (root_mem_ballL N) _ u hu

/-- Its coefficient `L¹` error against the real truncation coefficients. -/
theorem repApproxPt_coef_err {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) :
    sumRL (ballL b N) (fun v => absR (truncCoefR F.fn N v + -TreeR.ofQ ((repApproxPt R N k).coef.fn v))) ≤
      TreeR.ofQ (natCast (countL (ballL b N)) * eps (coefPrec b N k) +
        natCast (countL (ballL b N)) * eps (coefPrec b N k)) :=
  ratSimplexPt_err _ _ (truncCoefR_total F.fn N) (truncLow_spec R N k) _ _

/-- **Uniform global `L¹` estimate at one precision**: if the shells beyond depth `N` carry mass at
most `eps (k+1)`, the explicit point approximates every finite duplicate-free family of edge
coordinates within `eps k`. -/
theorem repApproxPt_err {F : RealFlow b} (R : RealFlowRep F) {N k : TreeN}
    (hN : ∀ j, realShell F.fn N j ≤ TreeR.ofQ (eps (succ k))) (L : List (Word (Child b)))
    (hL : NodupL L) :
    sumRL L (fun e => absR (F.fn e + -TreeR.ofQ (realize (repApproxPt R N k) e))) ≤
      TreeR.ofQ (eps k) := by
  have hsumA : sumRL L (fun e => sumRL (ballL b N) (fun u =>
      absR (truncCoefR F.fn N u + -TreeR.ofQ ((repApproxPt R N k).coef.fn u)) * TreeR.ofQ (ecoord u e))) ≤
      TreeR.ofQ (natCast N) *
        sumRL (ballL b N) (fun u => absR (truncCoefR F.fn N u + -TreeR.ofQ ((repApproxPt R N k).coef.fn u))) := by
    rw [sumRL_swap, ← sumRL_mul_left]
    refine sumRL_le _ fun u hu => ?_
    rw [sumRL_mul_left, mul_comm (TreeR.ofQ (natCast N))]
    refine TreeR.mul_le_mul_of_nonneg_left (absR_nonneg _)
      (TreeR.le_trans (sumRL_ecoord_le u hL) (TreeR.ofQ_le_ofQ ?_))
    rw [depthQ_eq_natCast]
    exact natCast_le ((mem_ballL N u).mp hu)
  have hE := TreeR.le_trans hsumA (TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (natCast_nonneg N)) (repApproxPt_coef_err R N k))
  rw [← TreeR.ofQ_mul] at hE
  have hA := TreeR.le_trans hE (TreeR.ofQ_le_ofQ (approx_precision k (countL (ballL b N) + N) N
    (countL (ballL b N)) (TreeN.le_add_left _ _) (TreeN.le_add_right _ _)))
  have hD := TreeR.le_trans (sumRL_deep_le F N hL) (hN (maxDepth L))
  refine TreeR.le_trans (sumRL_le _ fun e _ => approx_pointwise F N _ (repApproxPt_vanish R N k) e) ?_
  rw [sumRL_add, ← eps_succ_add k, TreeR.ofQ_add]
  exact TreeR.add_le_add hA hD

/-! ## Task 32D §D.5. The explicit approximation sequence -/

/-- **The explicit approximation sequence** of a represented real flow with a supplied tail
modulus `μ`: at precision `k`, truncate at depth `μ (k+1)`. -/
def repApproxSeq {F : RealFlow b} (R : RealFlowRep F) (μ : TreeN → TreeN) (k : TreeN) : BaryPt b :=
  repApproxPt R (μ (succ k)) k

/-- **S4 (rational form). Explicit uniform approximation**: with a supplied tail modulus, the explicit
sequence approximates `F` within `eps k` uniformly on all finite duplicate-free edge families. -/
theorem repApproxSeq_err {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (k : TreeN) (L : List (Word (Child b))) (hL : NodupL L) :
    sumRL L (fun e => absR (F.fn e + -TreeR.ofQ (realize (repApproxSeq R μ k) e))) ≤
      TreeR.ofQ (eps k) :=
  repApproxPt_err R (fun j => hμ (succ k) (μ (succ k)) j (TreeN.le_refl _)) L hL

/-- Total mass one of the explicit approximations (over the explicit support `ballL b N`). -/
theorem repApproxPt_total {F : RealFlow b} (R : RealFlowRep F) (N k : TreeN) :
    sumL (ballL b N) (repApproxPt R N k).coef.fn = 𝟙 :=
  ratSimplexFn_total (nodup_ballL N) (root_mem_ballL N) _

/-! ## Task 32E §E.1. The independent summable-flow carrier -/

/-- **Summable real edge flows**: an independent real flow `F : RealFlow b` (zero root coordinate,
nonnegative edge values, summed outgoing-flow inequalities, root normalization bound) together with
the propositional vanishing of its global edge-mass tails `RealTailCond F.fn`.  No completion point
and no choice principle enter the definition. -/
abbrev SummableRealFlow (b : TreeN) : Type := {F : RealFlow b // RealTailCond F.fn}

/-- Bijectivity of a map, as a proposition (injective and surjective); no inverse function is part of
the statement. -/
def BijectiveMap {α β : Type} (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f

/-- Real flows are determined by their edge-coordinate function (the other fields are proofs). -/
theorem realFlow_ext {F G : RealFlow b} (h : F.fn = G.fn) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Summable real flows are determined by their edge-coordinate function. -/
theorem summableRealFlow_ext {F G : SummableRealFlow b} (h : F.val.fn = G.val.fn) : F = G :=
  Subtype.ext (realFlow_ext h)

/-! ## Task 32E §E.2. Finite flow distances -/

/-- **The finite `L¹` partial distance** `Σ_{1 ≤ depth e ≤ N} |F e − G e|` of two arbitrary real
edge-coordinate functions, over the existing finite shell enumeration `shellL b 0 N`. -/
def FlowDistN (F G : Word (Child b) → TreeR QStar) (N : TreeN) : TreeR QStar :=
  sumRL (shellL b TreeN.zero N) (fun e => absR (F e + -G e))

/-- **D1. Nonnegativity.** -/
theorem flowDistN_nonneg (F G : Word (Child b) → TreeR QStar) (N : TreeN) : 𝟘 ≤ FlowDistN F G N :=
  sumRL_nonneg _ fun _ _ => absR_nonneg _

/-- **D2. Symmetry.** -/
theorem flowDistN_symm (F G : Word (Child b) → TreeR QStar) (N : TreeN) :
    FlowDistN F G N = FlowDistN G F N :=
  sumRL_congr _ fun e _ => absR_sub_comm (F e) (G e)

/-- **D3. Vanishing on the diagonal.** -/
theorem flowDistN_self (F : Word (Child b) → TreeR QStar) (N : TreeN) : FlowDistN F F N = 𝟘 :=
  sumRL_eq_zero _ fun _ _ => by rw [add_neg_cancel, absR_zero]

/-- **D4. Finite triangle inequality.** -/
theorem flowDistN_triangle (F G H : Word (Child b) → TreeR QStar) (N : TreeN) :
    FlowDistN F H N ≤ FlowDistN F G N + FlowDistN G H N := by
  unfold FlowDistN
  rw [← sumRL_add]
  exact sumRL_le _ fun e _ => absR_sub_triangle (F e) (G e) (H e)

/-- The finite shells `1..N` increase with `N`. -/
theorem shellL_zero_mono {N M : TreeN} (h : PathLE N M) {e : Word (Child b)}
    (he : InL e (shellL b TreeN.zero N)) : InL e (shellL b TreeN.zero M) := by
  obtain ⟨h1, h2⟩ := (mem_shellL TreeN.zero N).mp he
  rw [TreeN.add_zero] at h2
  refine (mem_shellL TreeN.zero M).mpr ⟨h1, ?_⟩
  rw [TreeN.add_zero]
  exact TreeN.le_trans h2 h

/-- **D5. Monotonicity in the depth `N`.** -/
theorem flowDistN_mono (F G : Word (Child b) → TreeR QStar) {N M : TreeN} (h : PathLE N M) :
    FlowDistN F G N ≤ FlowDistN F G M :=
  sumRL_le_of_subset (nodup_shellL TreeN.zero N) (nodup_shellL TreeN.zero M)
    (fun _ he => shellL_zero_mono h he) fun _ _ => absR_nonneg _

/-! ## Task 32E §E.3. Dyadic finite-sum limits and the intrinsic `L¹` distance relation -/

/-- **Dyadic upper limit of a sequence of reals** (a proposition, no supremum operator): every term
is bounded by `r`, and `r` is approximated from below by some term within every dyadic precision. -/
def DyadicSupLimit (s : TreeN → TreeR QStar) (r : TreeR QStar) : Prop :=
  (∀ N, s N ≤ r) ∧ ∀ k, ∃ N, r ≤ s N + TreeR.ofQ (eps k)

/-- Upper estimate between two dyadic upper limits of the same sequence. -/
theorem dyadicSupLimit_le {s : TreeN → TreeR QStar} {r t : TreeR QStar} (hr : DyadicSupLimit s r)
    (ht : DyadicSupLimit s t) : r ≤ t :=
  TreeR.le_of_forall_le_add_eps fun k => by
    obtain ⟨N, hN⟩ := hr.2 k
    exact TreeR.le_trans hN (TreeR.add_le_add_right _ (ht.1 N))

/-- **S2. Uniqueness of dyadic finite-sum limits.** -/
theorem dyadicSupLimit_unique {s : TreeN → TreeR QStar} {r t : TreeR QStar} (hr : DyadicSupLimit s r)
    (ht : DyadicSupLimit s t) : r = t :=
  TreeR.le_antisymm (dyadicSupLimit_le hr ht) (dyadicSupLimit_le ht hr)

/-- **The intrinsic `L¹` distance relation** between two arbitrary real edge-coordinate functions:
every finite partial distance is at most `r`, and `r` is approximated by finite partial distances
within every dyadic precision `eps k`.  Independent of the completion and of `completedDist`. -/
def FlowL1Distance (F G : Word (Child b) → TreeR QStar) (r : TreeR QStar) : Prop :=
  (∀ N, FlowDistN F G N ≤ r) ∧ ∀ k, ∃ N, r ≤ FlowDistN F G N + TreeR.ofQ (eps k)

/-- The `L¹` relation is the dyadic upper limit of the finite partial distances. -/
theorem flowL1Distance_iff_dyadic (F G : Word (Child b) → TreeR QStar) (r : TreeR QStar) :
    FlowL1Distance F G r ↔ DyadicSupLimit (FlowDistN F G) r := Iff.rfl

/-- `r ≤ s + eps k` for every precision, from two `L¹` distances of the same pair. -/
theorem flowL1Distance_le_add_eps {F G : Word (Child b) → TreeR QStar} {r s : TreeR QStar}
    (hr : FlowL1Distance F G r) (hs : FlowL1Distance F G s) (k : TreeN) :
    r ≤ s + TreeR.ofQ (eps k) := by
  obtain ⟨N, hN⟩ := hr.2 k
  exact TreeR.le_trans hN (TreeR.add_le_add_right _ (hs.1 N))

/-- **M6. Uniqueness of the intrinsic `L¹` distance** (arbitrary real coordinate functions). -/
theorem flowL1Distance_unique {F G : Word (Child b) → TreeR QStar} {r s : TreeR QStar}
    (hr : FlowL1Distance F G r) (hs : FlowL1Distance F G s) : r = s :=
  dyadicSupLimit_unique hr hs

/-- An `L¹` distance is nonnegative. -/
theorem flowL1Distance_nonneg {F G : Word (Child b) → TreeR QStar} {r : TreeR QStar}
    (hr : FlowL1Distance F G r) : 𝟘 ≤ r :=
  TreeR.le_trans (flowDistN_nonneg F G TreeN.zero) (hr.1 TreeN.zero)

/-- The `L¹` relation is symmetric. -/
theorem flowL1Distance_symm {F G : Word (Child b) → TreeR QStar} {r : TreeR QStar}
    (hr : FlowL1Distance F G r) : FlowL1Distance G F r :=
  ⟨fun N => by rw [flowDistN_symm]; exact hr.1 N,
    fun k => by
      obtain ⟨N, hN⟩ := hr.2 k
      exact ⟨N, by rw [flowDistN_symm]; exact hN⟩⟩

/-- The diagonal: every coordinate function is at `L¹` distance `0` from itself. -/
theorem flowL1Distance_self (F : Word (Child b) → TreeR QStar) : FlowL1Distance F F 𝟘 :=
  ⟨fun N => by rw [flowDistN_self]; exact TreeR.le_refl _,
    fun k => ⟨TreeN.zero, by
      rw [flowDistN_self, zero_add]
      exact TreeR.ofQ_le_ofQ (eps_nonneg k)⟩⟩

/-- Triangle inequality for the `L¹` relation. -/
theorem flowL1Distance_triangle {F G H : Word (Child b) → TreeR QStar} {r s t : TreeR QStar}
    (hr : FlowL1Distance F H r) (hs : FlowL1Distance F G s) (ht : FlowL1Distance G H t) :
    r ≤ s + t :=
  TreeR.le_of_forall_le_add_eps fun k => by
    obtain ⟨N, hN⟩ := hr.2 k
    exact TreeR.le_trans hN (TreeR.add_le_add_right _
      (TreeR.le_trans (flowDistN_triangle F G H N) (TreeR.add_le_add (hs.1 N) (ht.1 N))))

/-- One nonroot edge term is at most the finite partial distance at its own depth. -/
theorem absR_le_flowDistN (F G : Word (Child b) → TreeR QStar) (c : Child b) (w : Word (Child b)) :
    absR (F (c :: w) + -G (c :: w)) ≤ FlowDistN F G (depth (c :: w)) := by
  have hm : InL (c :: w) (shellL b TreeN.zero (depth (c :: w))) :=
    (mem_shellL TreeN.zero _).mpr ⟨TreeN.zero_lt_succ (depth w), by
      rw [TreeN.add_zero]
      exact TreeN.le_refl _⟩
  have h2 := sumRL_le_of_subset (f := fun e => absR (F e + -G e)) (l := [c :: w])
    ⟨fun hh => hh.elim, trivial⟩ (nodup_shellL TreeN.zero (depth (c :: w)))
    (fun x hx => by
      cases hx with
      | inl e => rw [e]; exact hm
      | inr hh => exact hh.elim) fun _ _ => absR_nonneg _
  rw [sumRL_single] at h2
  exact h2

/-- One nonroot edge term is at most any `L¹` distance of the pair. -/
theorem absR_le_of_flowL1Distance {F G : Word (Child b) → TreeR QStar} {r : TreeR QStar}
    (h : FlowL1Distance F G r) (c : Child b) (w : Word (Child b)) :
    absR (F (c :: w) + -G (c :: w)) ≤ r :=
  TreeR.le_trans (absR_le_flowDistN F G c w) (h.1 _)

/-- **Zero `L¹` distance forces equal nonroot coordinates.** -/
theorem flowL1Distance_zero_coord {F G : Word (Child b) → TreeR QStar}
    (h : FlowL1Distance F G 𝟘) (c : Child b) (w : Word (Child b)) : F (c :: w) = G (c :: w) := by
  have h1 := absR_le_of_flowL1Distance h c w
  have a1 := le_of_absR_sub_le h1
  have a2 := ge_of_absR_sub_le h1
  rw [zero_add] at a1 a2
  exact TreeR.le_antisymm a1 a2

/-- Equal coordinate functions are at `L¹` distance `0`. -/
theorem flowL1Distance_of_eq {F G : Word (Child b) → TreeR QStar} (h : ∀ e, F e = G e) :
    FlowL1Distance F G 𝟘 := by
  rw [funext h]
  exact flowL1Distance_self G

end SComplex

end LocalStar

end
