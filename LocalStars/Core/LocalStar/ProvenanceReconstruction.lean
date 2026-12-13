module

public import LocalStar.ProvenanceData

@[expose] public section

/-!
# Task 17 — Part II (item 7). Reconstruction of primitive triples from the canonical value plus
partial primitive metadata

Source domain: admissible triples `TriplePath α` (Foundation).  Write `cq t := canonQ (TreeQ.mk t)`
(the canonical fraction of the rational value) and `|P| := pathSum P`.  The rational value of `t`
is `(|P1| − |P2|) / (|P2| − |P3|)`.

**Length reconstruction — exact statements.**

| data besides `cq t` | determines | domain | Lean |
|---|---|---|---|
| `|P2|, |P3|` | `|P1|` | all triples | `len1_of_canon_23` |
| `|P1|, |P2|` | `|P3|` | `|P1| ≠ |P2|` (value `≠ 0`) | `len3_of_canon_12` |
| `|P1|, |P2|` | — | fails at `|P1| = |P2|` | `len3_hyp_necessary` |
| `|P1|, |P3|` | `|P2|` | `|P1| ≠ |P3|` (value `≠ −1`) | `len2_of_canon_13` |
| `|P1|, |P3|` | — | fails at `|P1| = |P3|` | `len2_hyp_necessary` |

The hypotheses `|P1| ≠ |P2|` and `|P1| ≠ |P3|` are therefore **necessary and sufficient** on the
respective pair classes (the failure witnesses use two distinct letters).

**Address reconstruction.**  The canonical value never determines a letter.

* `(cq, P2, P3)` determines `|P1|` but not `P1` (`p2p3_collision`).
* `(cq, lens)` does not determine the addresses (`canon_lens_collision`).

**Prefix data — corrected classification (Task 17 final repair).**  Write
`D_k = {t | depth P1 ≤ k}`.  On `D_k`, `takeT k P1 = P1` (`WordPre.takeT_of_le`), so
`prefixObs k t = (takeT k P1, P2, P3)` is already the complete address triple
(`prefixObs_of_depth_le`).

| statement | domain | status | Lean |
|---|---|---|---|
| `prefixObs k` injective | `D_k` | CLOSED | `prefixObs_injOn_depth_le` |
| `(cq, prefixObs k)` injective | `D_k` | CLOSED (corollary; `cq` unused) | `reconstruct_from_canon_prefix` |
| adding `cq` refines the fibers of `prefixObs k` | `D_k` (both inputs) | REFUTED: fibers equal | `canon_redundant_on_depth_le` |
| `prefixObs one` injective | all triples (two letters) | REFUTED | `prefix_needs_value`, `prefixObs_not_injective` |
| that collision lies in `D_one × D_one` | — | REFUTED: second witness has depth two | `prefix_needs_value_outside` |
| `(cq, prefixObs k)` injective | `depth P1 = k + 1` (both inputs) | REFUTED | `prefix_insufficient`, `prefix_insufficient_same_domain` |

`reconstruct_from_canon_prefix` is therefore **not** a nontrivial numerical reconstruction: the
canonical value is redundant on `D_k`.  Any prefix collision with one witness in `D_k` has its
other witness outside `D_k` (`prefix_collision_outside`), so counterexamples outside `D_k` do not
refute injectivity inside it.

**A restricted domain on which `cq` is needed.**  On the domain `OnBranch a` (`P1 = rep a |P1|`
for a fixed letter `a`), `(P2, P3)` alone is not injective (`branch_p2p3_not_injOn`) and
`(cq, P2, P3)` is injective (`branch_canon_injOn`).  What is recovered is a word on a fixed unary
branch, via its path length; this is not reconstruction of arbitrary branching addresses, which
remains NOT ESTABLISHED for any larger natural domain.

Lossless control (not a reconstruction theorem): the address triple itself (`Prov.addrs_injective`).
No minimality claim is made.
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace Prov

open Info NumPre NumRep RatNF WordPre

variable {α : Type}

/-- The canonical fraction of the rational value of a triple. -/
def cq (t : TriplePath α) : Frac := canonQ (TreeQ.mk t)

theorem cq_eq_iff (t t' : TriplePath α) : cq t = cq t' ↔ Rel t t' := canonQ_mk_eq_iff t t'

/-! ## Arithmetic lemmas -/

theorem denom_eq_of_lens {t t' : TriplePath α} (h2 : pathSum t.p2 = pathSum t'.p2)
    (h3 : pathSum t.p3 = pathSum t'.p3) : denom t = denom t' := by
  show diff (pathSum t.p3) (pathSum t.p2) = diff (pathSum t'.p3) (pathSum t'.p2)
  rw [h2, h3]

theorem numer_eq_of_rel_denom {t t' : TriplePath α} (h : Rel t t') (hd : denom t = denom t') :
    numer t = numer t' := by
  have e : numer t * ofN (denom t') = numer t' * ofN (denom t) := h
  rw [← hd] at e
  exact TreeZ.mul_right_cancel (ofN_ne_zero (denom_pos t)) e

theorem cross_key (m k d s : TreeN) (hs : PathLT TreeN.zero s)
    (h : m * (d + s) + k * d = m * d + k * (d + s)) : m = k := by
  rw [TreeN.left_distrib, TreeN.left_distrib, TreeN.add_assoc, TreeN.add_comm (m * s) (k * d)] at h
  have h' := TreeN.add_left_cancel (TreeN.add_left_cancel h)
  exact TreeN.mul_right_cancel hs h'

/-- `m·d' + k·d = m·d + k·d'` with `m ≠ k` forces `d = d'`. -/
theorem cross_cancel {m k d d' : TreeN} (hmk : m ≠ k) (h : m * d' + k * d = m * d + k * d') :
    d = d' := by
  rcases TreeN.lt_or_eq_or_gt d d' with hl | he | hg
  · obtain ⟨e, rfl⟩ := TreeN.exists_of_lt hl
    exact absurd (cross_key m k d (succ e) (TreeN.zero_lt_succ e) h) hmk
  · exact he
  · obtain ⟨e, rfl⟩ := TreeN.exists_of_lt hg
    exact absurd (cross_key m k d' (succ e) (TreeN.zero_lt_succ e) h.symm) hmk

/-! ## Length reconstruction -/

/-- **`(cq, |P2|, |P3|)` determines `|P1|`** on all triples. -/
theorem len1_of_canon_23 {t t' : TriplePath α} (hc : cq t = cq t')
    (h2 : pathSum t.p2 = pathSum t'.p2) (h3 : pathSum t.p3 = pathSum t'.p3) :
    pathSum t.p1 = pathSum t'.p1 := by
  have hn := numer_eq_of_rel_denom ((cq_eq_iff t t').mp hc) (denom_eq_of_lens h2 h3)
  have e : PairEq (pathSum t.p1) (pathSum t.p2) (pathSum t'.p1) (pathSum t'.p2) := mkZ_exact hn
  unfold PairEq at e
  rw [← h2] at e
  exact TreeN.add_right_cancel e

/-- **`(cq, |P1|, |P2|)` determines `|P3|`** when `|P1| ≠ |P2|`. -/
theorem len3_of_canon_12 {t t' : TriplePath α} (hc : cq t = cq t')
    (h1 : pathSum t.p1 = pathSum t'.p1) (h2 : pathSum t.p2 = pathSum t'.p2)
    (hne : pathSum t.p1 ≠ pathSum t.p2) : pathSum t.p3 = pathSum t'.p3 := by
  have hn : numer t = numer t' := by
    show mkZ (pathSum t.p1) (pathSum t.p2) = mkZ (pathSum t'.p1) (pathSum t'.p2)
    rw [h1, h2]
  have hz : numer t ≠ 𝟘 := fun e => hne (mkZ_eq_zero e)
  have e : numer t * ofN (denom t') = numer t' * ofN (denom t) := (cq_eq_iff t t').mp hc
  rw [← hn] at e
  have hd : denom t' = denom t := ofN_injective (TreeZ.mul_left_cancel hz e)
  have s1 := denom_spec t
  have s2 := denom_spec t'
  rw [hd, ← h2] at s2
  exact TreeN.add_right_cancel (s1.trans s2.symm)

/-- **`(cq, |P1|, |P3|)` determines `|P2|`** when `|P1| ≠ |P3|`. -/
theorem len2_of_canon_13 {t t' : TriplePath α} (hc : cq t = cq t')
    (h1 : pathSum t.p1 = pathSum t'.p1) (h3 : pathSum t.p3 = pathSum t'.p3)
    (hne : pathSum t.p1 ≠ pathSum t.p3) : pathSum t.p2 = pathSum t'.p2 := by
  have e : numer t * ofN (denom t') = numer t' * ofN (denom t) := (cq_eq_iff t t').mp hc
  have e2 : mkZ (pathSum t.p1) (pathSum t.p2) * mkZ (denom t') TreeN.zero =
      mkZ (pathSum t'.p1) (pathSum t'.p2) * mkZ (denom t) TreeN.zero := e
  rw [mul_mk, mul_mk] at e2
  have e3 := mkZ_exact e2
  unfold PairEq at e3
  rw [TreeN.mul_zero, TreeN.mul_zero, TreeN.mul_zero, TreeN.mul_zero, TreeN.add_zero,
    TreeN.add_zero, TreeN.zero_add, TreeN.zero_add] at e3
  rw [← denom_spec t, ← denom_spec t', ← h1, ← h3] at e3
  rw [TreeN.right_distrib, TreeN.right_distrib, TreeN.mul_comm (denom t') (denom t),
    ← TreeN.add_assoc, ← TreeN.add_assoc] at e3
  have e4 := TreeN.add_right_cancel e3
  have hd := cross_cancel hne e4
  rw [← denom_spec t, ← denom_spec t', hd, h3]

/-! ## Failure witnesses for the excluded classes -/

section Witnesses

variable {a c : α}

/-- Value zero: `([a,a],[c,c],[a])`. -/
def tZ1 (h : a ≠ c) : TriplePath α :=
  ⟨[a, a], [c, c], [a], fun e => h (List.cons.inj e).1,
    fun e => (nomatch (List.cons.inj e).2), fun e => (nomatch (List.cons.inj e).2),
    TreeN.lt_succ_self TreeN.one⟩

/-- Value zero: `([a,a],[c,c],[])`. -/
def tZ2 (h : a ≠ c) : TriplePath α :=
  ⟨[a, a], [c, c], [], fun e => h (List.cons.inj e).1, fun e => (nomatch e), fun e => (nomatch e),
    TreeN.zero_lt_succ _⟩

/-- Value `−1`: `([a],[c,c],[c])`. -/
def tN1 (h : a ≠ c) : TriplePath α :=
  ⟨[a], [c, c], [c], fun e => (nomatch (List.cons.inj e).2), fun e => h (List.cons.inj e).1,
    fun e => (nomatch (List.cons.inj e).2), TreeN.lt_succ_self TreeN.one⟩

/-- Value `−1`: `([a],[c,c,c],[c])`. -/
def tN2 (h : a ≠ c) : TriplePath α :=
  ⟨[a], [c, c, c], [c], fun e => (nomatch (List.cons.inj e).2), fun e => h (List.cons.inj e).1,
    fun e => (nomatch (List.cons.inj e).2), TreeN.lt_trans (TreeN.lt_succ_self TreeN.one)
      (TreeN.lt_succ_self TreeN.two)⟩

theorem tZ_rel (h : a ≠ c) : Rel (tZ1 h) (tZ2 h) := rfl

theorem tN_rel (h : a ≠ c) : Rel (tN1 h) (tN2 h) := rfl

/-- **`|P1| ≠ |P2|` is necessary** for `len3_of_canon_12`. -/
theorem len3_hyp_necessary (h : a ≠ c) :
    cq (tZ1 h) = cq (tZ2 h) ∧ pathSum (tZ1 h).p1 = pathSum (tZ2 h).p1 ∧
    pathSum (tZ1 h).p2 = pathSum (tZ2 h).p2 ∧ pathSum (tZ1 h).p1 = pathSum (tZ1 h).p2 ∧
    pathSum (tZ1 h).p3 ≠ pathSum (tZ2 h).p3 :=
  ⟨(cq_eq_iff _ _).mpr (tZ_rel h), rfl, rfl, rfl, fun e => nomatch e⟩

/-- **`|P1| ≠ |P3|` is necessary** for `len2_of_canon_13`. -/
theorem len2_hyp_necessary (h : a ≠ c) :
    cq (tN1 h) = cq (tN2 h) ∧ pathSum (tN1 h).p1 = pathSum (tN2 h).p1 ∧
    pathSum (tN1 h).p3 = pathSum (tN2 h).p3 ∧ pathSum (tN1 h).p1 = pathSum (tN1 h).p3 ∧
    pathSum (tN1 h).p2 ≠ pathSum (tN2 h).p2 :=
  ⟨(cq_eq_iff _ _).mpr (tN_rel h), rfl, rfl, rfl, fun e => nomatch TreeN.succ_injective e⟩

/-- `(cq, P2, P3)` does not determine `P1`. -/
def p2p3_collision (h : a ≠ c) :
    Collision (pairMap cq (fun t : TriplePath α => (t.p2, t.p3))) (fun t => t.p1) :=
  ⟨tA h, tB h, by
    show (cq (tA h), (tA h).p2, (tA h).p3) = (cq (tB h), (tB h).p2, (tB h).p3)
    have hc : cq (tA h) = cq (tB h) := (cq_eq_iff _ _).mpr (rel_of_toFrac_eq (toFrac_collision h).same)
    rw [hc]
    rfl, (toFrac_collision h).differ⟩

/-- `(cq, lens)` does not determine the address triple. -/
def canon_lens_collision (h : a ≠ c) : Collision (pairMap cq (lens (α := α))) addrs :=
  ⟨tA h, tB h, by
    show (cq (tA h), lens (tA h)) = (cq (tB h), lens (tB h))
    have hc : cq (tA h) = cq (tB h) := (cq_eq_iff _ _).mpr (rel_of_toFrac_eq (toFrac_collision h).same)
    rw [hc]
    rfl, fun e => (toFrac_collision h).differ (congrArg Prod.fst e)⟩

end Witnesses

/-! ## Address reconstruction with the canonical value -/

/-- The supplementary observable: the `k` most recent letters of `P1`, and `P2`, `P3`. -/
def prefixObs (k : TreeN) (t : TriplePath α) : Word α × Word α × Word α :=
  (takeT k t.p1, t.p2, t.p3)

/-! ### Prefix data on `depth P1 ≤ k`: the canonical value is redundant

On the domain `D_k = {t | depth P1 ≤ k}` the prefix `takeT k P1` is the whole word `P1`
(`WordPre.takeT_of_le`), so `prefixObs k t` is the complete address triple.  Hence `prefixObs k`
alone is injective on `D_k` (`prefixObs_injOn_depth_le`) and adding `cq` does not refine its
fibers there (`canon_redundant_on_depth_le`). -/

/-- On `depth P1 ≤ k` the prefix observable is the complete address triple. -/
theorem prefixObs_of_depth_le (k : TreeN) {t : TriplePath α} (ht : PathLE (depth t.p1) k) :
    prefixObs k t = addrs t := by
  show (takeT k t.p1, t.p2, t.p3) = (t.p1, t.p2, t.p3)
  rw [takeT_of_le ht]

/-- **Prefix-only injectivity on `D_k`**: no canonical value is used. -/
theorem prefixObs_injOn_depth_le (k : TreeN) :
    InjOn (fun t : TriplePath α => PathLE (depth t.p1) k) (prefixObs k) := by
  intro t t' ht ht' hE
  rw [prefixObs_of_depth_le k ht, prefixObs_of_depth_le k ht'] at hE
  exact triple_ext (congrArg Prod.fst hE) (congrArg (fun x => x.2.1) hE)
    (congrArg (fun x => x.2.2) hE)

/-- On `D_k`, equality of prefix observables is equality of triples (both inputs in `D_k`). -/
theorem prefixObs_eq_iff_on_depth_le (k : TreeN) {t t' : TriplePath α}
    (ht : PathLE (depth t.p1) k) (ht' : PathLE (depth t'.p1) k) :
    prefixObs k t = prefixObs k t' ↔ t = t' :=
  ⟨prefixObs_injOn_depth_le k t t' ht ht', fun e => by rw [e]⟩

/-- **Redundancy of `cq` on `D_k`**: for `t, t'` both in `D_k`, adding the canonical value does
not refine the fibers of `prefixObs k`. -/
theorem canon_redundant_on_depth_le (k : TreeN) {t t' : TriplePath α}
    (ht : PathLE (depth t.p1) k) (ht' : PathLE (depth t'.p1) k) :
    prefixObs k t = prefixObs k t' ↔
      pairMap cq (prefixObs k) t = pairMap cq (prefixObs k) t' :=
  ⟨fun e => by rw [prefixObs_injOn_depth_le k t t' ht ht' e], congrArg Prod.snd⟩

/-- **Reconstruction on `D_k`** (corollary of `prefixObs_injOn_depth_le`; the canonical value is
not needed): the pair `(cq, prefixObs k)` is injective on triples with `depth P1 ≤ k`. -/
theorem reconstruct_from_canon_prefix (k : TreeN) :
    InjOn (fun t : TriplePath α => PathLE (depth t.p1) k) (pairMap cq (prefixObs k)) :=
  fun t t' ht ht' e => prefixObs_injOn_depth_le k t t' ht ht' (congrArg Prod.snd e)

/-- Counterexample to **unrestricted** (global) prefix-only reconstruction at `k = one`: the
first addresses `[a]` and `[a, a]` share their most recent letter.  Only the first witness lies
in `D_one`; the second has depth two (`prefix_needs_value_outside`), so this does not refute
`prefixObs_injOn_depth_le`. -/
theorem prefix_needs_value {a c : α} (h : a ≠ c) :
    ∃ t t' : TriplePath α, prefixObs TreeN.one t = prefixObs TreeN.one t' ∧
      PathLE (depth t.p1) TreeN.one ∧ t ≠ t' := by
  refine ⟨⟨[a], [c, c, c], [c], fun e => (nomatch (List.cons.inj e).2),
      fun e => h (List.cons.inj e).1, fun e => (nomatch (List.cons.inj e).2),
      TreeN.lt_trans (TreeN.lt_succ_self TreeN.one) (TreeN.lt_succ_self TreeN.two)⟩,
    ⟨[a, a], [c, c, c], [c], fun e => h (List.cons.inj e).1,
      fun e => h (List.cons.inj e).1, fun e => (nomatch (List.cons.inj e).2),
      TreeN.lt_trans (TreeN.lt_succ_self TreeN.one) (TreeN.lt_succ_self TreeN.two)⟩,
    rfl, TreeN.le_refl _, fun e => ?_⟩
  have e1 := congrArg TriplePath.p1 e
  exact nomatch (List.cons.inj e1).2

/-- **Any** prefix collision with one witness in `D_k` has its other witness outside `D_k`. -/
theorem prefix_collision_outside (k : TreeN) {t t' : TriplePath α}
    (hE : prefixObs k t = prefixObs k t') (ht : PathLE (depth t.p1) k) (hne : t ≠ t') :
    ¬ PathLE (depth t'.p1) k :=
  fun ht' => hne (prefixObs_injOn_depth_le k t t' ht ht' hE)

/-- Correct reading of `prefix_needs_value`: its collision pair is not contained in
`D_one × D_one`. -/
theorem prefix_needs_value_outside {a c : α} (h : a ≠ c) :
    ∃ t t' : TriplePath α, prefixObs TreeN.one t = prefixObs TreeN.one t' ∧
      PathLE (depth t.p1) TreeN.one ∧ ¬ PathLE (depth t'.p1) TreeN.one ∧ t ≠ t' := by
  obtain ⟨t, t', hE, ht, hne⟩ := prefix_needs_value h
  exact ⟨t, t', hE, ht, prefix_collision_outside TreeN.one hE ht hne, hne⟩

/-- `prefixObs one` is not globally injective (two distinct letters). -/
theorem prefixObs_not_injective {a c : α} (h : a ≠ c) :
    ¬ Function.Injective (prefixObs (α := α) TreeN.one) := fun hi => by
  obtain ⟨t, t', hE, _, hne⟩ := prefix_needs_value h
  exact hne (hi hE)

theorem ne_of_depth_ne {u v : Word α} (h : depth u ≠ depth v) : u ≠ v := fun e => h (by rw [e])

theorem depth_rep (x : α) (n : TreeN) : depth (rep x n) = n := by
  rw [← pathSum_eq_depth, pathSum_rep]

theorem lt_add_two (k : TreeN) : PathLT k (succ (succ k)) :=
  TreeN.lt_trans (TreeN.lt_succ_self k) (TreeN.lt_succ_self _)

/-- At depth `k + 1` the prefix data are insufficient even with the canonical value (the domain
`depth P1 = k + 1`; both witnesses lie in it, see `prefix_insufficient_same_domain`). -/
theorem prefix_insufficient (k : TreeN) {a c : α} (h : a ≠ c) :
    ∃ t t' : TriplePath α, pairMap cq (prefixObs k) t = pairMap cq (prefixObs k) t' ∧
      depth t.p1 = succ k ∧ t ≠ t' := by
  obtain ⟨hps, htk, hne, hd⟩ := positions_insufficient k h
  have hd' : depth (appL (rep a k) [c]) = succ k := by
    rw [← depth_eq_of_pathSum hps]
    exact hd
  have n12 : ∀ w : Word α, depth w = succ k → w ≠ rep c (succ (succ (succ k))) := fun w hw =>
    ne_of_depth_ne (by rw [hw, depth_rep]; exact TreeN.ne_of_lt (lt_add_two _))
  have n13 : ∀ w : Word α, depth w = succ k → w ≠ rep c (succ (succ k)) := fun w hw =>
    ne_of_depth_ne (by rw [hw, depth_rep]; exact TreeN.ne_of_lt (TreeN.lt_succ_self _))
  have n23 : rep c (succ (succ (succ k))) ≠ rep c (succ (succ k)) :=
    ne_of_depth_ne (by
      rw [depth_rep, depth_rep]
      exact fun e => TreeN.ne_of_lt (TreeN.lt_succ_self _) e.symm)
  have hgt : PathLT (pathSum (rep c (succ (succ k)))) (pathSum (rep c (succ (succ (succ k))))) := by
    rw [pathSum_rep, pathSum_rep]
    exact TreeN.lt_succ_self _
  let t : TriplePath α := ⟨appL (rep a k) [a], rep c (succ (succ (succ k))), rep c (succ (succ k)),
    n12 _ hd, n13 _ hd, n23, hgt⟩
  let t' : TriplePath α := ⟨appL (rep a k) [c], rep c (succ (succ (succ k))), rep c (succ (succ k)),
    n12 _ hd', n13 _ hd', n23, hgt⟩
  have hl : lens t = lens t' := by
    show (pathSum (appL (rep a k) [a]), _, _) = (pathSum (appL (rep a k) [c]), _, _)
    rw [hps]
  refine ⟨t, t', ?_, hd, fun e => hne (congrArg TriplePath.p1 e)⟩
  show (cq t, takeT k t.p1, t.p2, t.p3) = (cq t', takeT k t'.p1, t'.p2, t'.p3)
  rw [(cq_eq_iff t t').mpr (rel_of_toFrac_eq (toFrac_of_lens hl))]
  show (cq t', takeT k (appL (rep a k) [a]), _, _) = (cq t', takeT k (appL (rep a k) [c]), _, _)
  rw [htk]

/-- A collision of `(cq, prefixObs k)` has witnesses of equal depth (`len1_of_canon_23`). -/
theorem canon_prefix_collision_depth (k : TreeN) {t t' : TriplePath α}
    (hE : pairMap cq (prefixObs k) t = pairMap cq (prefixObs k) t') : depth t.p1 = depth t'.p1 :=
  depth_eq_of_pathSum (len1_of_canon_23 (congrArg Prod.fst hE)
    (congrArg (fun x => pathSum x.2.2.1) hE) (congrArg (fun x => pathSum x.2.2.2) hE))

/-- `prefix_insufficient` refutes injectivity on the domain `depth P1 = k + 1`: **both**
witnesses lie in that domain. -/
theorem prefix_insufficient_same_domain (k : TreeN) {a c : α} (h : a ≠ c) :
    ∃ t t' : TriplePath α, pairMap cq (prefixObs k) t = pairMap cq (prefixObs k) t' ∧
      depth t.p1 = succ k ∧ depth t'.p1 = succ k ∧ t ≠ t' := by
  obtain ⟨t, t', hE, hd, hne⟩ := prefix_insufficient k h
  exact ⟨t, t', hE, hd, (canon_prefix_collision_depth k hE).symm.trans hd, hne⟩

/-! ## A restricted domain on which `cq` strictly refines a partial observable

Source domain: triples whose first address lies on the unary branch of a fixed letter `a`,
`P1 = rep a |P1|`.  Partial observable `E = (P2, P3)`.  On this domain `E` alone is not injective
(`branch_p2p3_not_injOn`), while `(cq, E)` is injective (`branch_canon_injOn`): `cq` supplies
`|P1|` (`len1_of_canon_23`), and on the branch `|P1|` determines `P1`.  This recovers a word
**on a fixed branch** from its path length; it is not reconstruction of arbitrary branching
addresses. -/

/-- The first address lies on the unary branch of the letter `a`. -/
def OnBranch (a : α) (t : TriplePath α) : Prop := t.p1 = rep a (pathSum t.p1)

/-- **`(cq, P2, P3)` is injective on the `a`-branch domain.** -/
theorem branch_canon_injOn (a : α) :
    InjOn (OnBranch a) (pairMap cq (fun t : TriplePath α => (t.p2, t.p3))) := by
  refine (pairInjOn_iff _ _ _).mpr fun t t' ht ht' hc hE => ?_
  have e2 : t.p2 = t'.p2 := congrArg Prod.fst hE
  have e3 : t.p3 = t'.p3 := congrArg Prod.snd hE
  have hl := len1_of_canon_23 hc (by rw [e2]) (by rw [e3])
  exact triple_ext (ht.trans ((congrArg (rep a) hl).trans ht'.symm)) e2 e3

/-- Branch witness `([a,a], [a,a,a], [a])`. -/
def branchT2 (a : α) : TriplePath α :=
  ⟨[a, a], [a, a, a], [a], fun e => (nomatch (List.cons.inj (List.cons.inj e).2).2),
    fun e => (nomatch (List.cons.inj e).2),
    fun e => (nomatch (List.cons.inj e).2),
    TreeN.lt_trans (TreeN.lt_succ_self TreeN.one) (TreeN.lt_succ_self TreeN.two)⟩

/-- Branch witness `([a,a,a,a], [a,a,a], [a])`. -/
def branchT4 (a : α) : TriplePath α :=
  ⟨[a, a, a, a], [a, a, a], [a],
    fun e => (nomatch (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2),
    fun e => (nomatch (List.cons.inj e).2),
    fun e => (nomatch (List.cons.inj e).2),
    TreeN.lt_trans (TreeN.lt_succ_self TreeN.one) (TreeN.lt_succ_self TreeN.two)⟩

theorem branchT2_on (a : α) : OnBranch a (branchT2 a) := rfl

theorem branchT4_on (a : α) : OnBranch a (branchT4 a) := rfl

theorem branchT_ne (a : α) : branchT2 a ≠ branchT4 a := fun e =>
  nomatch (List.cons.inj (List.cons.inj (congrArg TriplePath.p1 e)).2).2

/-- **`(P2, P3)` alone is not injective on the `a`-branch domain** (both witnesses lie in it;
no second letter is needed). -/
theorem branch_p2p3_not_injOn (a : α) :
    ¬ InjOn (OnBranch a) (fun t : TriplePath α => (t.p2, t.p3)) := fun h =>
  branchT_ne a (h _ _ (branchT2_on a) (branchT4_on a) rfl)

/-- On the `a`-branch domain, `cq` strictly refines the fibers of `(P2, P3)`. -/
theorem branch_canon_strictly_refines (a : α) :
    InjOn (OnBranch a) (pairMap cq (fun t : TriplePath α => (t.p2, t.p3))) ∧
      ¬ InjOn (OnBranch a) (fun t : TriplePath α => (t.p2, t.p3)) :=
  ⟨branch_canon_injOn a, branch_p2p3_not_injOn a⟩

end Prov
end LocalStar
end
