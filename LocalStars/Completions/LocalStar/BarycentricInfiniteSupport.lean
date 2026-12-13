module

public import LocalStar.BarycentricMetric

@[expose] public section

/-!
# Task 31 — an explicit infinite-support Cauchy sequence and separated ray families

All points are Task 22/30 rational barycentric points `BaryPt b` (the extensional quotient is the
Task 30 carrier `BaryPtE b`); distances are the Task 30 metric `bdist` / `bdistE`; vertex addresses
are the chain words `chainW c n` of a witnessed child `c : Child b` (so `b ≥ 1`).

**Edge coordinates along a chain.**  `chainW_add`, `ecoord_chain_one` (`c^(j+1)` lies on the root
path of `c^(k+j+1)`), `ecoord_zero_of_depth_lt`, `realize_nonneg`, `realize_le_one` (every edge
coordinate of a barycentric point lies in `[0,1]`), `bdist_mix_le` (convexity of the distance in
the first argument), `sumL_le_bdist` (a partial edge sum is a lower bound of the distance).

**The infinite-support sequence (§11).**  `infPt c n` — recursively `infPt c 0 = δ_root` and
`infPt c (n+1) = (1 − 4^{-(n+1)}) · infPt c n + 4^{-(n+1)} · δ_{c^(n+1)}` (`mixPt`; the weights
`4^{-k}` of the task statement enter through the mixing parameters, so S1–S3 — nonnegativity, total
one and finite support — hold by construction).  `infPt_coef_deep` (S4: the support at stage `n`
contains the vertex `c^n` of depth `n`), `infPt_step_le` (`bdist (P n) (P (n+1)) ≤ eps (n+1)`),
`infPt_tail_le` (telescoping: `bdist (P N) (P (N+k)) ≤ eps N − eps (N+k)`), `infPt_isMod`
(S5/S6: the explicit modulus `k ↦ k`).

**No finitely supported limit (§12).**  `infPt_coord_lower` — the persistent coordinate
obstruction: for `n ≥ j+1`, the edge coordinate of `P n` on the edge `c^(j+1)` is at least
`4^{-(j+1)}`; `infPt_no_limit` — no extensional rational point is a `bdistE`-limit of
`n ↦ [P n]` (proof: a candidate has finite realization support, a sufficiently deep chain edge lies
outside it, and `abs_realize_sub_le` turns the persistent coordinate into a positive lower bound
of the distance).

**Separated ray families (§20).**  `rayPt c k m = (1 − s) δ_root + s δ_{c^(2^m)}` with
`s = eps (k+1) · eps m`: `rayPt_dist_root` (`bdist δ_root (rayPt c k m) = eps (k+1)`) and
`rayPt_separated` (distinct members are at distance `≥ eps (k+2)`).  `pigeonhole_treeN` — a
constructive pigeonhole principle (no decidability of the relation is assumed);
`ball_not_totallyBounded` — every rational metric ball around the root vertex fails to be totally
bounded (L1–L4).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ maxN)

namespace LocalStar

namespace SComplex

open FTree Ground Energy MetricTop EdgeL1

variable {b : TreeN}

/-! ## Edge coordinates along a chain -/

theorem chainW_add (c : Child b) : (m k : TreeN) → chainW c (m + k) = appL (chainW c m) (chainW c k)
  | [], _ => rfl
  | _ :: m, k => by
    show c :: chainW c (m + k) = c :: appL (chainW c m) (chainW c k)
    rw [chainW_add c m k]

/-- The chain edge `c^(j+1)` lies on the root path of `c^(k+j+1)`. -/
theorem ecoord_chain_one (c : Child b) (j k : TreeN) :
    ecoord (chainW c (k + succ j)) (chainW c (succ j)) = 𝟙 :=
  ecoord_mem ((mem_sufs _ _).mpr ⟨(fun h => nomatch h), chainW c k, chainW_add c k (succ j)⟩)

theorem depth_le_appL : (k e : Word (Child b)) → PathLE (Word.depth e) (Word.depth (appL k e))
  | [], _ => TreeN.le_refl _
  | _ :: k, e => TreeN.le_trans (depth_le_appL k e) (TreeN.le_of_lt (TreeN.lt_succ_self _))

theorem depth_le_of_mem_sufs {u e : Word (Child b)} (h : InL e (sufs u)) :
    PathLE (Word.depth e) (Word.depth u) := by
  obtain ⟨_, k, hk⟩ := (mem_sufs e u).mp h
  rw [hk]
  exact depth_le_appL k e

/-- An edge deeper than a vertex is not on its root path. -/
theorem ecoord_zero_of_depth_lt {u e : Word (Child b)} (h : PathLT (Word.depth u) (Word.depth e)) :
    ecoord u e = 𝟘 :=
  ecoord_not_mem fun hm => TreeN.not_lt_of_le (depth_le_of_mem_sufs hm) h

theorem ecoord_nonneg (u e : Word (Child b)) : 𝟘 ≤ ecoord u e := by
  unfold ecoord
  cases memB e (sufs u)
  · exact le_refl _
  · exact zero_le_one

theorem ecoord_le_one (u e : Word (Child b)) : ecoord u e ≤ 𝟙 := by
  unfold ecoord
  cases memB e (sufs u)
  · exact zero_le_one
  · exact le_refl _

theorem realize_root (e : Word (Child b)) : realize (vertexPt ([] : Word (Child b))) e = 𝟘 := by
  rw [realize_vertex, xcoord_fn]
  exact ecoord_not_mem fun h => h

/-- Every edge coordinate of a barycentric point is nonnegative. -/
theorem realize_nonneg (p : BaryPt b) (e : Word (Child b)) : 𝟘 ≤ realize p e :=
  sumL_nonneg fun v _ => mul_nonneg (p.nonneg v) (ecoord_nonneg v e)

/-- Every edge coordinate of a barycentric point is at most `1`. -/
theorem realize_le_one (p : BaryPt b) (e : Word (Child b)) : realize p e ≤ 𝟙 := by
  rw [← p.total_one]
  exact sumL_le fun v _ => by
    have h := mul_le_mul_of_nonneg_left (p.nonneg v) (ecoord_le_one v e)
    rw [mul_one] at h
    exact h

theorem mix_sub_point (a c r t : QStar) :
    (𝟙 + -t) * a + t * c + -r = (𝟙 + -t) * (a + -r) + t * (c + -r) := by
  have hr : (𝟙 + -t) * r + t * r = r := by
    rw [← right_distrib, add_assoc, neg_add_cancel, add_zero, one_mul]
  rw [mul_sub, mul_sub]
  conv => lhs; rw [← hr, neg_add]
  rw [add_assoc, add_assoc, add_left_comm (t * c)]

/-- **Convexity** of the distance in the first argument along a segment. -/
theorem bdist_mix_le (p q r : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) :
    bdist (mixPt p q t h0 h1) r ≤ (𝟙 + -t) * bdist p r + t * bdist q r := by
  let l := Green.nubL (appL (realizePot p).supp (appL (realizePot q).supp (realizePot r).supp))
  have hl : NodupL l := Green.nodup_nubL _
  have vp : ∀ e, ¬ InL e l → realize p e = 𝟘 := fun e he =>
    (realizePot p).vanish e (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_left _ h)))
  have vq : ∀ e, ¬ InL e l → realize q e = 𝟘 := fun e he =>
    (realizePot q).vanish e
      (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ (inL_appL_left _ h))))
  have vr : ∀ e, ¬ InL e l → realize r e = 𝟘 := fun e he =>
    (realizePot r).vanish e
      (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ (inL_appL_right _ h))))
  have vm : ∀ e, ¬ InL e l → realize (mixPt p q t h0 h1) e = 𝟘 := fun e he => by
    rw [realize_mix, vp e he, vq e he, mul_zero, mul_zero, add_zero]
  rw [bdist_witness _ _ hl vm vr, bdist_witness p r hl vp vr, bdist_witness q r hl vq vr,
    ← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
  refine sumL_le fun e _ => ?_
  rw [realize_mix, mix_sub_point]
  refine le_trans (abs_add _ _) (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_zero_le h0, abs_of_zero_le (one_sub_nonneg h1)]

/-- **A partial edge sum is a lower bound** for the distance. -/
theorem sumL_le_bdist (p q : BaryPt b) {l : List (Word (Child b))} (hl : NodupL l) :
    sumL l (fun e => abs (realize p e + -realize q e)) ≤ bdist p q := by
  let M := Green.nubL (appL l (carrier (realizePot p) (realizePot q)))
  have hM : NodupL M := Green.nodup_nubL _
  have hsub : ∀ x, InL x l → InL x M := fun x hx => (Green.mem_nubL x _).mpr (inL_appL_left _ hx)
  have vp : ∀ e, ¬ InL e M → realize p e = 𝟘 := fun e he =>
    carrier_vanish_left (realizePot p) (realizePot q) e
      (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ h)))
  have vq : ∀ e, ¬ InL e M → realize q e = 𝟘 := fun e he =>
    carrier_vanish_right (realizePot p) (realizePot q) e
      (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ h)))
  let g : Word (Child b) → QStar := fun e => ind (memB e l) * abs (realize p e + -realize q e)
  have e1 : sumL l (fun e => abs (realize p e + -realize q e)) = sumL l g :=
    sumL_congr fun x hx => by
      show _ = ind (memB x l) * _
      rw [memB_true hx, ind_true, one_mul]
  rw [e1, sumL_sub_carrier hl hM hsub (fun x _ hx => by
      show ind (memB x l) * _ = 𝟘
      rw [memB_false hx, ind_false, zero_mul]),
    bdist_witness p q hM vp vq]
  refine sumL_le fun x _ => ?_
  show ind (memB x l) * _ ≤ _
  cases memB x l
  · rw [ind_false, zero_mul]; exact abs_nonneg _
  · rw [ind_true, one_mul]; exact le_refl _

/-! ## §11. The infinite-support sequence -/

/-- The mixing weight `4^{-(n+1)} = eps (n+1) · eps (n+1)`. -/
def infW (n : TreeN) : QStar := eps (succ n) * eps (succ n)

theorem infW_nonneg (n : TreeN) : 𝟘 ≤ infW n := mul_nonneg (eps_nonneg _) (eps_nonneg _)

theorem infW_pos (n : TreeN) : 𝟘 < infW n := mul_pos (eps_pos _) (eps_pos _)

theorem infW_le_one (n : TreeN) : infW n ≤ 𝟙 :=
  le_trans (le_trans (mul_le_mul_of_nonneg_left (eps_nonneg _) (eps_le_one _))
    (le_of_eq (mul_one _))) (eps_le_one _)

/-- **The infinite-support sequence** `P 0 = δ_root`,
`P (n+1) = (1 − 4^{-(n+1)}) P n + 4^{-(n+1)} δ_{c^(n+1)}`. -/
def infPt (c : Child b) : TreeN → BaryPt b
  | [] => vertexPt []
  | _ :: n => mixPt (infPt c n) (vertexPt (c :: chainW c n)) (infW n) (infW_nonneg n) (infW_le_one n)

theorem infPt_succ (c : Child b) (n : TreeN) :
    infPt c (succ n) =
      mixPt (infPt c n) (vertexPt (chainW c (succ n))) (infW n) (infW_nonneg n) (infW_le_one n) :=
  rfl

/-- **S4.** The coefficient of the deepest vertex `c^(n+1)` at stage `n+1` is the positive weight
`4^{-(n+1)}` (so the supports contain vertices of every depth). -/
theorem infPt_coef_deep (c : Child b) (n : TreeN) :
    𝟘 < (infPt c (succ n)).coef.fn (chainW c (succ n)) := by
  rw [infPt_succ, mixPt_coef]
  show 𝟘 < (𝟙 + -infW n) * (infPt c n).coef.fn (chainW c (succ n)) + infW n * pt _ _
  rw [pt_self, mul_one]
  rw [add_comm]
  exact lt_of_lt_of_le (infW_pos n) (le_add_of_nonneg_right (mul_nonneg
    (one_sub_nonneg (infW_le_one n)) ((infPt c n).nonneg _)))

/-- A convex combination of two numbers bounded by `M` is bounded by `M`. -/
theorem convex_le {t a c M : QStar} (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) (ha : a ≤ M) (hc : c ≤ M) :
    (𝟙 + -t) * a + t * c ≤ M := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (one_sub_nonneg h1) ha)
    (mul_le_mul_of_nonneg_left h0 hc)) (le_of_eq ?_)
  rw [← right_distrib, add_assoc, neg_add_cancel, add_zero, one_mul]

theorem succ_eq_cons (u : UnitChild) (n : TreeN) : (u :: n : TreeN) = succ n := by
  cases u
  rfl

theorem bdist_root_chain (c : Child b) (n : TreeN) :
    bdist (vertexPt ([] : Word (Child b))) (vertexPt (chainW c n)) = natCast n := by
  rw [bdist_vertex, globalR_root_left, depthQ_eq_natCast, depth_chainW]

/-- The `n`-th point is within distance `n` of the root vertex. -/
theorem infPt_dist_root (c : Child b) : (n : TreeN) →
    bdist (infPt c n) (vertexPt []) ≤ natCast n
  | [] => by
    show bdist (vertexPt []) (vertexPt []) ≤ 𝟘
    rw [bdist_self]
    exact le_refl _
  | u :: n => by
    rw [succ_eq_cons, infPt_succ]
    refine le_trans (bdist_mix_le _ _ _ _ _ _) ?_
    rw [bdist_symm (vertexPt (chainW c (succ n))), bdist_root_chain]
    exact convex_le (infW_nonneg n) (infW_le_one n)
      (le_trans (infPt_dist_root c n) (natCast_le (TreeN.le_of_lt (TreeN.lt_succ_self n))))
      (le_refl _)

/-- **One step of the sequence** moves by at most `eps (n+1)`. -/
theorem infPt_step_le (c : Child b) (n : TreeN) :
    bdist (infPt c n) (infPt c (succ n)) ≤ eps (succ n) := by
  rw [infPt_succ, bdist_mix]
  have h1 : bdist (infPt c n) (vertexPt (chainW c (succ n))) ≤ natCast (twoPow (succ n)) := by
    refine le_trans (bdist_triangle _ (vertexPt []) _) ?_
    rw [bdist_root_chain, twoPow_succ, natCast_add]
    exact add_le_add (le_trans (infPt_dist_root c n) (natCast_le (TreeN.le_of_lt (lt_twoPow n))))
      (natCast_le (TreeN.succ_le_of_lt (lt_twoPow n)))
  refine le_trans (mul_le_mul_of_nonneg_left (infW_nonneg n) h1) (le_of_eq ?_)
  show eps (succ n) * eps (succ n) * natCast (twoPow (succ n)) = eps (succ n)
  rw [mul_assoc, mul_comm (eps (succ n)) (natCast _), natCast_twoPow_mul_eps, mul_one]

/-- **Telescoping estimate**: `bdist (P N) (P (k+N)) ≤ eps N − eps (k+N)`. -/
theorem infPt_tail_le (c : Child b) (N : TreeN) : (k : TreeN) →
    bdist (infPt c N) (infPt c (k + N)) ≤ eps N + -eps (k + N)
  | [] => by
    show bdist (infPt c N) (infPt c N) ≤ eps N + -eps N
    rw [bdist_self, add_neg_cancel]
    exact le_refl _
  | u :: k => by
    have hu : (u :: k : TreeN) + N = succ (k + N) := by rw [succ_eq_cons]; rfl
    rw [hu]
    refine le_trans (bdist_triangle _ (infPt c (k + N)) _) ?_
    refine le_trans (add_le_add (infPt_tail_le c N k) (infPt_step_le c (k + N))) (le_of_eq ?_)
    rw [← eps_succ_add (k + N), neg_add, add_assoc, add_assoc, neg_add_cancel, add_zero]

theorem sub_eps_le (m n : TreeN) : eps (K := QStar) m + -eps n ≤ eps m := by
  have h := add_le_add_left (eps (K := QStar) m) (neg_le_neg (eps_nonneg n))
  rw [neg_zero, add_zero] at h
  exact h

theorem infPt_le_of_le (c : Child b) {m n : TreeN} (h : PathLE m n) :
    bdist (infPt c m) (infPt c n) ≤ eps m := by
  obtain ⟨j, hj⟩ := TreeN.exists_of_le h
  rw [hj, TreeN.add_comm]
  exact le_trans (infPt_tail_le c m j) (sub_eps_le _ _)

/-- **S5/S6. The explicit Cauchy modulus `k ↦ k`.** -/
theorem infPt_isMod (c : Child b) (k m n : TreeN) (hm : PathLE k m) (hn : PathLE k n) :
    bdistE (BaryPtE.mk (infPt c m)) (BaryPtE.mk (infPt c n)) ≤ eps k := by
  show bdist (infPt c m) (infPt c n) ≤ eps k
  cases TreeN.le_or_lt m n with
  | inl h => exact le_trans (infPt_le_of_le c h) (eps_le_eps hm)
  | inr h =>
    rw [bdist_symm]
    exact le_trans (infPt_le_of_le c (TreeN.le_of_lt h)) (eps_le_eps hn)

/-! ## §12. The persistent coordinate obstruction and the absence of a finitely supported limit -/

theorem ecoord_chain_le (c : Child b) {j D : TreeN} (h : PathLE (succ j) D) :
    ecoord (chainW c D) (chainW c (succ j)) = 𝟙 := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le h
  rw [hk, TreeN.add_comm]
  exact ecoord_chain_one c j k

theorem realize_infPt_succ (c : Child b) (e : Word (Child b)) (m : TreeN) :
    realize (infPt c (succ m)) e =
      (𝟙 + -infW m) * realize (infPt c m) e + infW m * ecoord (chainW c (succ m)) e := by
  rw [infPt_succ, realize_mix, realize_vertex, xcoord_fn]

/-- **The persistent coordinate obstruction**: for every stage `n ≥ j+1`, the coordinate of the
chain edge `c^(j+1)` is at least `4^{-(j+1)}`. -/
theorem infPt_coord_lower (c : Child b) (j : TreeN) : (k : TreeN) →
    infW j ≤ realize (infPt c (k + succ j)) (chainW c (succ j))
  | [] => by
    show infW j ≤ realize (infPt c (succ j)) (chainW c (succ j))
    rw [realize_infPt_succ c _ j, ecoord_chain_le c (TreeN.le_refl _), mul_one, add_comm]
    exact le_add_of_nonneg_right (mul_nonneg (one_sub_nonneg (infW_le_one j)) (realize_nonneg _ _))
  | u :: k => by
    have hu : (u :: k : TreeN) + succ j = succ (k + succ j) := by rw [succ_eq_cons]; rfl
    rw [hu, realize_infPt_succ c _ (k + succ j),
      ecoord_chain_le c (TreeN.le_of_lt (TreeN.lt_of_le_of_lt (TreeN.le_add_left _ _)
        (TreeN.lt_succ_self _))), mul_one]
    refine le_trans (infPt_coord_lower c j k) ?_
    have hr := realize_le_one (infPt c (k + succ j)) (chainW c (succ j))
    have e1 : (𝟙 + -infW (k + succ j)) * realize (infPt c (k + succ j)) (chainW c (succ j)) +
        infW (k + succ j) * realize (infPt c (k + succ j)) (chainW c (succ j)) =
        realize (infPt c (k + succ j)) (chainW c (succ j)) := by
      rw [← right_distrib, add_assoc, neg_add_cancel, add_zero, one_mul]
    conv => lhs; rw [← e1]
    refine add_le_add_left _ ?_
    have h2 := mul_le_mul_of_nonneg_left (infW_nonneg (k + succ j)) hr
    rw [mul_one] at h2
    exact h2

theorem infPt_coord_lower' (c : Child b) {j n : TreeN} (h : PathLE (succ j) n) :
    infW j ≤ realize (infPt c n) (chainW c (succ j)) := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le h
  rw [hk, TreeN.add_comm]
  exact infPt_coord_lower c j k

/-- A finitely supported candidate vanishes on a sufficiently deep chain edge. -/
theorem realize_deep_zero (c : Child b) (p : BaryPt b) :
    realize p (chainW c (succ (maxDepth (realizePot p).supp))) = 𝟘 :=
  (realizePot p).vanish _ fun h => by
    have e := depth_le_maxDepth _ _ h
    rw [depth_chainW] at e
    exact TreeN.not_lt_of_le e (TreeN.lt_succ_self _)

/-- Every late term of the sequence stays at a fixed positive distance from any given finitely
supported rational point. -/
theorem infPt_far (c : Child b) (p : BaryPt b) {n : TreeN}
    (hn : PathLE (succ (maxDepth (realizePot p).supp)) n) :
    infW (maxDepth (realizePot p).supp) ≤ bdist (infPt c n) p := by
  have hd := abs_realize_sub_le (infPt c n) p (chainW c (succ (maxDepth (realizePot p).supp)))
  rw [realize_deep_zero c p, neg_zero, add_zero, abs_of_zero_le (realize_nonneg _ _)] at hd
  exact le_trans (infPt_coord_lower' c hn) hd

/-- **No finitely supported limit (§12).**  The Cauchy sequence `n ↦ [infPt c n]` has no limit in
the extensional rational barycentric space. -/
theorem infPt_no_limit (c : Child b) :
    ¬ ∃ x : BaryPtE b, ∀ k, ∃ N : TreeN, ∀ n, PathLE N n →
      bdistE (BaryPtE.mk (infPt c n)) x ≤ eps k := by
  intro ⟨x, hx⟩
  revert hx
  induction x using Quot.ind with | mk p => ?_
  intro hx
  obtain ⟨k, hk⟩ := exists_eps_lt (infW_pos (maxDepth (realizePot p).supp))
  obtain ⟨N, hN⟩ := hx k
  have h1 := infPt_far c p (TreeN.le_maxN_right N (succ (maxDepth (realizePot p).supp)))
  have h2 : bdist (infPt c (TreeN.maxN N (succ (maxDepth (realizePot p).supp)))) p ≤ eps k :=
    hN _ (TreeN.le_maxN_left _ _)
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans h1 h2) hk)

/-! ## §20. Separated ray families near the root vertex -/

/-- The ray weight `eps (k+1) · eps m`. -/
def rayW (k m : TreeN) : QStar := eps (succ k) * eps m

theorem rayW_nonneg (k m : TreeN) : 𝟘 ≤ rayW k m := mul_nonneg (eps_nonneg _) (eps_nonneg _)

theorem rayW_le_one (k m : TreeN) : rayW k m ≤ 𝟙 :=
  le_trans (le_trans (mul_le_mul_of_nonneg_left (eps_nonneg _) (eps_le_one _))
    (le_of_eq (mul_one _))) (eps_le_one _)

/-- **The ray points** `q_m = (1 − s_m) δ_root + s_m δ_{c^(2^m)}`, `s_m · 2^m = eps (k+1)`. -/
def rayPt (c : Child b) (k m : TreeN) : BaryPt b :=
  mixPt (vertexPt []) (vertexPt (chainW c (twoPow m))) (rayW k m) (rayW_nonneg k m) (rayW_le_one k m)

/-- **L1.** Every ray point is at distance exactly `eps (k+1)` from the root vertex. -/
theorem rayPt_dist_root (c : Child b) (k m : TreeN) :
    bdist (vertexPt []) (rayPt c k m) = eps (succ k) := by
  unfold rayPt
  rw [bdist_mix, bdist_root_chain]
  show eps (succ k) * eps m * natCast (twoPow m) = eps (succ k)
  rw [mul_assoc, mul_comm (eps m), natCast_twoPow_mul_eps, mul_one]

theorem realize_rayPt (c : Child b) (k m : TreeN) (e : Word (Child b)) :
    realize (rayPt c k m) e = rayW k m * ecoord (chainW c (twoPow m)) e := by
  unfold rayPt
  rw [realize_mix, realize_root, mul_zero, zero_add, realize_vertex, xcoord_fn]

/-- The chain edges `c^(i'+1+B)` for `i' < i`. -/
def rangeW (c : Child b) (B : TreeN) : TreeN → List (Word (Child b))
  | [] => []
  | _ :: i => chainW c (succ i + B) :: rangeW c B i

theorem mem_rangeW (c : Child b) (B : TreeN) {x : Word (Child b)} : (i : TreeN) →
    InL x (rangeW c B i) → ∃ i', PathLT i' i ∧ x = chainW c (succ i' + B)
  | [], h => h.elim
  | u :: i, h => by
    rw [succ_eq_cons]
    cases h with
    | inl e => exact ⟨i, TreeN.lt_succ_self i, e⟩
    | inr h =>
      obtain ⟨i', hi', e⟩ := mem_rangeW c B i h
      exact ⟨i', TreeN.lt_trans hi' (TreeN.lt_succ_self i), e⟩

theorem nodup_rangeW (c : Child b) (B : TreeN) : (i : TreeN) → NodupL (rangeW c B i)
  | [] => trivial
  | _ :: i => ⟨fun h => by
      obtain ⟨i', hi', e⟩ := mem_rangeW c B i h
      have e2 := TreeN.add_right_cancel (chainW_injective c _ _ e)
      rw [List.cons.inj e2 |>.2] at hi'
      exact TreeN.lt_irrefl _ hi', nodup_rangeW c B i⟩

theorem sumL_rangeW_const (c : Child b) (B : TreeN) (s : QStar) : (i : TreeN) →
    sumL (rangeW c B i) (fun _ => s) = natCast i * s
  | [] => by rw [natCast_nil, zero_mul]; rfl
  | u :: i => by
    show s + sumL (rangeW c B i) (fun _ => s) = natCast (u :: i) * s
    rw [sumL_rangeW_const c B s i, natCast_cons, right_distrib, one_mul]

/-- **L2. Uniform separation** of the ray family: `bdist (q_n) (q_{m'+1}) ≥ eps (k+2)` for
`n ≤ m'`. -/
theorem rayPt_separated_le (c : Child b) (k : TreeN) {n m' : TreeN} (h : PathLE n m') :
    eps (succ (succ k)) ≤ bdist (rayPt c k n) (rayPt c k (succ m')) := by
  refine le_trans (le_of_eq ?_) (sumL_le_bdist _ _ (nodup_rangeW c (twoPow m') (twoPow m')))
  rw [sumL_congr (g := fun _ => rayW k (succ m')) (fun x hx => by
      obtain ⟨i, hi, e⟩ := mem_rangeW c _ _ hx
      have hE : ecoord (chainW c (twoPow (succ m'))) (chainW c (succ i + twoPow m')) = 𝟙 :=
        ecoord_chain_le c (TreeN.add_le_add_right _ (TreeN.succ_le_of_lt hi))
      rw [e, realize_rayPt, realize_rayPt,
        ecoord_zero_of_depth_lt (u := chainW c (twoPow n)) (by
          rw [depth_chainW, depth_chainW]
          exact TreeN.lt_of_le_of_lt (TreeN.le_trans (twoPow_le h) (TreeN.le_add_left _ i))
            (TreeN.lt_succ_self _)),
        hE,
        mul_zero, zero_add, mul_one, abs_neg, abs_of_zero_le (rayW_nonneg _ _)]),
    sumL_rangeW_const]
  show eps (succ (succ k)) = natCast (twoPow m') * (eps (succ k) * eps (TreeN.one + m'))
  rw [eps_add, mul_left_comm, mul_left_comm (natCast _), natCast_twoPow_mul_eps, mul_one,
    mul_comm, ← eps_add]
  rfl

/-- **L2 (symmetric form)**: distinct ordered indices `n < m` give distance `≥ eps (k+2)`. -/
theorem rayPt_separated (c : Child b) (k : TreeN) {n m : TreeN} (h : PathLT n m) :
    eps (succ (succ k)) ≤ bdist (rayPt c k n) (rayPt c k m) := by
  obtain ⟨d, hd⟩ := TreeN.exists_of_le (TreeN.succ_le_of_lt h)
  rw [hd]
  exact rayPt_separated_le c k (TreeN.le_add_right n d)

/-- **A constructive pigeonhole principle** for `TreeN`-indexed families in a finite list (no
decidability of `R` is assumed). -/
theorem pigeonhole_treeN {X : Type} : (l : List X) → (R : TreeN → X → Prop) →
    (∀ n m y, R n y → R m y → n = m) → (∀ n, ∃ y, InL y l ∧ R n y) → False
  | [], _, _, H => by
    obtain ⟨_, hy, _⟩ := H TreeN.zero
    exact hy
  | y :: l, R, hR, H => by
    have em : ¬¬ ((∃ n, R n y) ∨ ¬ ∃ n, R n y) := fun h => h (Or.inr fun hp => h (Or.inl hp))
    apply em
    intro hc
    cases hc with
    | inr hn =>
      refine pigeonhole_treeN l R hR fun n => ?_
      obtain ⟨z, hz, hRz⟩ := H n
      cases hz with
      | inl e => exact (hn ⟨n, by rw [← e]; exact hRz⟩).elim
      | inr hz => exact ⟨z, hz, hRz⟩
    | inl hp =>
      obtain ⟨n0, h0⟩ := hp
      refine pigeonhole_treeN l (fun n z => R (succ n + n0) z)
        (fun n m z h1 h2 => List.cons.inj (TreeN.add_right_cancel (hR _ _ z h1 h2)) |>.2)
        fun n => ?_
      obtain ⟨z, hz, hRz⟩ := H (succ n + n0)
      cases hz with
      | inl e =>
        rw [e] at hRz
        have e2 := hR _ _ y hRz h0
        exact (TreeN.lt_irrefl n0 (by
          have hlt : PathLT n0 (succ n + n0) :=
            TreeN.lt_of_le_of_lt (TreeN.le_add_left n0 n) (TreeN.lt_succ_self _)
          rw [e2] at hlt
          exact hlt)).elim
      | inr hz => exact ⟨z, hz, hRz⟩

/-- Total boundedness of a set of extensional rational points (finite `eps j`-nets given by
explicit lists). -/
def TotallyBoundedE (S : BaryPtE b → Prop) : Prop :=
  ∀ j : TreeN, ∃ l : List (BaryPtE b), ∀ x, S x → ∃ y, InL y l ∧ bdistE y x < eps j

/-- The ray points lie in the metric ball of radius `eps k` around the root vertex. -/
theorem rayPt_mem_ball (c : Child b) (k m : TreeN) :
    bdistE (BaryPtE.mk (vertexPt [])) (BaryPtE.mk (rayPt c k m)) < eps k := by
  show bdist (vertexPt []) (rayPt c k m) < eps k
  rw [rayPt_dist_root]
  exact eps_succ_lt k

/-- Two ray points within `eps (k+3)` of a common point have the same index. -/
theorem rayPt_index_eq (c : Child b) (k : TreeN) {n m : TreeN} (y : BaryPtE b)
    (hn : bdistE y (BaryPtE.mk (rayPt c k n)) < eps (succ (succ (succ k))))
    (hm : bdistE y (BaryPtE.mk (rayPt c k m)) < eps (succ (succ (succ k)))) : n = m := by
  have key : ∀ {n m : TreeN}, bdistE y (BaryPtE.mk (rayPt c k n)) < eps (succ (succ (succ k))) →
      bdistE y (BaryPtE.mk (rayPt c k m)) < eps (succ (succ (succ k))) → ¬ PathLT n m := by
    intro n m hn hm hlt
    have t1 : bdistE (BaryPtE.mk (rayPt c k n)) (BaryPtE.mk (rayPt c k m)) ≤
        bdistE (BaryPtE.mk (rayPt c k n)) y + bdistE y (BaryPtE.mk (rayPt c k m)) :=
      (baryDistE b).tri (BaryPtE.mk (rayPt c k n)) y (BaryPtE.mk (rayPt c k m))
    have s1 : bdistE (BaryPtE.mk (rayPt c k n)) y = bdistE y (BaryPtE.mk (rayPt c k n)) :=
      (baryDistE b).symm (BaryPtE.mk (rayPt c k n)) y
    rw [s1] at t1
    have h1 : bdistE (BaryPtE.mk (rayPt c k n)) (BaryPtE.mk (rayPt c k m)) <
        eps (succ (succ k)) := by
      rw [← eps_succ_add (succ (succ k))]
      exact lt_of_le_of_lt t1 (add_lt_add_of_lt_of_le hn (le_of_lt hm))
    exact lt_irrefl _ (lt_of_le_of_lt (rayPt_separated c k hlt) h1)
  cases TreeN.le_or_lt n m with
  | inl h =>
    cases TreeN.le_or_lt m n with
    | inl h' => exact TreeN.le_antisymm h h'
    | inr h' => exact (key hn hm h').elim
  | inr h => exact (key hm hn h).elim

/-- **L3/L4. No rational metric ball around the root vertex is totally bounded** (arity `≥ 1`):
for every radius `eps k` the ray family `rayPt c k` is an infinite `eps (k+2)`-separated family
inside the ball. -/
theorem ball_not_totallyBounded (c : Child b) (k : TreeN) :
    ¬ TotallyBoundedE (fun x => bdistE (BaryPtE.mk (vertexPt ([] : Word (Child b)))) x < eps k) := by
  intro H
  obtain ⟨l, hl⟩ := H (succ (succ (succ k)))
  exact pigeonhole_treeN l (fun n y => bdistE y (BaryPtE.mk (rayPt c k n)) <
      eps (succ (succ (succ k)))) (fun n m y hn hm => rayPt_index_eq c k y hn hm)
    fun n => hl _ (rayPt_mem_ball c k n)

end SComplex

end LocalStar

end
