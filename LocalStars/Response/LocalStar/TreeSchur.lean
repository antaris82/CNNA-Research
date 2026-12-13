module

public import LocalStar.TreeDirichlet

@[expose] public section

/-!
# Task 03 — C9–C10. Schur elimination on a finite subtree and order independence

Matrices are functions `Word (Child b) → Word (Child b) → QStar` on the ambient addressed carrier.

* `schurStep K v` — one Schur (Gaussian) elimination of `v`:
  `K'(x, y) = K(x, y) − K(x, v) K(v, y) / K(v, v)`; `schurSeq K l` — eliminate along the list `l`.
* `dtn_pivot_pos` — **unconditional pivot positivity**: when the terminal vertex `v` is removed
  from a terminal set `S` (some other terminal remaining), the pivot `Λ_S(v, v)` is `> 0`
  (it is the energy of the harmonic extension of `δ_v`; grounded-energy argument).
* `dtn_schur_step` — **semantic Schur step**: `Λ_{S \ {v}} = schurStep Λ_S v`, entrywise on the
  whole ambient carrier (the eliminated row and column become zero).
  `harm_step_invariance`, `energy_step_invariance` — the harmonic extension and the boundary
  energy are unchanged by the step.
* `ValidSchedule T B l` — `l` is a duplicate-free enumeration of exactly the interior vertices.
* `schur_eq_dtn` — **iterated Schur complement = direct DtN**: for every valid schedule,
  `schurSeq L_T l = Λ_B` entrywise, on the same labelled carrier; `schur_order_independent` —
  **any two valid elimination orders give the same response**; `schur_pivots_pos` — every pivot
  met along any valid schedule is `> 0` (no pivot hypothesis is assumed);
  `schur_empty_interior` — with `I = ∅`, the response is `L_T`.
* Two-terminal effective resistance (item 12, partial): `effR`, `effR_measured` (it is the
  voltage drop of every grounded unit-current experiment), `effR_pos`, `effR_preserved` (any
  intermediate Schur reduction retaining `p, q` gives the same two-terminal response).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- Matrices on the ambient addressed carrier. -/
abbrev WOp (b : TreeN) : Type := Word (Child b) → Word (Child b) → QStar

/-- One Schur elimination of the vertex `v` (pivot `K v v`). -/
def schurStep (K : WOp b) (v : Word (Child b)) : WOp b :=
  fun x y => K x y + -(K x v * K v y * inv (K v v))

/-- Successive Schur eliminations along a list. -/
def schurSeq : WOp b → List (Word (Child b)) → WOp b
  | K, [] => K
  | K, v :: l => schurSeq (schurStep K v) l

theorem schurSeq_congr : ∀ (l : List (Word (Child b))) {K K' : WOp b}, (∀ x y, K x y = K' x y) →
    ∀ x y, schurSeq K l x y = schurSeq K' l x y
  | [], _, _, h => h
  | _ :: l, _, _, h => schurSeq_congr l (fun x y => by unfold schurStep; rw [h, h, h, h])

/-- Solving one linear equation with a nonzero coefficient. -/
theorem solve_lin {a t p : QStar} (hp : p ≠ 𝟘) (h : a + t * p = 𝟘) : t = -(a * inv p) := by
  have h1 : t * p = -a := by
    rw [add_comm] at h
    exact add_eq_zero_iff_eq_neg h
  rw [← neg_mul, ← h1, mul_assoc, mul_inv_self hp, mul_one]

/-- **Pivot positivity.** Removing a terminal vertex `v` from `S` while another terminal stays,
the pivot `Λ_S(v, v)` is strictly positive. -/
theorem dtn_pivot_pos (T : FTree b) {S S' : Word (Child b) → Bool} {v : Word (Child b)}
    (hv : InL v T.verts) (hSv : S v = true) (hS'v : S' v = false)
    (hSS' : ∀ z, InL z T.verts → z ≠ v → S z = S' z) (hB' : BNonempty T S') :
    𝟘 < dtnMat T S v v := by
  obtain ⟨g, hg, hgS'⟩ := hB'
  have hgv : g ≠ v := fun e => by rw [e, hS'v] at hgS'; exact nomatch hgS'
  have hB : BNonempty T S := ⟨v, hv, hSv⟩
  exact pivot_pos T hv hSv hg ((hSS' g hg hgv).trans hgS') hgv (harm_spec T hB (pt v))

/-- **The semantic Schur step**: eliminating the terminal vertex `v` from the DtN response of
`S` gives the DtN response of `S' = S \ {v}`, entrywise on the whole ambient carrier. -/
theorem dtn_schur_step (T : FTree b) {S S' : Word (Child b) → Bool} {v : Word (Child b)}
    (hv : InL v T.verts) (hSv : S v = true) (hS'v : S' v = false)
    (hSS' : ∀ z, InL z T.verts → z ≠ v → S z = S' z) (hB' : BNonempty T S') (x y : Word (Child b)) :
    dtnMat T S' x y = schurStep (dtnMat T S) v x y := by
  have hB : BNonempty T S := ⟨v, hv, hSv⟩
  have hp := ne_zero_of_pos (dtn_pivot_pos T hv hSv hS'v hSS' hB')
  unfold schurStep
  cases in_cases T S' y with
  | inr hy =>
    rw [dtnMat_col_zero T hB' hy]
    match decEq y v with
    | isTrue e =>
      rw [e, mul_assoc, mul_inv_self hp, mul_one, add_neg_cancel]
    | isFalse ne =>
      have hyS : InL y T.verts → S y = false := fun h => (hSS' y h ne).trans (hy h)
      rw [dtnMat_col_zero T hB hyS, dtnMat_col_zero T hB hyS, mul_zero, zero_mul, neg_zero, add_zero]
  | inl hy =>
    have hyv : y ≠ v := fun e => by rw [e, hS'v] at hy; exact nomatch hy.2
    have hs := harm_spec T hB' (pt y)
    have hU : IsHarm T S (harm T S' (pt y)) (harm T S' (pt y)) :=
      ⟨fun _ _ _ => rfl, fun z hz hb => hs.2 z hz (by
        have hzv : z ≠ v := fun e => by rw [e, hSv] at hb; exact nomatch hb
        rw [← hSS' z hz hzv]; exact hb)⟩
    have key : ∀ x', actT T (harm T S' (pt y)) x' =
        dtnMat T S x' y + harm T S' (pt y) v * dtnMat T S x' v := by
      intro x'
      rw [← dtn_eq_of_harm T hB hU, dtn_repr T hB,
        sumL_congr (g := fun z => pt y z * dtnMat T S x' z +
          pt v z * (harm T S' (pt y) v * dtnMat T S x' z)) (fun z hz => by
          show ind (S z) * (harm T S' (pt y) z * dtnMat T S x' z) = pt y z * dtnMat T S x' z +
            pt v z * (harm T S' (pt y) v * dtnMat T S x' z)
          match decEq z v with
          | isTrue e => rw [e, hSv, ind_true, one_mul, pt_ne hyv.symm, zero_mul, zero_add, pt_self, one_mul]
          | isFalse ne =>
            rw [pt_ne ne, zero_mul, add_zero, hSS' z hz ne]
            cases hb : S' z with
            | true => rw [hs.1 z hz hb, ind_true, one_mul]
            | false =>
              have hzy : z ≠ y := fun e => by rw [e, hy.2] at hb; exact nomatch hb
              rw [ind_false, zero_mul, pt_ne hzy, zero_mul]),
        sumL_add, sumL_pt_mem T.nodup hy.1, sumL_pt_mem T.nodup hv]
    have h0 : dtnMat T S v y + harm T S' (pt y) v * dtnMat T S v v = 𝟘 := by
      rw [← key v]
      exact hs.2 v hv hS'v
    have ht := solve_lin hp h0
    show actT T (harm T S' (pt y)) x = _
    rw [key x, ht, neg_mul, mul_comm (dtnMat T S v y * inv (dtnMat T S v v)), ← mul_assoc]

/-- The harmonic extension is unchanged by the step: extending first to `S` and then harmonically
gives the extension from `S'`. -/
theorem harm_step_invariance (T : FTree b) {S S' : Word (Child b) → Bool} (hB' : BNonempty T S')
    (hsub : ∀ z, InL z T.verts → S' z = true → S z = true) (f : Word (Child b) → QStar) :
    ∀ x, InL x T.verts → harm T S (harm T S' f) x = harm T S' f x := by
  have hB : BNonempty T S := match hB' with | ⟨g, hg, hgB⟩ => ⟨g, hg, hsub g hg hgB⟩
  refine harm_eq T hB ⟨fun _ _ _ => rfl, fun z hz hb => (harm_spec T hB' f).2 z hz ?_⟩
  cases e : S' z with
  | false => rfl
  | true => rw [hsub z hz e] at hb; exact nomatch hb

theorem energyT_congr_fun (T : FTree b) {U U' : Word (Child b) → QStar}
    (h : ∀ y, InL y T.verts → U y = U' y) : energyT T U = energyT T U' :=
  sumL_congr fun e he => by
    show (U e.child + -U e.parent) * (U e.child + -U e.parent) =
      (U' e.child + -U' e.parent) * (U' e.child + -U' e.parent)
    rw [h _ (edge_child_mem he), h _ (edge_parent_mem he)]

/-- The boundary energy is unchanged by the step (both equal the energy of the extension). -/
theorem energy_step_invariance (T : FTree b) {S S' : Word (Child b) → Bool} (hB' : BNonempty T S')
    (hsub : ∀ z, InL z T.verts → S' z = true → S z = true) (f : Word (Child b) → QStar) :
    sumL T.verts (fun x => ind (S' x) * (f x * dtn T S' f x)) =
      sumL T.verts (fun x => ind (S x) * (harm T S' f x * dtn T S (harm T S' f) x)) := by
  have hB : BNonempty T S := match hB' with | ⟨g, hg, hgB⟩ => ⟨g, hg, hsub g hg hgB⟩
  rw [dtn_energy T hB', dtn_energy T hB]
  exact (energyT_congr_fun T (harm_step_invariance T hB' hsub f)).symm

/-! ## Iterated elimination -/

/-- Add the listed vertices to the terminal set. -/
def addL (B : Word (Child b) → Bool) (l : List (Word (Child b))) : Word (Child b) → Bool :=
  fun x => B x || memB x l

/-- **Iterated Schur reduction of DtN responses.** Eliminating, in the listed order, interior
vertices `l` that were temporarily retained gives the response of `B`. -/
theorem schurSeq_dtn (T : FTree b) : ∀ (l : List (Word (Child b))) (B : Word (Child b) → Bool),
    NodupL l → (∀ v, InL v l → InL v T.verts ∧ B v = false) → BNonempty T B →
    ∀ x y, schurSeq (dtnMat T (addL B l)) l x y = dtnMat T B x y
  | [], B, _, _, hB => fun x y =>
    (dtnMat_congr_B T (B := B) hB (fun z _ => by
      show B z = (B z || false)
      cases B z <;> rfl) x y).symm
  | v :: l, B, hnd, hl, hB => by
    obtain ⟨hv, hBv⟩ := hl v (Or.inl rfl)
    have hvl : memB v l = false := memB_false hnd.1
    have hS'v : addL B l v = false := by
      show (B v || memB v l) = false
      rw [hBv, hvl]
      rfl
    have hSv : addL B (v :: l) v = true := by
      show (B v || (decide (v = v) || memB v l)) = true
      rw [decide_eq_true rfl]
      cases B v <;> rfl
    have hSS' : ∀ z, InL z T.verts → z ≠ v → addL B (v :: l) z = addL B l z := fun z _ hz => by
      show (B z || (decide (z = v) || memB z l)) = (B z || memB z l)
      rw [decide_eq_false hz]
      rfl
    have hB' : BNonempty T (addL B l) := match hB with
      | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g l) = true; rw [hgB]; rfl⟩
    intro x y
    show schurSeq (schurStep (dtnMat T (addL B (v :: l))) v) l x y = _
    rw [schurSeq_congr l (K' := dtnMat T (addL B l))
      (fun x y => (dtn_schur_step T hv hSv hS'v hSS' hB' x y).symm)]
    exact schurSeq_dtn T l B hnd.2 (fun u hu => hl u (Or.inr hu)) hB x y

/-- A **valid elimination schedule**: a duplicate-free enumeration of exactly the interior
vertices `I = V \ B`. -/
def ValidSchedule (T : FTree b) (B : Word (Child b) → Bool) (l : List (Word (Child b))) : Prop :=
  NodupL l ∧ ∀ x, InL x l ↔ (InL x T.verts ∧ B x = false)

theorem addL_full (T : FTree b) {B : Word (Child b) → Bool} {l : List (Word (Child b))}
    (hl : ValidSchedule T B l) : ∀ x, InL x T.verts → addL B l x = true := by
  intro x hx
  show (B x || memB x l) = true
  cases hb : B x with
  | true => rfl
  | false => rw [memB_true ((hl.2 x).mpr ⟨hx, hb⟩)]; rfl

/-- **Main theorem (C10)**: for every valid schedule of interior eliminations, the iterated Schur
complement of the assembled Kirchhoff operator `L_T` equals the directly defined harmonic DtN
response `Λ_B`, entrywise on the same labelled carrier (no additional retained vertex). -/
theorem schur_eq_dtn (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {l : List (Word (Child b))} (hl : ValidSchedule T B l) (x y : Word (Child b)) :
    schurSeq (lapT T) l x y = dtnMat T B x y := by
  rw [schurSeq_congr l (K' := dtnMat T (addL B l))
    (fun x y => (dtnMat_full T (addL_full T hl) x y).symm)]
  exact schurSeq_dtn T l B hl.1 (fun v hv => (hl.2 v).mp hv) hB x y

/-- **Order independence**: any two valid elimination orders of the same interior produce the
same labelled-terminal response. -/
theorem schur_order_independent (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {l₁ l₂ : List (Word (Child b))} (h₁ : ValidSchedule T B l₁) (h₂ : ValidSchedule T B l₂)
    (x y : Word (Child b)) : schurSeq (lapT T) l₁ x y = schurSeq (lapT T) l₂ x y := by
  rw [schur_eq_dtn T hB h₁, schur_eq_dtn T hB h₂]

/-- With empty interior the (empty) schedule returns `L_T` itself, which is the DtN response. -/
theorem schur_empty_interior (T : FTree b) {B : Word (Child b) → Bool}
    (hfull : ∀ x, InL x T.verts → B x = true) (x y : Word (Child b)) :
    schurSeq (lapT T) [] x y = dtnMat T B x y :=
  (dtnMat_full T hfull x y).symm

theorem nodup_appL_parts {α : Type} : (p m : List α) → NodupL (appL p m) →
    NodupL p ∧ NodupL m ∧ ∀ a, InL a p → ¬ InL a m
  | [], _, h => ⟨trivial, h, fun _ h => h.elim⟩
  | x :: p, m, h => by
    obtain ⟨h1, h2, h3⟩ := nodup_appL_parts p m h.2
    refine ⟨⟨fun hx => h.1 (inL_appL_left m hx), h1⟩, h2, fun a ha hm => ?_⟩
    cases ha with
    | inl e => rw [e] at hm; exact h.1 (inL_appL_right p hm)
    | inr ha => exact h3 a ha hm

/-- **Every pivot met along a valid schedule is strictly positive**: in the schedule
`p ++ v :: q`, the pivot at `v` after eliminating `p` is `> 0`.  No pivot hypothesis is
assumed; positivity follows from the grounded-energy argument. -/
theorem schur_pivots_pos (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {p q : List (Word (Child b))} {v : Word (Child b)} (hl : ValidSchedule T B (appL p (v :: q))) :
    𝟘 < schurSeq (lapT T) p v v := by
  obtain ⟨hnp, hnm, hdisj⟩ := nodup_appL_parts p (v :: q) hl.1
  have hmem : ∀ u, InL u (appL p (v :: q)) → InL u T.verts ∧ B u = false := fun u hu => (hl.2 u).mp hu
  have hv := hmem v (inL_appL_right p (Or.inl rfl))
  let B' := addL B (v :: q)
  have hfull : ∀ x, InL x T.verts → addL B' p x = true := by
    intro x hx
    show (B x || (decide (x = v) || memB x q) || memB x p) = true
    cases hb : B x with
    | true => rfl
    | false =>
      have hxl := (hl.2 x).mpr ⟨hx, hb⟩
      cases inL_appL_cases p (v :: q) hxl with
      | inl h => rw [memB_true h]; cases (decide (x = v) || memB x q) <;> rfl
      | inr h =>
        cases h with
        | inl e => rw [decide_eq_true e]; rfl
        | inr h => rw [memB_true h]; cases decide (x = v) <;> rfl
  have hB'p : ∀ u, InL u p → InL u T.verts ∧ B' u = false := fun u hu => by
    obtain ⟨h1, h2⟩ := hmem u (inL_appL_left _ hu)
    refine ⟨h1, ?_⟩
    show (B u || memB u (v :: q)) = false
    rw [h2, memB_false (hdisj u hu)]
    rfl
  have hB' : BNonempty T B' := match hB with
    | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g (v :: q)) = true; rw [hgB]; rfl⟩
  rw [schurSeq_congr p (K' := dtnMat T (addL B' p)) (fun x y => (dtnMat_full T hfull x y).symm),
    schurSeq_dtn T p B' hnp hB'p hB']
  have hvq : memB v q = false := memB_false hnm.1
  refine dtn_pivot_pos T (S' := addL B q) hv.1 ?_ ?_ (fun z _ hz => ?_) ?_
  · show (B v || (decide (v = v) || memB v q)) = true
    rw [decide_eq_true rfl]
    cases B v <;> rfl
  · show (B v || memB v q) = false
    rw [hv.2, hvq]
    rfl
  · show (B z || (decide (z = v) || memB z q)) = (B z || memB z q)
    rw [decide_eq_false hz]
    rfl
  · exact match hB with
      | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g q) = true; rw [hgB]; rfl⟩

/-! ## Two-terminal effective resistance (item 12, partial) -/

/-- The two-terminal set `{p, q}`. -/
def pairB (p q : Word (Child b)) : Word (Child b) → Bool := fun x => decide (x = p) || decide (x = q)

/-- The two-port conductance: the pivot of the two-terminal DtN response. -/
def effG (T : FTree b) (p q : Word (Child b)) : QStar := dtnMat T (pairB p q) p p

/-- **Effective resistance** between two terminals: the inverse two-port conductance. -/
def effR (T : FTree b) (p q : Word (Child b)) : QStar := inv (effG T p q)

theorem pairB_p (p q : Word (Child b)) : pairB p q p = true := by
  show (decide (p = p) || decide (p = q)) = true
  rw [decide_eq_true rfl]
  rfl

theorem pairB_q (p q : Word (Child b)) : pairB p q q = true := by
  show (decide (q = p) || decide (q = q)) = true
  rw [decide_eq_true (rfl : q = q)]
  cases decide (q = p) <;> rfl

theorem pairB_other {p q x : Word (Child b)} (hp : x ≠ p) (hq : x ≠ q) : pairB p q x = false := by
  show (decide (x = p) || decide (x = q)) = false
  rw [decide_eq_false hp, decide_eq_false hq]
  rfl

/-- The two-port conductance is strictly positive. -/
theorem effG_pos (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) : 𝟘 < effG T p q := by
  refine dtn_pivot_pos T (S' := fun x => decide (x = q)) hp (pairB_p p q) (decide_eq_false hpq)
    (fun z _ hz => ?_) ⟨q, hq, decide_eq_true rfl⟩
  show (decide (z = p) || decide (z = q)) = decide (z = q)
  rw [decide_eq_false hz]
  rfl

theorem effR_pos (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) : 𝟘 < effR T p q :=
  inv_pos (effG_pos T hp hq hpq)

/-- A sum over `V` of a function supported on two distinct vertices. -/
theorem sumL_two (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) {g : Word (Child b) → QStar} (hg : ∀ y, InL y T.verts → y ≠ p → y ≠ q → g y = 𝟘) :
    sumL T.verts g = g p + g q := by
  rw [sumL_congr (g := fun y => pt p y * g p + pt q y * g q) (fun y hy => by
    show g y = pt p y * g p + pt q y * g q
    match decEq y p with
    | isTrue e => rw [e, pt_self, pt_ne hpq, one_mul, zero_mul, add_zero]
    | isFalse ne =>
      match decEq y q with
      | isTrue e => rw [e, pt_self, pt_ne (fun h => hpq h.symm), one_mul, zero_mul, zero_add]
      | isFalse ne' => rw [pt_ne ne, pt_ne ne', zero_mul, zero_mul, add_zero, hg y hy ne ne']),
    sumL_add, sumL_pt_mem T.nodup hp, sumL_pt_mem T.nodup hq]

/-- The two-terminal response is `g [[1, −1], [−1, 1]]`: off-diagonal entry. -/
theorem dtnMat_pair_pq (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) : dtnMat T (pairB p q) p q = -effG T p q := by
  have hB : BNonempty T (pairB p q) := ⟨p, hp, pairB_p p q⟩
  have h := dtnMat_row_sum T hB p
  rw [sumL_two T hp hq hpq (fun y _ h1 h2 =>
    dtnMat_col_zero T hB (fun _ => pairB_other h1 h2) p)] at h
  rw [add_comm] at h
  exact add_eq_zero_iff_eq_neg h

/-- **Measured effective resistance**: in every grounded unit-current experiment (current `+1`
injected at `p`, `−1` at `q`, zero elsewhere, `U q = 0`), the voltage drop is `effR`. -/
theorem effR_measured (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) {U : Word (Child b) → QStar}
    (hJ : ∀ x, InL x T.verts → actT T U x = pt p x + -pt q x) (hg : U q = 𝟘) :
    U p + -U q = effR T p q := by
  have hB : BNonempty T (pairB p q) := ⟨p, hp, pairB_p p q⟩
  have hU : IsHarm T (pairB p q) U U := ⟨fun _ _ _ => rfl, fun x hx hb => by
    have h1 : x ≠ p := fun e => by rw [e, pairB_p] at hb; exact nomatch hb
    have h2 : x ≠ q := fun e => by rw [e, pairB_q] at hb; exact nomatch hb
    rw [hJ x hx, pt_ne h1, pt_ne h2, neg_zero, add_zero]⟩
  have h := dtn_eq_of_harm T hB hU p
  rw [dtn_repr' T hB, hJ p hp, pt_self, pt_ne hpq, neg_zero, add_zero,
    sumL_two T hp hq hpq (fun y _ h1 h2 => by
      rw [dtnMat_col_zero T hB (fun _ => pairB_other h1 h2) p, zero_mul]), hg, mul_zero,
    add_zero] at h
  rw [hg, neg_zero, add_zero]
  exact eq_inv_mul_of_mul_eq (ne_zero_of_pos (effG_pos T hp hq hpq)) h |>.trans (mul_one _)

/-- **Existence of the grounded unit-current experiment** (so `effR_measured` is not vacuous). -/
theorem unit_experiment_exists (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) (hpq : p ≠ q) : ∃ U : Word (Child b) → QStar,
      (∀ x, InL x T.verts → actT T U x = pt p x + -pt q x) ∧ U q = 𝟘 := by
  have hB : BNonempty T (pairB p q) := ⟨p, hp, pairB_p p q⟩
  have hG := ne_zero_of_pos (effG_pos T hp hq hpq)
  let f : Word (Child b) → QStar := fun x => effR T p q * pt p x
  have hs := harm_spec T hB f
  have hsum : ∀ x, dtn T (pairB p q) f x = dtnMat T (pairB p q) x p * effR T p q := fun x => by
    rw [dtn_repr' T hB, sumL_two T hp hq hpq (fun y _ h1 h2 => by
      rw [dtnMat_col_zero T hB (fun _ => pairB_other h1 h2) x, zero_mul])]
    show dtnMat T (pairB p q) x p * (effR T p q * pt p p) +
      dtnMat T (pairB p q) x q * (effR T p q * pt p q) = _
    rw [pt_self, pt_ne (fun h => hpq h.symm), mul_one, mul_zero, mul_zero, add_zero]
  refine ⟨harm T (pairB p q) f, fun x hx => ?_, ?_⟩
  · match decEq x p with
    | isTrue e =>
      rw [e]
      show dtn T (pairB p q) f p = _
      rw [hsum p, pt_self, pt_ne hpq, neg_zero, add_zero]
      exact mul_inv_self hG
    | isFalse ne =>
      match decEq x q with
      | isTrue e =>
        rw [e]
        show dtn T (pairB p q) f q = _
        rw [hsum q, dtnMat_symm T hB, dtnMat_pair_pq T hp hq hpq, pt_ne (fun h => hpq h.symm),
          pt_self, zero_add, neg_mul]
        exact congrArg _ (mul_inv_self hG)
      | isFalse ne' =>
        rw [hs.2 x hx (pairB_other ne ne'), pt_ne ne, pt_ne ne', neg_zero, add_zero]
  · rw [hs.1 q hq (pairB_q p q)]
    show effR T p q * pt p q = 𝟘
    rw [pt_ne (fun h => hpq h.symm), mul_zero]

/-- **Resistance preserved by elimination**: for every valid schedule eliminating all vertices
other than `p, q`, the Schur-reduced Kirchhoff operator has pivot `1 / effR`. -/
theorem effR_preserved (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    {l : List (Word (Child b))} (hl : ValidSchedule T (pairB p q) l) :
    inv (schurSeq (lapT T) l p p) = effR T p q := by
  rw [schur_eq_dtn T ⟨p, hp, pairB_p p q⟩ hl]
  rfl

end FTree

end LocalStar
end
