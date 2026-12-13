module

public import LocalStar.ResponseGramGeometry

@[expose] public section

/-!
# Task 20 — common edge-coordinate realization and general affine independence

The existing root-path edge coordinates of `DepthGeometry` (`ecoord u e = 1` iff the primitive
edge named by its child endpoint `e` lies on the root path of `u`) realize the resistance Gram
geometry of **arbitrary** finite families of distinct words; no equal-depth hypothesis is used
and the existing equal-depth theorems are left unchanged.

* `globalR_coord` — `globalR u v` is the squared edge-coordinate distance
  `⟨x_u,x_u⟩ + ⟨x_v,x_v⟩ − 2⟨x_u,x_v⟩` (arbitrary depths);
* `dcoord o u = x_u − x_o`; `gramG_coord` — `gramG o u v = ⟨x_u − x_o, x_v − x_o⟩` on the finite
  edge carrier of every list containing `o, u, v`; `coord_overlap` — two finite carriers give the
  same value (a **common, canonical coordinate realization** of all finite terminal geometries);
* `ecoord_split` — child-sum identity `x_u(e) = [u = e] + Σ_c x_u(c :: e)` for nonroot `e`;
* `ecoord_lin_indep`, `affine_indep_general`, `dcoord_lin_indep`, `dcoord_span` — the points
  `x_u` of **any** duplicate-free finite family of words are affinely independent, and the `m − 1`
  difference vectors relative to a member `o` are linearly independent and span all differences:
  `m` distinct terminals have affine dimension exactly `m − 1`;
* `gramG_quad_eq`, `gramG_pos_def` — the reference Gram form of any duplicate-free terminal list is
  a sum of squares, and is positive definite on the nonreference coordinates.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}


/-! ## Squared-distance realization at arbitrary depths -/

theorem gcoord_self (u : Word (Child b)) : gcoord u u = depthQ u := gcoord_lca (lca_self u)

theorem gcoord_symm (u v : Word (Child b)) : gcoord u v = gcoord v u := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  rw [gcoord_lca h, gcoord_lca (lca_symm h)]

/-- **`globalR` is the squared edge-coordinate distance**, for arbitrary words (no depth
hypothesis). -/
theorem globalR_coord (u v : Word (Child b)) :
    globalR u v = gcoord u u + gcoord v v + -((𝟙 + 𝟙) * gcoord u v) := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  rw [globalR_depth h, gcoord_self, gcoord_self, gcoord_lca h]

theorem polar_coord_alg (x y z p q r : QStar) :
    inv (𝟙 + 𝟙) * (x + y + -((𝟙 + 𝟙) * p) + (x + z + -((𝟙 + 𝟙) * q)) +
      -(y + z + -((𝟙 + 𝟙) * r))) = r + -p + -q + x := by
  rw [← half_two_mul (r + -p + -q + x)]
  refine congrArg (HMul.hMul _) ?_
  rw [two_mul', two_mul', two_mul', two_mul']
  repeat rw [neg_add]
  repeat rw [neg_neg]
  rw [add_right_comm x y (-p + -p), add_right_comm x z (-q + -q),
    add_add_add_comm (x + (-p + -p)) y (x + (-q + -q)) z, add_comm (-y + -z) (r + r),
    add_add_add_comm (x + (-p + -p) + (x + (-q + -q))) (y + z) (r + r) (-y + -z),
    add_add_add_comm y z (-y) (-z), add_neg_cancel y, add_neg_cancel z, add_zero, add_zero,
    add_add_add_comm x (-p + -p) x (-q + -q), add_add_add_comm (-p) (-p) (-q) (-q),
    ← add_add_add_comm x (-p + -q) x (-p + -q),
    ← add_add_add_comm (x + (-p + -q)) r (x + (-p + -q)) r, add_comm (x + (-p + -q)) r,
    add_comm x (-p + -q), ← add_assoc r (-p + -q) x, ← add_assoc r (-p) (-q)]

/-- The reference Gram in terms of the edge-coordinate inner products. -/
theorem gramG_coord_raw (o u v : Word (Child b)) :
    gramG o u v = gcoord u v + -gcoord u o + -gcoord o v + gcoord o o := by
  unfold gramG
  rw [globalR_coord o u, globalR_coord o v, globalR_coord u v, gcoord_symm o u]
  exact polar_coord_alg _ _ _ _ _ _

/-- Difference coordinates `x_u − x_o` relative to the reference `o`. -/
def dcoord (o u e : Word (Child b)) : QStar := ecoord u e + -ecoord o e

theorem dcoord_mul (o u v e : Word (Child b)) :
    dcoord o u e * dcoord o v e = ecoord u e * ecoord v e + -(ecoord u e * ecoord o e) +
      -(ecoord o e * ecoord v e) + ecoord o e * ecoord o e := by
  unfold dcoord
  rw [right_distrib, left_distrib, left_distrib, neg_mul_neg', mul_neg, neg_mul, ← add_assoc]

/-- **Common edge-coordinate realization of the reference Gram form**: for every finite list `L`
containing `o, u` (and any `v`), `gramG o u v = Σ_{e ∈ edgeCarrier L} (x_u − x_o)(e) (x_v − x_o)(e)`. -/
theorem gramG_coord {L : List (Word (Child b))} {o u : Word (Child b)} (ho : InL o L)
    (hu : InL u L) (v : Word (Child b)) :
    gramG o u v = sumL (edgeCarrier L) (fun e => dcoord o u e * dcoord o v e) := by
  rw [sumL_congr (fun e _ => dcoord_mul o u v e), sumL_add, sumL_sub, sumL_sub,
    ← gcoord_eq_carrier hu v, ← gcoord_eq_carrier hu o, ← gcoord_eq_carrier ho v,
    ← gcoord_eq_carrier ho o]
  exact gramG_coord_raw o u v

/-- The resistance as a finite sum of squared coordinate differences. -/
theorem globalR_coord_sum {L : List (Word (Child b))} {u v : Word (Child b)} (hu : InL u L)
    (hv : InL v L) :
    globalR u v = sumL (edgeCarrier L) (fun e => dcoord v u e * dcoord v u e) := by
  rw [← gramG_coord hv hu u, gramG_diag, globalR_symm]

/-- **Overlap compatibility of coordinate realizations**: two finite lists `L₁, L₂` both
containing `o, u, v` realize the same Gram entry on their (different) finite edge carriers; the
coordinate vectors `x_u` themselves are canonical functions of the addressed word `u`. -/
theorem coord_overlap {L₁ L₂ : List (Word (Child b))} {o u : Word (Child b)} (ho₁ : InL o L₁)
    (hu₁ : InL u L₁) (ho₂ : InL o L₂) (hu₂ : InL u L₂) (v : Word (Child b)) :
    sumL (edgeCarrier L₁) (fun e => dcoord o u e * dcoord o v e) =
      sumL (edgeCarrier L₂) (fun e => dcoord o u e * dcoord o v e) := by
  rw [← gramG_coord ho₁ hu₁ v, gramG_coord ho₂ hu₂ v]

/-! ## Child-sum identity of edge indicators -/

theorem last_dec : (k : Word (Child b)) → k ≠ [] → ∃ k' c, k = appL k' [c]
  | [], h => absurd rfl h
  | [c], _ => ⟨[], c, rfl⟩
  | c :: d :: k, _ => by
    obtain ⟨k', c', e⟩ := last_dec (d :: k) (fun h => nomatch h)
    exact ⟨c :: k', c', by rw [e]; rfl⟩

theorem last_inj : (x y : Word (Child b)) → {c d : Child b} → appL x [c] = appL y [d] → c = d
  | [], [], _, _, h => (List.cons.inj h).1
  | [], _ :: _, _, _, h => nomatch appL_eq_nil (List.cons.inj h).2.symm
  | _ :: _, [], _, _, h => nomatch appL_eq_nil (List.cons.inj h).2
  | _ :: x, _ :: y, _, _, h => last_inj x y (List.cons.inj h).2

theorem appL_snoc (k e : Word (Child b)) (c : Child b) : appL (appL k [c]) e = appL k (c :: e) := by
  rw [appL_assoc]
  rfl

/-- **Child-sum identity**: for a nonroot word `e`, `x_u(e) = [u = e] + Σ_c x_u(c :: e)`. -/
theorem ecoord_split (u e : Word (Child b)) (he : e ≠ []) :
    ecoord u e = pt e u + sumC b (fun c => ecoord u (c :: e)) := by
  cases decEq u e with
  | isTrue h =>
    rw [h, ecoord_mem ((mem_sufs e e).mpr ⟨he, [], rfl⟩), pt_self]
    rw [sumC_eq_zero (fun c => ecoord_not_mem fun hm => by
      obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp hm
      exact appL_cons_ne k c e hk.symm), add_zero]
  | isFalse h =>
    rw [pt_ne h, zero_add]
    cases hm : memB e (sufs u) with
    | true =>
      obtain ⟨_, k, hk⟩ := (mem_sufs e u).mp ((memB_iff _ _).mp hm)
      have hk0 : k ≠ [] := fun e0 => h (by rw [hk, e0]; rfl)
      obtain ⟨k', c0, hk'⟩ := last_dec k hk0
      have hu : u = appL k' (c0 :: e) := by rw [hk, hk', appL_snoc]
      have hc : ∀ c, ecoord u (c :: e) = delta c0 𝟙 c := by
        intro c
        cases Child.decEq c c0 with
        | isTrue ec =>
          rw [delta_eq 𝟙 ec, ec]
          exact ecoord_mem ((mem_sufs _ _).mpr ⟨(fun h' => nomatch h'), k', hu⟩)
        | isFalse nc =>
          rw [delta_ne 𝟙 nc]
          refine ecoord_not_mem fun hm' => nc ?_
          obtain ⟨_, k2, hk2⟩ := (mem_sufs _ _).mp hm'
          have e2 : appL (appL k2 [c]) e = appL (appL k' [c0]) e := by
            rw [appL_snoc, appL_snoc, ← hk2, ← hu]
          exact last_inj k2 k' (appL_cancel_right _ _ e2)
      rw [sumC_congr hc, sumC_delta]
      exact ecoord_mem ((memB_iff _ _).mp hm)
    | false =>
      have hnm : ¬ InL e (sufs u) := (memB_false_iff _ _).mp hm
      rw [ecoord_not_mem hnm, sumC_eq_zero (fun c => ecoord_not_mem fun hm' => by
        obtain ⟨_, k2, hk2⟩ := (mem_sufs _ _).mp hm'
        exact hnm ((mem_sufs e u).mpr ⟨he, appL k2 [c], by rw [hk2, appL_snoc]⟩))]

theorem sumL_sumC {α : Type} (l : List α) (f : α → Child b → QStar) :
    sumL l (fun u => sumC b (fun c => f u c)) = sumC b (fun c => sumL l (fun u => f u c)) := by
  induction l with
  | nil => exact (sumC_zero b).symm
  | cons a l ih =>
    show sumC b (fun c => f a c) + sumL l (fun u => sumC b (fun c => f u c)) =
      sumC b (fun c => f a c + sumL l (fun u => f u c))
    rw [ih, sumC_add]

/-! ## Linear and affine independence for arbitrary distinct words -/

/-- **Linear independence of the edge coordinates of distinct nonroot words** (arbitrary depths):
a relation `Σ_u λ_u x_u = 0` over a duplicate-free list forces `λ_u = 0` at every nonroot `u`. -/
theorem ecoord_lin_indep {L : List (Word (Child b))} (hL : NodupL L) (lam : Word (Child b) → QStar)
    (h : ∀ e, sumL L (fun u => lam u * ecoord u e) = 𝟘) : ∀ u, InL u L → u ≠ [] → lam u = 𝟘 := by
  intro e he hne
  have key : sumL L (fun u => lam u * ecoord u e) =
      lam e + sumC b (fun c => sumL L (fun u => lam u * ecoord u (c :: e))) := by
    rw [sumL_congr (g := fun u => lam u * pt e u + sumC b (fun c => lam u * ecoord u (c :: e)))
      (fun u _ => by rw [ecoord_split u e hne, left_distrib, ← sumC_mul_left]),
      sumL_add, sumL_mul_pt hL he lam, sumL_sumC]
  have h1 := h e
  rw [key, sumC_eq_zero (fun c => h (c :: e)), add_zero] at h1
  exact h1

/-- **General affine independence (A4)**: the edge-coordinate points of any duplicate-free finite
family of words (arbitrary depths, the root allowed) are affinely independent. -/
theorem affine_indep_general {L : List (Word (Child b))} (hL : NodupL L)
    (lam : Word (Child b) → QStar) (hsum : sumL L lam = 𝟘)
    (h : ∀ e, sumL L (fun u => lam u * ecoord u e) = 𝟘) : ∀ u, InL u L → lam u = 𝟘 := by
  have hnr := ecoord_lin_indep hL lam h
  intro u hu
  cases decEq u [] with
  | isFalse n => exact hnr u hu n
  | isTrue e0 =>
    rw [e0] at hu ⊢
    have e : sumL L lam = lam [] := by
      rw [← sumL_pt_mem hL hu lam]
      exact sumL_congr fun x hx => by
        cases decEq x [] with
        | isTrue ex => rw [ex, pt_self, one_mul]
        | isFalse nx => rw [hnr x hx nx, mul_zero]
    rw [← e, hsum]

/-- **Difference vectors are linearly independent**: for a duplicate-free list `L` and `o ∈ L`,
the vectors `x_u − x_o` (`u ∈ L`, `u ≠ o`) are linearly independent. -/
theorem dcoord_lin_indep {L : List (Word (Child b))} (hL : NodupL L) {o : Word (Child b)}
    (ho : InL o L) (mu : Word (Child b) → QStar) (hmu0 : mu o = 𝟘)
    (h : ∀ e, sumL L (fun u => mu u * dcoord o u e) = 𝟘) : ∀ u, InL u L → mu u = 𝟘 := by
  have h' : ∀ e, sumL L (fun u => mu u * (ecoord u e + -ecoord o e)) = 𝟘 := h
  let lam : Word (Child b) → QStar := fun u => mu u + -(pt o u * sumL L mu)
  have hsum : sumL L lam = 𝟘 := by
    show sumL L (fun u => mu u + -(pt o u * sumL L mu)) = 𝟘
    rw [sumL_sub, sumL_congr (g := fun u => pt o u * sumL L (fun v => mu v)) (fun _ _ => rfl),
      sumL_pt_mem hL ho (fun _ => sumL L mu), add_neg_cancel]
  have hrel : ∀ e, sumL L (fun u => lam u * ecoord u e) = 𝟘 := by
    intro e
    have e1 := h' e
    rw [sumL_congr (fun u _ => mul_sub (mu u) (ecoord u e) (ecoord o e)), sumL_sub,
      sumL_mul_right] at e1
    show sumL L (fun u => (mu u + -(pt o u * sumL L mu)) * ecoord u e) = 𝟘
    rw [sumL_congr (fun u _ => sub_mul (mu u) (pt o u * sumL L mu) (ecoord u e)), sumL_sub]
    rw [sumL_congr (g := fun u => pt o u * (sumL L mu * ecoord u e)) (fun u _ => mul_assoc _ _ _),
      sumL_pt_mem hL ho (fun u => sumL L mu * ecoord u e)]
    exact e1
  have hl := affine_indep_general hL lam hsum hrel
  have hS : sumL L mu = 𝟘 := by
    have e3 : mu o + -(pt o o * sumL L mu) = 𝟘 := hl o ho
    rw [hmu0, zero_add, pt_self, one_mul] at e3
    rw [← neg_neg (sumL L mu), e3, neg_zero]
  intro u hu
  have e5 : mu u + -(pt o u * sumL L mu) = 𝟘 := hl u hu
  rw [hS, mul_zero, neg_zero, add_zero] at e5
  exact e5

/-- Every coordinate difference `x_u − x_v` lies in the span of the difference vectors relative to
`o`: together with `dcoord_lin_indep`, the affine span of `m` distinct terminals has dimension
exactly `m − 1`. -/
theorem dcoord_span (o u v e : Word (Child b)) :
    ecoord u e + -ecoord v e = dcoord o u e + -dcoord o v e := by
  unfold dcoord
  rw [neg_sub_eq]
  rw [add_assoc (ecoord u e) (-ecoord o e), ← add_assoc (-ecoord o e) (ecoord o e),
    neg_add_cancel, zero_add]

/-! ## Positive definiteness of the reference Gram on arbitrary distinct terminals -/

/-- `Σ_u λ_u (x_u − x_o)(e)`. -/
def dcomb (L : List (Word (Child b))) (o : Word (Child b)) (lam : Word (Child b) → QStar)
    (e : Word (Child b)) : QStar :=
  sumL L (fun u => lam u * dcoord o u e)

/-- **Sum-of-squares identity** for the reference Gram on a list containing `o`. -/
theorem gramG_quad_eq (L : List (Word (Child b))) {o : Word (Child b)} (ho : InL o L)
    (lam : Word (Child b) → QStar) :
    quadForm L (gramG o) lam = sumL (edgeCarrier L) (fun e => dcomb L o lam e * dcomb L o lam e) := by
  unfold quadForm dcomb
  have step : ∀ u, InL u L → sumL L (fun v => lam u * lam v * gramG o u v) =
      sumL (edgeCarrier L) (fun e => lam u * dcoord o u e * sumL L (fun v => lam v * dcoord o v e)) := by
    intro u hu
    rw [sumL_congr (fun v _ => by rw [gramG_coord ho hu v, ← sumL_mul_left]), sumL_swap]
    refine sumL_congr fun e _ => ?_
    rw [← sumL_mul_left]
    refine sumL_congr fun v _ => ?_
    rw [mul_mul_mul_comm]
  rw [sumL_congr step, sumL_swap]
  exact sumL_congr fun e _ => by rw [sumL_mul_right]

theorem dcomb_outside {L : List (Word (Child b))} {o e : Word (Child b)} (ho : InL o L)
    (he : ¬ InL e (edgeCarrier L)) (lam : Word (Child b) → QStar) : dcomb L o lam e = 𝟘 :=
  sumL_eq_zero fun u hu => by
    show lam u * (ecoord u e + -ecoord o e) = 𝟘
    rw [ecoord_not_mem (fun h => he (mem_edgeCarrier hu h)),
      ecoord_not_mem (fun h => he (mem_edgeCarrier ho h)), add_neg_cancel, mul_zero]

/-- **Positive definiteness of the reference Gram on arbitrary distinct terminals**: for any
duplicate-free finite list `L` of words (arbitrary depths) and any reference `o ∈ L`, the form
`Σ_{u,v} λ_u λ_v G_o(u,v)` (with `λ_o = 0`, i.e. on the nonreference coordinates) is nonnegative
and vanishes only for `λ = 0`.  So the `(m−1) × (m−1)` reference Gram is positive definite. -/
theorem gramG_pos_def {L : List (Word (Child b))} (hL : NodupL L) {o : Word (Child b)}
    (ho : InL o L) (lam : Word (Child b) → QStar) (hlo : lam o = 𝟘) :
    𝟘 ≤ quadForm L (gramG o) lam ∧ (quadForm L (gramG o) lam = 𝟘 → ∀ u, InL u L → lam u = 𝟘) := by
  rw [gramG_quad_eq L ho]
  refine ⟨sumL_nonneg fun e _ => mul_self_nonneg _, fun h => ?_⟩
  have hz := sumL_eq_zero_nonneg (fun e _ => mul_self_nonneg (dcomb L o lam e)) h
  refine dcoord_lin_indep hL ho lam hlo fun e => ?_
  show dcomb L o lam e = 𝟘
  cases hm : memB e (edgeCarrier L) with
  | true => exact eq_zero_of_mul_self_eq_zero (hz e ((memB_iff _ _).mp hm))
  | false => exact dcomb_outside ho ((memB_false_iff _ _).mp hm) lam

/-! ## Gluing of the finite terminal simplices in the common realization -/

theorem sumL_ind_carrier {B L : List (Word (Child b))} (hB : NodupL B) (hL : NodupL L)
    (hsub : ∀ x, InL x B → InL x L) (g : Word (Child b) → QStar) :
    sumL L (fun u => ind (memB u B) * g u) = sumL B g := by
  rw [← sumL_sub_carrier hB hL hsub (f := fun u => ind (memB u B) * g u) (fun x _ hx => by
    show ind (memB x B) * g x = 𝟘
    rw [memB_false hx, ind_false, zero_mul])]
  exact sumL_congr fun x hx => by rw [memB_true hx, ind_true, one_mul]

/-- **Gluing of two terminal simplices along their common face (§22 D)**: in the common
edge-coordinate realization, an affine combination of the points of `B₁` and one of the points of
`B₂` (equal total weights) that define the same point have the same coefficients on `B₁ ∩ B₂` and
vanish off it.  Hence the two realized simplices meet exactly in the simplex of the common
terminals: both are faces of the single simplex of `B₁ ∪ B₂` (all points affinely independent). -/
theorem simplex_gluing {B₁ B₂ : List (Word (Child b))} (h₁ : NodupL B₁) (h₂ : NodupL B₂)
    (lam mu : Word (Child b) → QStar) (hsum : sumL B₁ lam = sumL B₂ mu)
    (hpt : ∀ e, sumL B₁ (fun u => lam u * ecoord u e) = sumL B₂ (fun u => mu u * ecoord u e)) :
    (∀ u, InL u B₁ → ¬ InL u B₂ → lam u = 𝟘) ∧ (∀ u, InL u B₂ → ¬ InL u B₁ → mu u = 𝟘) ∧
      (∀ u, InL u B₁ → InL u B₂ → lam u = mu u) := by
  let L := dedupL (appL B₁ B₂)
  have hL : NodupL L := nodup_dedupL _
  have hs₁ : ∀ x, InL x B₁ → InL x L := fun x hx => (mem_dedupL _ x).mpr (inL_appL_left B₂ hx)
  have hs₂ : ∀ x, InL x B₂ → InL x L := fun x hx => (mem_dedupL _ x).mpr (inL_appL_right B₁ hx)
  let nu : Word (Child b) → QStar := fun u => ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u)
  have hnsum : sumL L nu = 𝟘 := by
    show sumL L (fun u => ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u)) = 𝟘
    rw [sumL_sub, sumL_ind_carrier h₁ hL hs₁, sumL_ind_carrier h₂ hL hs₂, hsum, add_neg_cancel]
  have hrel : ∀ e, sumL L (fun u => nu u * ecoord u e) = 𝟘 := by
    intro e
    show sumL L (fun u => (ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u)) * ecoord u e) = 𝟘
    rw [sumL_congr (fun u _ => by rw [sub_mul, mul_assoc, mul_assoc]), sumL_sub,
      sumL_ind_carrier h₁ hL hs₁ (fun u => lam u * ecoord u e),
      sumL_ind_carrier h₂ hL hs₂ (fun u => mu u * ecoord u e), hpt, add_neg_cancel]
  have hz := affine_indep_general hL nu hnsum hrel
  refine ⟨fun u hu hn => ?_, fun u hu hn => ?_, fun u hu hu' => ?_⟩
  · have e1 : ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u) = 𝟘 := hz u (hs₁ u hu)
    rw [memB_true hu, memB_false hn, ind_true, ind_false, one_mul, zero_mul, neg_zero,
      add_zero] at e1
    exact e1
  · have e1 : ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u) = 𝟘 := hz u (hs₂ u hu)
    rw [memB_true hu, memB_false hn, ind_true, ind_false, one_mul, zero_mul, zero_add] at e1
    rw [← neg_neg (mu u), e1, neg_zero]
  · have e1 : ind (memB u B₁) * lam u + -(ind (memB u B₂) * mu u) = 𝟘 := hz u (hs₁ u hu)
    rw [memB_true hu, memB_true hu', ind_true, one_mul, one_mul] at e1
    exact (sub_eq_zero_iff _ _).mp e1

/-- **Shared intrinsic metric data do not fix the placement (N7)**: for two distinct children
`c ≠ d`, the one-edge terminal families `{[], [c]}` and `{[], [d]}` have identical resistance and
Gram data relative to the common terminal `[]`, yet the second terminals are different addressed
vertices with different edge coordinates.  The metric gluing along `{[]}` alone does not determine
which surrounding simplex is attached (a reflection ambiguity). -/
theorem metric_does_not_fix_placement {c d : Child b} (hcd : c ≠ d) :
    globalR [] [c] = globalR [] [d] ∧ gramG [] [c] [c] = gramG [] [d] [d] ∧ [c] ≠ [d] ∧
      ecoord [c] [c] ≠ ecoord [d] [c] := by
  have hne : ([c] : Word (Child b)) ≠ [d] := fun h => hcd (List.cons.inj h).1
  refine ⟨by rw [globalR_root_child, globalR_root_child], by
    rw [gramG_diag, gramG_diag, globalR_root_child, globalR_root_child], hne, ?_⟩
  have h1 : ecoord [c] [c] = (𝟙 : QStar) :=
    ecoord_mem ((mem_sufs [c] [c]).mpr ⟨(fun h => nomatch h), [], rfl⟩)
  rw [h1, ecoord_not_mem (fun hm => by
      obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp hm
      cases k with
      | nil => exact hne hk.symm
      | cons y k0 => exact nomatch appL_eq_nil (List.cons.inj hk).2.symm)]
  exact one_ne_zero'

end FTree

end LocalStar
end
