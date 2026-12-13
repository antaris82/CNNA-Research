module

public import LocalStar.Geometry
public import LocalStar.PermutationClassification
public import LocalStar.Schur

@[expose] public section

/-!
# Task 20 — isolated-star simplex geometry, terminal Schur reduction and principal restriction

Reuses the center-eliminated response `respP A = I_A − (1/k) J_A` of the isolated outward star
(`ResponseP`), the single-pivot Schur complement `pivotElim` (`Schur`), the measured resistances
and their polarization (`Geometry`) and `card_remove` (`PermutationClassification`).

* `schur_scalar` — the scalar identity `1/k + (1/k)² / (1 − 1/k) = 1/(k − 1)`;
* `pivotElim_respP` — **terminal Schur reduction**: eliminating a retained leaf `l` from `P_A`
  (with another retained leaf present, so the pivot `1 − 1/k` is nonzero) gives exactly
  `P_{A ∖ {l}}`, entrywise on the whole labelled carrier;
* `respP_pivot_ne_zero` — the pivot `P_A(l,l) = 1 − 1/k` is nonzero iff another leaf is retained;
* `restriction_ne_schur` — **principal restriction is not Schur reduction**: if `A` retains three
  distinct leaves `i, j, l`, the restricted entry `P_A(i,j) = −1/k` differs from the reduced entry
  `P_{A∖{l}}(i,j) = −1/(k−1)`;
* `isolated_star_simplex` — the isolated-star resistance geometry recovered by measurements on the
  response `P_A` itself: pairwise resistance `2`, reference Gram `I + J`, positive definite.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- A rearrangement of a fourfold product, used for the Schur update of `P_A`. -/
theorem mul4_shuffle (x y a q : QStar) : x * a * q * (y * a) = x * y * (a * q * a) := by
  rw [mul_assoc x a q, mul_assoc x (a * q) (y * a), mul_left_comm (a * q) y a, ← mul_assoc x y]

theorem inv_inv_star {a : QStar} (ha : a ≠ 𝟘) : inv (inv a) = a := by
  have e : inv (inv a) = inv (inv a) * (inv a * a) := by rw [inv_mul_self ha, mul_one]
  rw [e, ← mul_assoc, inv_mul_self (inv_ne_zero ha), one_mul]

/-- `1/k + (1/k) · (1 − 1/k)⁻¹ · (1/k) = 1/k'` for `k = k' + 1`, `k, k' ≠ 0`. -/
theorem schur_scalar {k k' : QStar} (hk' : k' ≠ 𝟘) (hk : k ≠ 𝟘) (h : k' + 𝟙 = k) :
    inv k + inv k * inv (𝟙 + -inv k) * inv k = inv k' := by
  have hk'' : k' = k + -𝟙 := by rw [← h, add_sub_cancel_right]
  have e1 : 𝟙 + -inv k = k' * inv k := by
    rw [hk'', right_distrib, mul_inv_self hk, neg_mul, one_mul]
  rw [e1, inv_mul_distrib hk' (inv_ne_zero hk), inv_inv_star hk,
    show inv k * (inv k' * k) * inv k = inv k' * inv k * (k * inv k) by
      rw [mul_left_comm (inv k) (inv k') k, mul_assoc (inv k') (inv k * k) (inv k),
        mul_assoc (inv k) k (inv k), ← mul_assoc (inv k') (inv k)], mul_inv_self hk,
    mul_one]
  calc inv k + inv k' * inv k = (𝟙 + inv k') * inv k := by rw [right_distrib, one_mul]
    _ = (k' + 𝟙) * inv k' * inv k := by rw [right_distrib k' 𝟙, mul_inv_self hk', one_mul]
    _ = inv k' := by rw [h, mul_comm k, mul_assoc, mul_inv_self hk, mul_one]

theorem card_remove_ne_zero {A : Child b → Bool} {l m : Child b} (hm : A m = true) (hml : m ≠ l) :
    card (K := QStar) b (removeSel A l) ≠ 𝟘 :=
  card_ne_zero (by rw [removeSel_ne A hml]; exact hm)

/-- The pivot of eliminating a retained leaf `l` from `P_A` is `1 − 1/k`. -/
theorem respP_pivot (A : Child b → Bool) {l : Child b} (hl : A l = true) :
    respP A (LV.leaf l) (LV.leaf l) = 𝟙 + -inv (card b A) := respP_diag A hl

/-- **The pivot is nonzero** when another leaf `m ≠ l` is retained (`k ≥ 2`). -/
theorem respP_pivot_ne_zero {A : Child b → Bool} {l m : Child b} (hl : A l = true)
    (hm : A m = true) (hml : m ≠ l) : respP A (LV.leaf l) (LV.leaf l) ≠ 𝟘 := by
  rw [respP_pivot A hl]
  intro h0
  have hk := card_ne_zero (K := QStar) hl
  have e : card (K := QStar) b A = 𝟙 := by
    have e2 : 𝟙 = inv (card (K := QStar) b A) := by
      have e3 : 𝟙 + -inv (card (K := QStar) b A) + inv (card b A) = 𝟘 + inv (card b A) := by
        rw [h0]
      rw [sub_add_cancel', zero_add] at e3
      exact e3
    rw [← inv_inv_star hk, ← e2, inv_one]
  have e4 := card_remove A hl
  rw [e] at e4
  have e5 : card (K := QStar) b (removeSel A l) + 𝟙 = 𝟘 + 𝟙 := by rw [zero_add]; exact e4
  exact card_remove_ne_zero hm hml (add_right_cancel e5)

/-- **Terminal Schur reduction of the isolated-star response**: eliminating a retained leaf `l`
from `P_A`, with another leaf `m ≠ l` retained, gives `P_{A ∖ {l}}` entrywise on the whole
labelled carrier (center row/column, eliminated row/column and retained block). -/
theorem pivotElim_respP {A : Child b → Bool} {l m : Child b} (hl : A l = true) (hm : A m = true)
    (hml : m ≠ l) (u w : LV b) :
    pivotElim (respP A) (LV.leaf l) u w = respP (removeSel A l) u w := by
  have hp := respP_pivot_ne_zero hl hm hml
  have hk' := card_remove_ne_zero hm hml
  have hk := card_ne_zero (K := QStar) hl
  have hscal := schur_scalar hk' hk (card_remove A hl)
  unfold pivotElim
  cases u with
  | center => show 𝟘 + -(𝟘 * _ * _) = 𝟘; rw [zero_mul, zero_mul, neg_zero, add_zero]
  | leaf i =>
    cases w with
    | center =>
      show 𝟘 + -(_ * _ * 𝟘) = 𝟘
      rw [mul_zero, neg_zero, add_zero]
    | leaf j =>
      cases Child.decEq i l with
      | isTrue hi =>
        rw [hi, mul_inv_self hp, one_mul, add_neg_cancel, respP_leaf_leaf, removeSel_self,
          ind_false, zero_mul, zero_mul]
      | isFalse hi =>
        cases Child.decEq j l with
        | isTrue hj =>
          rw [hj, mul_assoc, inv_mul_self hp, mul_one, add_neg_cancel, respP_leaf_leaf,
            removeSel_self, ind_false, mul_zero, zero_mul]
        | isFalse hj =>
          show ind (A i) * ind (A j) * (delta j 𝟙 i + -inv (card (K := QStar) b A)) +
              -(ind (A i) * ind (A l) * (delta l 𝟙 i + -inv (card (K := QStar) b A)) *
                inv (ind (A l) * ind (A l) * (delta l 𝟙 l + -inv (card (K := QStar) b A))) *
                (ind (A l) * ind (A j) * (delta j 𝟙 l + -inv (card (K := QStar) b A)))) =
            ind (removeSel A l i) * ind (removeSel A l j) * (delta j 𝟙 i + -inv (card (K := QStar) b (removeSel A l)))
          rw [hl, ind_true, one_mul, mul_one, delta_self, one_mul, one_mul, delta_ne 𝟙 hi,
            delta_ne 𝟙 (fun e => hj e.symm), zero_add, removeSel_ne A hi, removeSel_ne A hj,
            ← hscal]
          have e : ind (A i) * -inv (card (K := QStar) b A) * inv (𝟙 + -inv (card (K := QStar) b A)) *
              (ind (A j) * -inv (card (K := QStar) b A)) = ind (A i) * ind (A j) *
              (inv (card (K := QStar) b A) * inv (𝟙 + -inv (card (K := QStar) b A)) *
                inv (card (K := QStar) b A)) := by
            rw [mul_neg, mul_neg, neg_mul, neg_mul, mul_neg, neg_neg]
            exact mul4_shuffle _ _ _ _
          rw [e, ← mul_neg, ← left_distrib, neg_add, add_assoc]

/-- **Principal restriction is not Schur reduction (N4)**: if `A` retains three distinct leaves
`i, j, l`, then the entry `P_A(i,j) = −1/k` of the principal restriction differs from the entry of
the correctly reduced response `pivotElim P_A l = P_{A∖{l}}`, which is `−1/(k−1)`. -/
theorem restriction_ne_schur {A : Child b → Bool} {i j l : Child b} (hi : A i = true)
    (hj : A j = true) (hl : A l = true) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    respP A (LV.leaf i) (LV.leaf j) ≠ pivotElim (respP A) (LV.leaf l) (LV.leaf i) (LV.leaf j) := by
  rw [pivotElim_respP hl hi hil, respP_offdiag A hi hj hij,
    respP_offdiag (removeSel A l) (by rw [removeSel_ne A hil]; exact hi)
      (by rw [removeSel_ne A hjl]; exact hj) hij]
  intro h
  have hk := card_ne_zero (K := QStar) hl
  have hk' := card_remove_ne_zero hi hil
  have e1 : inv (card (K := QStar) b A) = inv (card b (removeSel A l)) := by
    rw [← neg_neg (inv (card (K := QStar) b A)), h, neg_neg]
  have e2 : card (K := QStar) b A = card b (removeSel A l) := by
    rw [← inv_inv_star hk, e1, inv_inv_star hk']
  have e3 := card_remove A hl
  rw [← e2] at e3
  have e4 : card (K := QStar) b A + 𝟙 = card b A + 𝟘 := by rw [add_zero]; exact e3
  exact one_ne_zero' (add_left_cancel e4)

/-- **Isolated-star simplex geometry, recovered from the response `P_A` by measurements**: for a
retained base leaf `i₀` and retained `j, l ≠ i₀`, the measured resistance between distinct retained
leaves is `2`, the reference Gram is `2` on the diagonal and `1` off the diagonal (`I + J`), and
`I + J` is positive definite on the nonreference coordinates `S`. -/
theorem isolated_star_simplex {A : Child b → Bool} {i0 : Child b} (h0 : A i0 = true) :
    (∀ i j, A i = true → A j = true → i ≠ j →
      MeasuredR (respP A) (LV.leaf i) (LV.leaf j) (𝟙 + 𝟙)) ∧
    (∀ j l r1 r2 r3, A j = true → A l = true → j ≠ i0 → l ≠ i0 → j ≠ l →
      MeasuredR (respP A) (LV.leaf j) (LV.leaf i0) r1 →
      MeasuredR (respP A) (LV.leaf l) (LV.leaf i0) r2 →
      MeasuredR (respP A) (LV.leaf j) (LV.leaf l) r3 → polar r1 r2 r3 = 𝟙) ∧
    (∀ j r1 r3, A j = true → j ≠ i0 → MeasuredR (respP A) (LV.leaf j) (LV.leaf i0) r1 →
      MeasuredR (respP A) (LV.leaf j) (LV.leaf j) r3 → polar r1 r1 r3 = 𝟙 + 𝟙) ∧
    (∀ (S : Child b → Bool) (a : Child b → QStar) (j0 : Child b), S j0 = true → a j0 ≠ 𝟘 →
      𝟘 < sumC b (fun j => ind (S j) * a j * sumC b (fun l => (delta j 𝟙 l + 𝟙) * (ind (S l) * a l)))) :=
  ⟨fun _ _ hi hj hij => measured_P_leaf_leaf hi hj hij,
   fun _ _ _ _ _ hj hl hj0 hl0 hjl h1 h2 h3 => gram_P_offdiag h0 hj hl hj0 hl0 hjl h1 h2 h3,
   fun _ _ _ hj hj0 h1 h3 => gram_P_diag h0 hj hj0 h1 h3,
   fun S a _ hs ha => quad_IJ_pos S a hs ha⟩

/-- **Equal pairwise resistances do not give equal operators (N5)**: the responses `P_A` and
`P_{A∖{l}}` (three distinct retained leaves `i, j, l`) measure the same resistance `2` between `i`
and `j`, yet their `(i,j)` entries differ (`−1/k` versus `−1/(k−1)`). -/
theorem same_distances_different_operators {A : Child b → Bool} {i j l : Child b}
    (hi : A i = true) (hj : A j = true) (hl : A l = true) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    MeasuredR (respP A) (LV.leaf i) (LV.leaf j) (𝟙 + 𝟙) ∧
      MeasuredR (respP (removeSel A l)) (LV.leaf i) (LV.leaf j) (𝟙 + 𝟙) ∧
      respP A (LV.leaf i) (LV.leaf j) ≠ respP (removeSel A l) (LV.leaf i) (LV.leaf j) := by
  refine ⟨measured_P_leaf_leaf hi hj hij,
    measured_P_leaf_leaf (by rw [removeSel_ne A hil]; exact hi) (by rw [removeSel_ne A hjl]; exact hj)
      hij, ?_⟩
  rw [← pivotElim_respP hl hi hil]
  exact restriction_ne_schur hi hj hl hij hil hjl

end LocalStar
end
