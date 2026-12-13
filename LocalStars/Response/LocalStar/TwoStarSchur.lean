module

public import LocalStar.Schur
public import LocalStar.TwoStarLaplacian

@[expose] public section

/-!
# D14. Eliminating the shared vertex `w`: the pivot `b + 1` and the induced clique

On the union carrier `UV b` we eliminate **the shared vertex `w = c :: v`** (address
`shared c = UV.mid c`) from the network Laplacian `K₁`, retaining every other vertex — in
particular all `b + 1` neighbours of `w`: its parent `v` (`UV.left`) and its `b` children
`d :: c :: v` (`UV.right d`).

* `pivot c = K₁(w, w)`; `pivot_eq`: it equals `b + 1` in `QStar`, and is nonzero
  (`pivot_ne_zero`);
* `schur c` — the single-pivot Schur complement `K₁ − K₁(·,w) K₁(w,w)⁻¹ K₁(w,·)`;
* `K2 c` — this response **zero-extended** to the original carrier: the factors `𝟙 − eW c x`
  vanish exactly at `w` (zero row and column at `w`, `K2_row_shared`, `K2_col_shared`), and
  `K2_eq_schur` shows that the zero extension agrees with the Schur formula everywhere;
* `hext c U` — the harmonic extension of the retained data across `w` (`hext_harmonic`,
  `hext_unique`, `hext_retained`); **the response of `K₁` to the harmonic extension is `K₂`**
  (`schur_response`) and the quadratic energy is preserved (`energy_preserved`);
* the induced clique: between any two distinct neighbours of `w` the entry of `K₂` is
  `−1/(b+1)`, i.e. an induced conductance `1/(b+1)` (`clique_conductance`), while all entries
  not involving neighbours of `w` are unchanged;
* comparison: eliminating the center of the **isolated** outward star (all `b` leaves retained)
  has pivot `b` and pair conductance `1/b` (`isolated_pivot`, `isolated_clique`), different from
  `1/(b+1)` (`pivot_conductances_differ`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

theorem sumU_mul_right (a : QStar) (f : UV b → QStar) :
    sumU b (fun x => f x * a) = sumU b f * a := by
  rw [mul_comm, ← sumU_mul_left]
  exact sumU_congr fun x => mul_comm (f x) a

/-! ## The neighbourhood of the shared vertex in `K₁` -/

theorem K1_w_left (c : Child b) : K1 c (shared c) UV.left = -𝟙 := K1_ml c c

theorem K1_w_right (c e : Child b) : K1 c (shared c) (UV.right e) = -𝟙 := by
  show K1 c (UV.mid c) (UV.right e) = -𝟙
  rw [K1_mr, delta_self]

theorem K1_right_w (c e : Child b) : K1 c (UV.right e) (shared c) = -𝟙 := by
  rw [K1_symm]; exact K1_w_right c e

theorem K1_mid_w {c d : Child b} (h : d ≠ c) : K1 c (UV.mid d) (shared c) = 𝟘 := by
  show K1 c (UV.mid d) (UV.mid c) = 𝟘
  rw [K1_mm, delta_ne 𝟙 h, zero_mul, mul_zero, add_zero]

theorem K1_w_mid {c e : Child b} (h : e ≠ c) : K1 c (shared c) (UV.mid e) = 𝟘 := by
  rw [K1_symm]; exact K1_mid_w h

/-- The pivot: the diagonal entry of `K₁` at the shared vertex. -/
def pivot (c : Child b) : QStar := K1 c (shared c) (shared c)

/-- **The pivot is `b + 1`**: `w` has the `b + 1` incident unit-conductance edges (one to its
parent `v`, one to each child). -/
theorem pivot_eq (c : Child b) : pivot c = natCast (TreeN.succ b) := by
  show K1 c (UV.mid c) (UV.mid c) = _
  rw [K1_mm, delta_self, mul_one, mul_one]
  rfl

theorem pivot_ne_zero (c : Child b) : pivot c ≠ 𝟘 := by
  rw [pivot_eq]
  exact natCast_succ_ne_zero b

/-! ## Schur complement and its zero extension -/

/-- The single-pivot Schur complement eliminating `w`. -/
def schur (c : Child b) : UOp b := fun x y =>
  K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y))

/-- The indicator of the shared vertex. -/
def eW (c : Child b) : UV b → QStar
  | UV.left => 𝟘
  | UV.mid d => delta c 𝟙 d
  | UV.right _ => 𝟘

/-- `K₂`: the Schur response on the retained vertices, zero-extended to the union carrier. -/
def K2 (c : Child b) : UOp b := fun x y => (𝟙 + -eW c x) * ((𝟙 + -eW c y) * schur c x y)

theorem eW_shared (c : Child b) : eW c (shared c) = 𝟙 := delta_self c 𝟙

theorem eW_ne {c : Child b} {x : UV b} (h : x ≠ shared c) : eW c x = 𝟘 := by
  cases x with
  | left => rfl
  | mid d => exact delta_ne 𝟙 (fun e => h (by rw [e]; rfl))
  | right d => rfl

theorem eW_cases (c : Child b) (x : UV b) : x = shared c ∨ x ≠ shared c := by
  cases x with
  | left => exact Or.inr (fun e => nomatch e)
  | mid d =>
    match Child.decEq d c with
    | isTrue h => exact Or.inl (by rw [h]; rfl)
    | isFalse h => exact Or.inr (fun e => h (by injection e))
  | right d => exact Or.inr (fun e => nomatch e)

theorem schur_row_shared (c : Child b) (y : UV b) : schur c (shared c) y = 𝟘 := by
  show K1 c (shared c) y + -(pivot c * (inv (pivot c) * K1 c (shared c) y)) = 𝟘
  rw [← mul_assoc, mul_inv_self (pivot_ne_zero c), one_mul, add_neg_cancel]

theorem schur_col_shared (c : Child b) (x : UV b) : schur c x (shared c) = 𝟘 := by
  show K1 c x (shared c) + -(K1 c x (shared c) * (inv (pivot c) * pivot c)) = 𝟘
  rw [inv_mul_self (pivot_ne_zero c), mul_one, add_neg_cancel]

theorem schur_symm (c : Child b) : UIsSymm (schur c) := by
  intro x y
  show K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y)) =
    K1 c y x + -(K1 c y (shared c) * (inv (pivot c) * K1 c (shared c) x))
  have key : K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y) =
      K1 c y (shared c) * (inv (pivot c) * K1 c (shared c) x) := by
    rw [K1_symm c x (shared c), K1_symm c (shared c) y, mul_left_comm,
      mul_left_comm (K1 c y (shared c)), mul_comm (K1 c (shared c) x)]
  rw [K1_symm c x y, key]

theorem K2_row_shared (c : Child b) (y : UV b) : K2 c (shared c) y = 𝟘 := by
  show (𝟙 + -eW c (shared c)) * _ = 𝟘
  rw [eW_shared, add_neg_cancel, zero_mul]

theorem K2_col_shared (c : Child b) (x : UV b) : K2 c x (shared c) = 𝟘 := by
  show _ * ((𝟙 + -eW c (shared c)) * _) = 𝟘
  rw [eW_shared, add_neg_cancel, zero_mul, mul_zero]

theorem K2_retained {c : Child b} {x y : UV b} (hx : x ≠ shared c) (hy : y ≠ shared c) :
    K2 c x y = schur c x y := by
  show (𝟙 + -eW c x) * ((𝟙 + -eW c y) * schur c x y) = _
  rw [eW_ne hx, eW_ne hy, neg_zero, add_zero, one_mul, one_mul]

/-- **The zero extension agrees with the Schur formula on the whole carrier.** -/
theorem K2_eq_schur (c : Child b) (x y : UV b) : K2 c x y = schur c x y := by
  cases eW_cases c x with
  | inl hx => rw [hx, K2_row_shared, schur_row_shared]
  | inr hx =>
    cases eW_cases c y with
    | inl hy => rw [hy, K2_col_shared, schur_col_shared]
    | inr hy => exact K2_retained hx hy

theorem K2_symm (c : Child b) : UIsSymm (K2 c) := fun x y => by
  rw [K2_eq_schur, K2_eq_schur, schur_symm]

/-! ## Explicit entries of `K₂` -/

/-- An induced entry between two neighbours `x, y` of `w`. -/
theorem schur_nbr (c : Child b) (x y : UV b) (hx : K1 c x (shared c) = -𝟙)
    (hy : K1 c (shared c) y = -𝟙) : schur c x y = K1 c x y + -inv (pivot c) := by
  show K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y)) = _
  rw [hx, hy, mul_neg, mul_one, neg_mul, one_mul, neg_neg]

/-- An entry not touching the neighbourhood of `w` (one index with zero coupling to `w`). -/
theorem schur_far (c : Child b) (x y : UV b) (hx : K1 c x (shared c) = 𝟘) :
    schur c x y = K1 c x y := by
  show K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y)) = _
  rw [hx, zero_mul, neg_zero, add_zero]

theorem K2_left_left (c : Child b) : K2 c UV.left UV.left = natCast b + -inv (pivot c) := by
  rw [K2_eq_schur, schur_nbr c _ _ (K1_symm c _ _ ▸ K1_w_left c) (K1_w_left c), K1_ll]

theorem K2_left_right (c e : Child b) : K2 c UV.left (UV.right e) = -inv (pivot c) := by
  rw [K2_eq_schur, schur_nbr c _ _ (K1_symm c _ _ ▸ K1_w_left c) (K1_w_right c e), K1_lr,
    zero_add]

theorem K2_right_left (c e : Child b) : K2 c (UV.right e) UV.left = -inv (pivot c) := by
  rw [K2_symm]; exact K2_left_right c e

theorem K2_right_right (c d e : Child b) :
    K2 c (UV.right d) (UV.right e) = delta e 𝟙 d + -inv (pivot c) := by
  rw [K2_eq_schur, schur_nbr c _ _ (K1_right_w c d) (K1_w_right c e), K1_rr]

theorem K2_right_mid (c d e : Child b) : K2 c (UV.right d) (UV.mid e) = 𝟘 := by
  rw [K2_symm, K2_eq_schur]
  cases eW_cases c (UV.mid e) with
  | inl h => rw [h, schur_row_shared]
  | inr h =>
    have he : e ≠ c := fun e' => h (by rw [e']; rfl)
    rw [schur_far c _ _ (K1_mid_w he), K1_mr, delta_ne 𝟙 he, neg_zero]

theorem K2_mid_right (c d e : Child b) : K2 c (UV.mid e) (UV.right d) = 𝟘 := by
  rw [K2_symm]; exact K2_right_mid c d e

theorem K2_left_mid {c e : Child b} (he : e ≠ c) : K2 c UV.left (UV.mid e) = -𝟙 := by
  rw [K2_symm, K2_eq_schur, schur_far c _ _ (K1_mid_w he), K1_ml]

theorem K2_mid_left {c e : Child b} (he : e ≠ c) : K2 c (UV.mid e) UV.left = -𝟙 := by
  rw [K2_symm]; exact K2_left_mid he

theorem K2_mid_mid {c d : Child b} (hd : d ≠ c) (e : Child b) :
    K2 c (UV.mid d) (UV.mid e) = delta e 𝟙 d := by
  rw [K2_eq_schur, schur_far c _ _ (K1_mid_w hd), K1_mm, delta_ne 𝟙 hd, zero_mul, mul_zero,
    add_zero]

/-! ## The induced clique on the `b + 1` neighbours of `w` -/

/-- The neighbours of `w` in the union: its parent `v` and its `b` children. -/
def IsNbr : UV b → Prop
  | UV.left => True
  | UV.mid _ => False
  | UV.right _ => True

/-- The neighbours of `w` are exactly the vertices coupled to `w` in `K₁` (each by a single
unit-conductance edge), and all other retained vertices are uncoupled from `w`. -/
theorem nbr_coupling (c : Child b) (x : UV b) (hx : x ≠ shared c) :
    (IsNbr x → K1 c x (shared c) = -𝟙) ∧ (¬ IsNbr x → K1 c x (shared c) = 𝟘) := by
  cases x with
  | left => exact ⟨fun _ => K1_symm c _ _ ▸ K1_w_left c, fun h => absurd trivial h⟩
  | mid d => exact ⟨fun h => h.elim, fun _ => K1_mid_w (fun e => hx (by rw [e]; rfl))⟩
  | right d => exact ⟨fun _ => K1_right_w c d, fun h => absurd trivial h⟩

/-- **Induced clique**: between any two distinct neighbours of the eliminated shared vertex the
response `K₂` has entry `−1/(b+1)`; the induced pair conductance is `1/(b+1)`. -/
theorem clique_conductance (c : Child b) (x y : UV b) (hx : IsNbr x) (hy : IsNbr y)
    (hxy : x ≠ y) : K2 c x y = -inv (natCast (TreeN.succ b)) := by
  rw [← pivot_eq c]
  cases x with
  | left =>
    cases y with
    | left => exact absurd rfl hxy
    | mid _ => exact hy.elim
    | right e => exact K2_left_right c e
  | mid _ => exact hx.elim
  | right d =>
    cases y with
    | left => exact K2_right_left c d
    | mid _ => exact hy.elim
    | right e =>
      rw [K2_right_right, delta_ne 𝟙 (fun h => hxy (by rw [h])), zero_add]

/-- Before elimination the neighbours of `w` are pairwise uncoupled (`K₁` entry `0`), so the
whole clique entry is induced by the elimination. -/
theorem nbrs_uncoupled_before (c : Child b) (x y : UV b) (hx : IsNbr x) (hy : IsNbr y)
    (hxy : x ≠ y) : K1 c x y = 𝟘 := by
  cases x with
  | left =>
    cases y with
    | left => exact absurd rfl hxy
    | mid _ => exact hy.elim
    | right e => exact K1_lr c e
  | mid _ => exact hx.elim
  | right d =>
    cases y with
    | left => exact K1_rl c d
    | mid _ => exact hy.elim
    | right e => rw [K1_rr, delta_ne 𝟙 (fun h => hxy (by rw [h]))]

/-! ## Harmonic extension across `w` -/

theorem sumU_eW (c : Child b) (f : UV b → QStar) : sumU b (fun z => f z * eW c z) = f (shared c) := by
  show f UV.left * 𝟘 + sumC b (fun d => f (UV.mid d) * delta c 𝟙 d) +
    sumC b (fun d => f (UV.right d) * 𝟘) = f (UV.mid c)
  rw [mul_zero, zero_add, sumC_mul_delta c (fun d => f (UV.mid d)), sum_mul_zero, add_zero]

theorem uact_add_eW (c : Child b) (X : UOp b) (U : UV b → QStar) (t : QStar) (x : UV b) :
    uact X (fun z => U z + eW c z * t) x = uact X U x + X x (shared c) * t := by
  unfold uact
  rw [sumU_congr (g := fun z => X x z * U z + X x z * eW c z * t)
      (fun z => by show _ = X x z * U z + X x z * eW c z * t; rw [left_distrib, mul_assoc]),
    sumU_add, sumU_mul_right, sumU_eW c (fun z => X x z)]

/-- The harmonic extension across `w` of the retained values of `U`. -/
def hext (c : Child b) (U : UV b → QStar) : UV b → QStar := fun x =>
  U x + eW c x * -(inv (pivot c) * uact (K1 c) U (shared c))

theorem hext_retained (c : Child b) (U : UV b → QStar) {x : UV b} (hx : x ≠ shared c) :
    hext c U x = U x := by
  show U x + eW c x * _ = U x
  rw [eW_ne hx, zero_mul, add_zero]

/-- The extension satisfies the Kirchhoff equation (no injected current) at `w`. -/
theorem hext_harmonic (c : Child b) (U : UV b → QStar) : uact (K1 c) (hext c U) (shared c) = 𝟘 := by
  unfold hext
  rw [uact_add_eW]
  show uact (K1 c) U (shared c) + pivot c * -(inv (pivot c) * uact (K1 c) U (shared c)) = 𝟘
  rw [mul_neg, ← mul_assoc, mul_inv_self (pivot_ne_zero c), one_mul, add_neg_cancel]

/-- **Uniqueness of the harmonic extension**: any potential agreeing with `U` off `w` and
harmonic at `w` has the value of `hext` at `w`. -/
theorem hext_unique (c : Child b) (U U' : UV b → QStar) (hU : ∀ x, x ≠ shared c → U' x = U x)
    (hh : uact (K1 c) U' (shared c) = 𝟘) : U' (shared c) = hext c U (shared c) := by
  have hrep : ∀ z, U' z = hext c U z + eW c z * (U' (shared c) + -hext c U (shared c)) := by
    intro z
    cases eW_cases c z with
    | inl h => rw [h, eW_shared, one_mul, add_comm, sub_add_cancel']
    | inr h => rw [eW_ne h, zero_mul, add_zero, hext_retained c U h, hU z h]
  have e : uact (K1 c) U' (shared c) = uact (K1 c) (fun z => hext c U z +
      eW c z * (U' (shared c) + -hext c U (shared c))) (shared c) :=
    sumU_congr fun y => congrArg (K1 c (shared c) y * ·) (hrep y)
  rw [uact_add_eW, hext_harmonic, zero_add, hh] at e
  have e2 := e.symm
  have h3 : U' (shared c) + -hext c U (shared c) = 𝟘 := by
    have h4 := eq_inv_mul_of_mul_eq (pivot_ne_zero c) e2
    rw [mul_zero] at h4
    exact h4
  exact (sub_eq_zero_iff _ _).mp h3

/-- **The Schur response is the Kirchhoff response of the harmonic extension**: for every
vertex `x`, `(K₁ hext(U))(x) = (K₂ U)(x)`. -/
theorem schur_response (c : Child b) (U : UV b → QStar) (x : UV b) :
    uact (K1 c) (hext c U) x = uact (K2 c) U x := by
  unfold hext
  rw [uact_add_eW]
  have e1 : uact (K2 c) U x = sumU b (fun y => K1 c x y * U y +
      -(K1 c x (shared c) * (inv (pivot c) * (K1 c (shared c) y * U y)))) :=
    sumU_congr fun y => by
      rw [K2_eq_schur]
      show (K1 c x y + -(K1 c x (shared c) * (inv (pivot c) * K1 c (shared c) y))) * U y = _
      rw [right_distrib, neg_mul, mul_assoc, mul_assoc]
  rw [e1, sumU_sub, sumU_mul_left, sumU_mul_left, mul_neg]
  rfl

/-- The quadratic form of a union operator. -/
def uquad (X : UOp b) (U : UV b → QStar) : QStar := sumU b (fun x => U x * uact X U x)

/-- **Energy preservation**: the network energy of the harmonic extension equals the energy of
the eliminated response on the retained data. -/
theorem energy_preserved (c : Child b) (U : UV b → QStar) :
    uquad (K1 c) (hext c U) = uquad (K2 c) U := by
  unfold uquad
  refine sumU_congr fun x => ?_
  rw [schur_response]
  cases eW_cases c x with
  | inl h =>
    have h0 : uact (K2 c) U x = 𝟘 := sumU_eq_zero fun y => by rw [h, K2_row_shared, zero_mul]
    rw [h0, mul_zero, mul_zero]
  | inr h => rw [hext_retained c U h]

/-- `K₂` annihilates constants (zero row sums): inherited from `K₁` through the harmonic
extension. -/
theorem uact_K2_const (c : Child b) (t : QStar) (x : UV b) : uact (K2 c) (fun _ => t) x = 𝟘 := by
  rw [← schur_response]
  have h : hext c (fun _ => t) = fun _ => t := funext fun z => by
    show t + eW c z * -(inv (pivot c) * uact (K1 c) (fun _ => t) (shared c)) = t
    rw [uact_K1_const, mul_zero, neg_zero, mul_zero, add_zero]
  rw [h]
  exact uact_K1_const c t x

/-! ## Comparison with the isolated outward star -/

/-- The center pivot of the isolated outward star is `b`. -/
theorem isolated_pivot : lapMat (b := b) LV.center LV.center = natCast b := lapMat_center_center

/-- Eliminating the center of the isolated outward star induces pair conductance `1/b`. -/
theorem isolated_clique {i j : Child b} (hij : i ≠ j) :
    pivotElim lapMat LV.center (LV.leaf i) (LV.leaf j) = -inv (natCast b) := by
  show lapMat (LV.leaf i) (LV.leaf j) +
    -(lapMat (LV.leaf i) LV.center * inv (lapMat LV.center LV.center) * lapMat LV.center (LV.leaf j)) = _
  rw [lapMat_leaf_leaf, lapMat_leaf_center, lapMat_center_center, lapMat_center_leaf,
    delta_ne 𝟙 hij, zero_add, neg_mul, one_mul, mul_neg, mul_one, neg_neg]

theorem inv_injective {x y : QStar} (hx : x ≠ 𝟘) (hy : y ≠ 𝟘) (h : inv x = inv y) : x = y := by
  have e1 : x = x * (inv y * y) := by rw [inv_mul_self hy, mul_one]
  rw [← h, ← mul_assoc, mul_inv_self hx, one_mul] at e1
  exact e1

/-- **The two pivots give different conductances**: `1/(b+1) ≠ 1/b` (for `b ≠ 0`). -/
theorem pivot_conductances_differ (hb : natCast (K := QStar) b ≠ 𝟘) :
    inv (natCast (K := QStar) (TreeN.succ b)) ≠ inv (natCast b) := by
  intro h
  have e := inv_injective (natCast_succ_ne_zero b) hb h
  have e2 : 𝟙 + natCast (K := QStar) b = 𝟘 + natCast b := by
    rw [zero_add]
    exact e
  exact one_ne_zero' (add_right_cancel e2)

end LocalStar
end
