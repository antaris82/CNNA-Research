module

public import LocalStar.FinEnergy
public import Foundation.OrderEstimates

@[expose] public section

/-!
# Task 06 — A3. Rational two-sided bounds between edge energy and the vertex `ℓ²` sum

For `b ≥ 1` and every finitely supported potential `u ∈ F₀(b)` (energy convention of
`FinEnergy`: each parent→child edge once, no factor):

  `c_b · S₀(u,u) ≤ E₀(u) ≤ C_b · S₀(u,u)`,  `c_b = (b−1)² / (2(b+1))`,  `C_b = 2(b+1)`

(`coercive_lower`, `coercive_upper`), and `c_b > 0` for `b ≥ 2` (`cLow_pos`).

**Proof of the lower bound (checked constant).**  Write the energy as a sum over outward stars,
`E₀(u) = Σ_{v} Σ_{c} (u(c::v) − u(v))²` (`energyT_Tfull_star`).  For every `α > 0` the edge
inequality `(q − p)² ≥ (1 − α) p² + (1 − α⁻¹) q²` holds (`edge_lower`: the difference is
`α (p − α⁻¹ q)²`).  Every vertex is the parent of exactly `b` edges and the child of at most one
(`sumL_ballL_kids`: the children of the ball `T_m` are `T_{m+1}` minus the root), so for
`0 < α ≤ 1`, `E₀(u) ≥ ((1 − α) b + (1 − α⁻¹)) S₀(u,u)` (`energy_lower_alpha`).  With
`α = (b+1)/(2b)` the constant is exactly `(b−1)²/(2(b+1))` (`const_identity`).  The root has only
`b` edges; this only helps.

**Upper bound.** `(q − p)² ≤ 2q² + 2p²`, each vertex has at most `b + 1` incident edges.

**`b = 1` (`FinCoerciveB1`).** Energy is still positive definite on `F₀(1)` (`energy0_pos_def`), but
no positive constant works: the long-path test potentials are treated in `FinCoerciveB1`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Energy

open FTree Ground

variable {b : TreeN}

theorem two_pos' : (𝟘 : QStar) < 𝟙 + 𝟙 := by
  have h := add_lt_add_of_lt_of_le (zero_lt_one (K := QStar)) zero_le_one
  rw [zero_add] at h
  exact h

/-! ## Star form of the energy on `T_m` -/

/-- Sums over the edges of a finite subtree, organised by outward stars. -/
theorem sumL_edges_star (T : FTree b) (G : Word.Edge (Child b) → QStar) :
    sumL T.edges G =
      sumL T.verts (fun v => sumC b (fun c => ind (present T v c) * G (Word.edgeTo v c))) := by
  rw [sumL_edges, sumL_congr (fun z _ => parentEdge_sum T z _), sumL_swap]
  refine sumL_congr fun v _ => ?_
  rw [sumL_sumC_swap]
  exact sumC_congr fun c => sumL_pt T.nodup (c :: v) _

/-- **Star form**: if `f` vanishes from depth `m`, its energy on `T_m` is
`Σ_{v ∈ T_m} Σ_c (f(c::v) − f(v))²` (all `b` children counted, the absent ones contribute zero). -/
theorem energyT_Tfull_star {f : Word (Child b) → QStar} {m : TreeN} (hf : VanishFrom f m) :
    energyT (Tfull b m) f =
      sumL (ballL b m) (fun v => sumC b (fun c => (f (c :: v) + -f v) * (f (c :: v) + -f v))) := by
  unfold energyT ebilT
  rw [sumL_edges_star]
  refine sumL_congr fun v _ => sumC_congr fun c => ?_
  show ind (memB (c :: v) (ballL b m)) * ((f (c :: v) + -f v) * (f (c :: v) + -f v)) = _
  cases hm : memB (c :: v) (ballL b m) with
  | true => rw [ind_true, one_mul]
  | false =>
    have hlt : PathLT m (succ (depth v)) :=
      match TreeN.le_or_lt (succ (depth v)) m with
      | Or.inl h => absurd ((Tfull_mem (b := b) m (c :: v)).mpr h) ((memB_false_iff _ _).mp hm)
      | Or.inr h => h
    have h1 : PathLE m (depth v) := TreeN.le_of_lt_succ hlt
    have h2 : PathLE m (depth (c :: v)) := TreeN.le_trans h1 (TreeN.le_of_lt (TreeN.lt_succ_self _))
    rw [ind_false, zero_mul, hf _ h1, hf _ h2, neg_zero, add_zero, zero_mul]

/-- Sum over the children of a level. -/
theorem sumL_levelL_kids (g : Word (Child b) → QStar) (n : TreeN) :
    sumL (levelL b n) (fun v => sumC b (fun c => g (c :: v))) = sumL (levelL b (succ n)) g := by
  show _ = sumL (bindL kids (levelL b n)) g
  rw [sumL_bindL]
  exact sumL_congr fun w _ => (sumL_kids w g).symm

/-- **Children of a ball**: the children of the vertices of `T_m`, together with the root, are
exactly the vertices of `T_{m+1}`. -/
theorem sumL_ballL_kids (g : Word (Child b) → QStar) :
    (m : TreeN) → sumL (ballL b m) (fun v => sumC b (fun c => g (c :: v))) + g [] =
      sumL (ballL b (succ m)) g
  | [] => by
    show sumL (levelL b []) (fun v => sumC b (fun c => g (c :: v))) + g [] =
      sumL (appL [[]] (levelL b (succ []))) g
    rw [sumL_appL, sumL_levelL_kids]
    show _ = g [] + 𝟘 + _
    rw [add_zero, add_comm]
  | u :: m => by
    cases u
    show sumL (appL (ballL b m) (levelL b (succ m))) (fun v => sumC b (fun c => g (c :: v))) + g [] =
      sumL (appL (ballL b (succ m)) (levelL b (succ (succ m)))) g
    rw [sumL_appL, sumL_appL, sumL_levelL_kids, ← sumL_ballL_kids g m, add_right_comm]

/-! ## Edge inequalities -/

theorem rearr5 (P a Q i T : QStar) : P + -a + (Q + -i) + (a + i + -T) = Q + P + -T := by
  rw [add_add_add_comm P (-a) Q (-i), add_assoc (P + Q), ← add_assoc (-a + -i) (a + i) (-T),
    add_add_add_comm (-a) (-i) a i, neg_add_cancel, neg_add_cancel, add_zero, zero_add, add_comm P Q]

theorem rearr7 (B : QStar) : B + B + (-B + -𝟙) + (𝟙 + 𝟙) = B + 𝟙 := by
  rw [add_add_add_comm B B (-B) (-𝟙), add_neg_cancel, zero_add, add_assoc B (-𝟙),
    ← add_assoc (-𝟙) 𝟙 𝟙, neg_add_cancel, zero_add]

theorem rearr8 (Q B : QStar) : Q + (-B + -B) + 𝟙 + (B + B + (B + B)) = Q + (B + B) + 𝟙 := by
  rw [add_right_comm Q (-B + -B) 𝟙, add_assoc (Q + 𝟙) (-B + -B), ← add_assoc (-B + -B) (B + B) (B + B),
    add_add_add_comm (-B) (-B) B B, neg_add_cancel, add_zero, zero_add, add_right_comm Q 𝟙 (B + B)]

/-- **Edge inequality** (`α > 0`): `(1 − α) p² + (1 − α⁻¹) q² ≤ (q − p)²`; the difference is
`α (p − α⁻¹ q)²`. -/
theorem edge_lower {α : QStar} (hα : 𝟘 < α) (p q : QStar) :
    (𝟙 + -α) * (p * p) + (𝟙 + -inv α) * (q * q) ≤ (q + -p) * (q + -p) := by
  have hαne : α ≠ 𝟘 := ne_zero_of_pos hα
  have hsq : 𝟘 ≤ α * ((p + -(inv α * q)) * (p + -(inv α * q))) :=
    mul_nonneg (le_of_lt hα) (mul_self_nonneg _)
  have e1 : α * ((𝟙 + 𝟙) * (p * (inv α * q))) = (𝟙 + 𝟙) * (p * q) * (α * inv α) := by
    rw [mul_left_comm p (inv α) q, mul_left_comm (𝟙 + 𝟙) (inv α) (p * q),
      ← mul_assoc α (inv α) ((𝟙 + 𝟙) * (p * q)), mul_comm (α * inv α)]
  have e2 : α * (inv α * q * (inv α * q)) = inv α * (q * q) * (α * inv α) := by
    rw [mul_mul_mul_comm (inv α) q (inv α) q, mul_assoc (inv α) (inv α) (q * q),
      ← mul_assoc α (inv α), mul_comm (α * inv α)]
  have hexp : α * ((p + -(inv α * q)) * (p + -(inv α * q))) =
      α * (p * p) + inv α * (q * q) + -((𝟙 + 𝟙) * (p * q)) := by
    rw [add_mul_self, neg_mul_neg, mul_neg, mul_neg, left_distrib, left_distrib, mul_neg, e1, e2,
      mul_inv_self hαne, mul_one, mul_one]
    exact add_right_comm _ _ _
  have hsum : (𝟙 + -α) * (p * p) + (𝟙 + -inv α) * (q * q) +
      α * ((p + -(inv α * q)) * (p + -(inv α * q))) = (q + -p) * (q + -p) := by
    rw [hexp, sq_sub_eq, right_distrib, right_distrib, one_mul, one_mul, neg_mul, neg_mul]
    exact rearr5 _ _ _ _ _
  rw [← hsum]
  have h := add_le_add_left ((𝟙 + -α) * (p * p) + (𝟙 + -inv α) * (q * q)) hsq
  rw [add_zero] at h
  exact h

/-! ## The two bounds on `T_m` -/

/-- The vertex `ℓ²` sum over `T_m`. -/
theorem pairT_Tfull_self (m : TreeN) (f : Word (Child b) → QStar) :
    pairT (Tfull b m) f f = sumL (ballL b m) (fun v => f v * f v) := rfl

/-- `K = Σ_{v ∈ T_m} Σ_c f(c::v)² = S − f(root)²` for `f` vanishing from depth `m`. -/
theorem kids_sq_sum {f : Word (Child b) → QStar} {m : TreeN} (hf : VanishFrom f m) :
    sumL (ballL b m) (fun v => sumC b (fun c => f (c :: v) * f (c :: v))) + f [] * f [] =
      sumL (ballL b m) (fun v => f v * f v) := by
  rw [sumL_ballL_kids (fun v => f v * f v) m]
  have h := pairT_Tfull_extend (f := f) (g := f) (vanishFrom_mono hf (TreeN.le_of_lt
    (TreeN.lt_succ_self m))) (TreeN.le_of_lt (TreeN.lt_succ_self m))
  exact h

/-- **Generic lower bound** on `T_m` for `0 < α ≤ 1`. -/
theorem energy_lower_alpha {α : QStar} (hα : 𝟘 < α) (hαle : α ≤ 𝟙) {f : Word (Child b) → QStar}
    {m : TreeN} (hf : VanishFrom f m) :
    ((𝟙 + -α) * natCast b + (𝟙 + -inv α)) * sumL (ballL b m) (fun v => f v * f v) ≤
      energyT (Tfull b m) f := by
  rw [energyT_Tfull_star hf]
  refine le_trans ?_ (sumL_le fun v _ => sumC_le b fun c => edge_lower hα (f v) (f (c :: v)))
  have hK := kids_sq_sum hf
  have hsum : sumL (ballL b m) (fun v => sumC b (fun c => (𝟙 + -α) * (f v * f v) +
      (𝟙 + -inv α) * (f (c :: v) * f (c :: v)))) =
      (𝟙 + -α) * natCast b * sumL (ballL b m) (fun v => f v * f v) +
        (𝟙 + -inv α) * sumL (ballL b m) (fun v => sumC b (fun c => f (c :: v) * f (c :: v))) := by
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
    refine sumL_congr fun v _ => ?_
    rw [sumC_add, sumC_const, sumC_mul_left, ← mul_assoc (natCast b), mul_comm (natCast b) (𝟙 + -α)]
  rw [hsum]
  generalize sumL (ballL b m) (fun v => f v * f v) = S at hK ⊢
  generalize sumL (ballL b m) (fun v => sumC b (fun c => f (c :: v) * f (c :: v))) = K at hK ⊢
  have hi : 𝟙 ≤ inv α := by
    have h := inv_le_inv hα hαle
    rw [inv_one] at h
    exact h
  have hneg : 𝟘 ≤ -(𝟙 + -inv α) := by
    rw [neg_add, neg_neg]
    have h := add_le_add_left (-𝟙) hi
    rw [neg_add_cancel] at h
    exact h
  have h3 : (𝟙 + -inv α) * (f [] * f []) ≤ 𝟘 := by
    have h := mul_nonneg hneg (mul_self_nonneg (f []))
    rw [neg_mul] at h
    have h2 := neg_le_neg h
    rw [neg_zero, neg_neg] at h2
    exact h2
  rw [right_distrib, ← hK, left_distrib (𝟙 + -inv α) K]
  refine add_le_add_left _ ?_
  have h4 := add_le_add_left ((𝟙 + -inv α) * K) h3
  rw [add_zero] at h4
  exact h4

/-- **Generic upper bound** on `T_m`. -/
theorem energy_upper_T {f : Word (Child b) → QStar} {m : TreeN} (hf : VanishFrom f m) :
    energyT (Tfull b m) f ≤ (𝟙 + 𝟙) * (natCast b + 𝟙) * sumL (ballL b m) (fun v => f v * f v) := by
  rw [energyT_Tfull_star hf]
  refine le_trans (sumL_le fun v _ => sumC_le b fun c => edge_upper (f v) (f (c :: v))) ?_
  have hK := kids_sq_sum hf
  have hsum : sumL (ballL b m) (fun v => sumC b (fun c => (𝟙 + 𝟙) * (f (c :: v) * f (c :: v)) +
      (𝟙 + 𝟙) * (f v * f v))) =
      (𝟙 + 𝟙) * sumL (ballL b m) (fun v => sumC b (fun c => f (c :: v) * f (c :: v))) +
        (𝟙 + 𝟙) * natCast b * sumL (ballL b m) (fun v => f v * f v) := by
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
    refine sumL_congr fun v _ => ?_
    rw [sumC_add, sumC_const, sumC_mul_left, ← mul_assoc (natCast b), mul_comm (natCast b) (𝟙 + 𝟙)]
  rw [hsum]
  generalize sumL (ballL b m) (fun v => f v * f v) = S at hK ⊢
  generalize sumL (ballL b m) (fun v => sumC b (fun c => f (c :: v) * f (c :: v))) = K at hK ⊢
  have hKS : K ≤ S := by
    rw [← hK]
    have h := add_le_add_left K (mul_self_nonneg (f []))
    rw [add_zero] at h
    exact h
  have e : (𝟙 + 𝟙) * (natCast b + 𝟙) * S = (𝟙 + 𝟙) * S + (𝟙 + 𝟙) * natCast b * S := by
    rw [left_distrib, right_distrib, mul_one]
    exact add_comm _ _
  rw [e]
  refine add_le_add_right _ (mul_le_mul_of_nonneg_left (le_of_lt two_pos') hKS)

/-! ## The exact constant -/

/-- The edge weight `α = (b+1)/(2b)`. -/
def alphaB (b : TreeN) : QStar := (natCast b + 𝟙) * inv ((𝟙 + 𝟙) * natCast b)

/-- **The lower constant** `c_b = (b−1)² / (2(b+1))`. -/
def cLow (b : TreeN) : QStar :=
  (natCast b + -𝟙) * (natCast b + -𝟙) * inv ((𝟙 + 𝟙) * (natCast b + 𝟙))

/-- **The upper constant** `C_b = 2(b+1)`. -/
def cUp (b : TreeN) : QStar := (𝟙 + 𝟙) * (natCast b + 𝟙)

theorem natCast_add_one_pos (b : TreeN) : (𝟘 : QStar) < natCast b + 𝟙 := by
  have h := add_lt_add_of_le_of_lt (natCast_nonneg (K := QStar) b) zero_lt_one
  rw [add_zero] at h
  exact h

/-- **The constant identity** `(1 − α) B + (1 − α⁻¹) = (B−1)² / (2(B+1))` for `α = (B+1)/(2B)`,
checked in the field `QStar` (`B ≠ 0`, `B + 1 ≠ 0`). -/
theorem const_identity {B : QStar} (hB : B ≠ 𝟘) (hD : B + 𝟙 ≠ 𝟘) :
    (𝟙 + -((B + 𝟙) * inv ((𝟙 + 𝟙) * B))) * B + (𝟙 + -inv ((B + 𝟙) * inv ((𝟙 + 𝟙) * B))) =
      (B + -𝟙) * (B + -𝟙) * inv ((𝟙 + 𝟙) * (B + 𝟙)) := by
  have ht : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := two_ne_zero'
  have htB : (𝟙 + 𝟙) * B ≠ 𝟘 := mul_ne_zero' ht hB
  have htD : (𝟙 + 𝟙) * (B + 𝟙) ≠ 𝟘 := mul_ne_zero' ht hD
  generalize hD' : B + 𝟙 = D at hD htD ⊢
  generalize ht' : (𝟙 + 𝟙 : QStar) = t at ht htB htD ⊢
  have e1 : inv (D * inv (t * B)) = t * B * inv D := by
    rw [inv_mul_distrib hD (inv_ne_zero htB), inv_inv' htB, mul_comm]
  have e2 : (𝟙 + -(D * inv (t * B))) * B = B + -(D * inv t) := by
    have e : D * (inv t * inv B) * B = D * inv t * (inv B * B) := by
      rw [← mul_assoc D (inv t) (inv B), mul_assoc (D * inv t) (inv B) B]
    rw [right_distrib, one_mul, neg_mul, inv_mul_distrib ht hB, e, inv_mul_self hB, mul_one]
  rw [e1, e2, mul_comm _ (inv (t * D))]
  refine eq_inv_mul_of_mul_eq htD ?_
  have e3 : t * D * (D * inv t) = D * D := by
    have e : t * D * (D * inv t) = D * D * (t * inv t) := by
      rw [mul_comm t D, mul_mul_mul_comm D t D (inv t)]
    rw [e, mul_inv_self ht, mul_one]
  have e4 : t * D * (t * B * inv D) = t * (t * B) := by
    have e : t * D * (t * B * inv D) = t * (t * B) * (D * inv D) :=
      mul_mul_mul_comm t D (t * B) (inv D)
    rw [e, mul_inv_self hD, mul_one]
  rw [left_distrib, left_distrib, left_distrib, mul_neg, mul_neg, mul_one, e3, e4]
  have e5 : ∀ t D B : QStar, t * D * B + -(D * D) + (t * D + -(t * (t * B))) =
      D * (t * B + -D + t) + -(t * (t * B)) := by
    intro t D B
    calc t * D * B + -(D * D) + (t * D + -(t * (t * B)))
        = D * (t * B) + -(D * D) + D * t + -(t * (t * B)) := by
          rw [mul_comm t D, mul_assoc D t B, ← add_assoc]
      _ = D * (t * B + -D + t) + -(t * (t * B)) := by
        rw [← mul_neg D D, ← left_distrib, ← left_distrib]
  have e6 : t * B + -D + t = D := by
    rw [← ht', ← hD', two_mul', neg_add]
    exact rearr7 B
  rw [e5 t D B, e6]
  have e7 : (B + -𝟙) * (B + -𝟙) + t * (t * B) = D * D := by
    rw [← hD', ← ht', add_mul_self, add_mul_self, neg_mul_neg, mul_neg, mul_one, mul_one]
    repeat rw [two_mul']
    exact rearr8 _ _
  rw [← e7, add_assoc, add_neg_cancel, add_zero]

theorem natCast_ne_zero_pos {b : TreeN} (hb : PathLT TreeN.zero b) : natCast (K := QStar) b ≠ 𝟘 :=
  ne_zero_of_pos (natCast_pos hb)

theorem alphaB_pos {b : TreeN} (hb : PathLT TreeN.zero b) : 𝟘 < alphaB b :=
  mul_pos (natCast_add_one_pos b) (inv_pos (mul_pos two_pos' (natCast_pos hb)))

theorem alphaB_le_one {b : TreeN} (hb : PathLT TreeN.zero b) : alphaB b ≤ 𝟙 := by
  have h2B : 𝟘 < (𝟙 + 𝟙) * natCast (K := QStar) b := mul_pos two_pos' (natCast_pos hb)
  have hle : natCast b + 𝟙 ≤ (𝟙 + 𝟙) * natCast (K := QStar) b := by
    rw [two_mul']
    exact add_le_add_left _ (Wired.one_le_natCast hb)
  have h := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos h2B)) hle
  rw [mul_inv_self (ne_zero_of_pos h2B)] at h
  exact h

theorem cLow_eq {b : TreeN} (hb : PathLT TreeN.zero b) :
    (𝟙 + -alphaB b) * natCast b + (𝟙 + -inv (alphaB b)) = cLow b :=
  const_identity (natCast_ne_zero_pos hb) (ne_zero_of_pos (natCast_add_one_pos b))

/-- `c_b > 0` for `b ≥ 2`. -/
theorem cLow_pos {b : TreeN} (hb : PathLT TreeN.one b) : 𝟘 < cLow b := by
  have h1 : 𝟙 < natCast (K := QStar) b := by
    have h := natCast_lt (K := QStar) hb
    rw [natCast_one] at h
    exact h
  have hpos : 𝟘 < natCast (K := QStar) b + -𝟙 := by
    have h := add_lt_add_right (-𝟙) h1
    rw [add_neg_cancel] at h
    exact h
  exact mul_pos (mul_pos hpos hpos) (inv_pos (mul_pos two_pos' (natCast_add_one_pos b)))

theorem cUp_pos (b : TreeN) : 𝟘 < cUp b := mul_pos two_pos' (natCast_add_one_pos b)

/-! ## The two bounds on `F₀(b)` -/

/-- **Lower bound** (`b ≥ 1`): `c_b · S₀(u,u) ≤ E₀(u)` with `c_b = (b−1)²/(2(b+1))`. -/
theorem coercive_lower {b : TreeN} (hb : PathLT TreeN.zero b) (u : FinPot b) :
    cLow b * pair0 u u ≤ energy0 u := by
  have hv := u.vanishFrom
  rw [energy0_eq_energyT hv, pair0_eq (vanishFrom_mono hv (TreeN.le_of_lt (TreeN.lt_succ_self _))),
    pairT_Tfull_self, ← cLow_eq hb]
  exact energy_lower_alpha (alphaB_pos hb) (alphaB_le_one hb) hv

/-- **Upper bound** (every `b`): `E₀(u) ≤ C_b · S₀(u,u)` with `C_b = 2(b+1)`. -/
theorem coercive_upper (u : FinPot b) : energy0 u ≤ cUp b * pair0 u u := by
  have hv := u.vanishFrom
  rw [energy0_eq_energyT hv, pair0_eq (vanishFrom_mono hv (TreeN.le_of_lt (TreeN.lt_succ_self _))),
    pairT_Tfull_self]
  exact energy_upper_T hv

/-- **A3, bundled** (`b ≥ 2`): `0 < c_b`, and `c_b S₀ ≤ E₀ ≤ C_b S₀` on `F₀(b)`. -/
theorem coercive_bounds {b : TreeN} (hb : PathLT TreeN.one b) :
    𝟘 < cLow b ∧ ∀ u : FinPot b, cLow b * pair0 u u ≤ energy0 u ∧ energy0 u ≤ cUp b * pair0 u u :=
  ⟨cLow_pos hb, fun u => ⟨coercive_lower (Wired.zero_lt_of_one_lt hb) u, coercive_upper u⟩⟩

end Energy

end LocalStar
end
