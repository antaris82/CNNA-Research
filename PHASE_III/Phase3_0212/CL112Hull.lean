import Rootless_Global.G734GreenOverlapAndDtNInverse
-- CL-112 (claim 309f06209b0b496791b4d615b33cea0a): accepted candidate file candidates/CL-112/309f06209b0b496791b4d615b33cea0a/CL112Hull.lean, body verbatim; integrated as native module Phase3_0212.CL112Hull.

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf112Side (e : E) (x : V) : Bool :=
    letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x) :=
        omegaConeDecidable _ _
    decide (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) x)

theorem gf112_side_diff_iff (e : E) (x y : V) :
    gf112Side e x ≠ gf112Side e y ↔ omegaEdgeSeparatesTerminals e.1 e.2 x y := by
    let C := fun v : V => OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) v
    change gf112Side e x ≠ gf112Side e y ↔ (¬ C x ∧ C y) ∨ (C x ∧ ¬ C y)
    letI : Decidable (C x) := omegaConeDecidable _ _
    letI : Decidable (C y) := omegaConeDecidable _ _
    have htrue : ∀ v, C v → gf112Side e v = true := fun v h => @decide_eq_true (C v) (omegaConeDecidable _ _) h
    have hfalse : ∀ v, ¬ C v → gf112Side e v = false := fun v h => @decide_eq_false (C v) (omegaConeDecidable _ _) h
    by_cases hx : C x <;> by_cases hy : C y
    · constructor
      · intro hn
        exact (hn ((htrue x hx).trans (htrue y hy).symm)).elim
      · intro h
        exact (h.elim (fun h => h.1 hx) (fun h => h.2 hy)).elim
    · constructor
      · intro _
        exact Or.inr ⟨hx,hy⟩
      · intro _ h
        exact Bool.noConfusion ((htrue x hx).symm.trans (h.trans (hfalse y hy)))
    · constructor
      · intro _
        exact Or.inl ⟨hx,hy⟩
      · intro _ h
        exact Bool.noConfusion ((hfalse x hx).symm.trans (h.trans (htrue y hy)))
    · constructor
      · intro hn
        exact (hn ((hfalse x hx).trans (hfalse y hy).symm)).elim
      · intro h
        exact (h.elim (fun h => hy h.2) (fun h => hx h.1)).elim

def gf112Apart (x y : V) (e : E) : Bool :=
    decide (gf112Side e x ≠ gf112Side e y)

theorem gf112_apart_path (x y : V) (e : E) :
    gf112Apart x y e = memB e (omegaComputedPairHullEdges x y) := by
    have hp : gf112Apart x y e = true ↔ memB e (omegaComputedPairHullEdges x y) = true :=
        (decide_eq_true_iff).trans ((gf112_side_diff_iff e x y).trans
            ((omegaComputedPairHullEdges_mem_iff x y e).symm.trans (memB_iff e _).symm))
    cases h₁ : gf112Apart x y e <;> cases h₂ : memB e (omegaComputedPairHullEdges x y)
    · rfl
    · exact Bool.noConfusion (h₁.symm.trans (hp.mpr h₂))
    · exact Bool.noConfusion (h₂.symm.trans (hp.mp h₁))
    · rfl

private theorem gf112_count_sum {α : Type} (p : α → Bool) (L : List α) :
    sumL L (fun e => if p e then (𝟙 : QStar) else 𝟘) = natCast (countP p L) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
        rw [sumL_cons]
        cases hb : p e
        · rw [countP, hb]
          change (𝟘 : QStar) + sumL L _ = natCast (countP p L)
          rw [zero_add, ih]
        · rw [countP, hb]
          change (𝟙 : QStar) + sumL L _ = natCast (TreeN.succ (countP p L))
          rw [ih]
          rfl

theorem gf112_count_hull (a : V) (B : List V) (ha : InL a B) (x y : V)
    (hx : InL x B) (hy : InL y B) :
    countP (gf112Apart x y) (omegaComputedTerminalHullEdges a B) =
        omegaComputedDistance x y := by
    let P := omegaComputedPairHullEdges x y
    let F := omegaComputedTerminalHullEdges a B
    change countP (gf112Apart x y) F = _
    rw [countP_congr (fun e => gf112_apart_path x y e), ← r190CommonAnchorEdges_diagonal x y]
    change countP (fun e => memB e P) F = countP (fun e => memB e P) P
    apply natCast_injective (K := QStar)
    rw [← gf112_count_sum, ← gf112_count_sum]
    symm
    have hn : NodupL P := omegaConfluentPath_edges_nodup x y (omegaComputedConfluentPath x y)
    apply sumL_sub_carrier hn (omegaComputedTerminalHullEdges_nodup _ _)
    · intro e he
      exact (omegaComputedTerminalHullEdges_mem_iff a B ha e).mpr
          ⟨x, hx, y, hy, (omegaComputedPairHullEdges_mem_iff x y e).mp he⟩
    · intro e _ he
      rw [memB_false he]
      rfl

def gf112Pow (c : QStar) (n : TreeN) : QStar :=
    UnaryPath.iterate (fun x => c*x) n 𝟙

theorem gf112_pow_succ (c : QStar) (n : TreeN) :
    gf112Pow c (TreeN.succ n) = c*gf112Pow c n := rfl

def gf112Factor (c : QStar) (x y : V) (e : E) : QStar :=
    if gf112Apart x y e then c else 𝟙

def gf112Product (c : QStar) (x y : V) : List E → QStar
    | [] => 𝟙
    | e :: l => gf112Factor c x y e * gf112Product c x y l

theorem gf112_product_count (c : QStar) (x y : V) (F : List E) :
    gf112Product c x y F = gf112Pow c (countP (gf112Apart x y) F) := by
    induction F with
    | nil => rfl
    | cons e F ih =>
        change gf112Factor c x y e * gf112Product c x y F = _
        rw [ih, gf112Factor]
        cases hb : gf112Apart x y e
        · rw [countP, hb]
          change 𝟙 * _ = _
          rw [one_mul]
        · rw [countP, hb]
          rfl

theorem gf112_hull_product (c : QStar) (a : V) (B : List V) (ha : InL a B)
    (x y : V) (hx : InL x B) (hy : InL y B) :
    gf112Product c x y (omegaComputedTerminalHullEdges a B) =
        gf112Pow c (omegaComputedDistance x y) := by
    rw [gf112_product_count, gf112_count_hull a B ha x y hx hy]

theorem gf112_signature_injective (a : V) (B : List V) (ha : InL a B)
    (x y : V) (hx : InL x B) (hy : InL y B)
    (h : ∀ e, InL e (omegaComputedTerminalHullEdges a B) → gf112Side e x = gf112Side e y) : x = y := by
    by_cases hxy : x = y
    · exact hxy
    · have he : countP (gf112Apart x y) (omegaComputedTerminalHullEdges a B) = TreeN.zero := by
        apply natCast_injective (K := QStar)
        rw [← gf112_count_sum]
        apply sumL_eq_zero
        intro e hm
        have hf : gf112Apart x y e = false := decide_eq_false (fun hh => hh (h e hm))
        rw [hf]
        rfl
      rw [gf112_count_hull a B ha x y hx hy] at he
      exact (omegaConfluentDistance_ne_zero x y _ hxy he).elim

theorem gf112_zero_power (n : TreeN) (hn : n ≠ TreeN.zero) : gf112Pow 𝟘 n = 𝟘 := by
    cases n with
    | nil => exact (hn rfl).elim
    | cons u n =>
        cases u
        change gf112Pow 𝟘 (TreeN.succ n) = 𝟘
        rw [gf112_pow_succ, zero_mul]

theorem gf112_full_dephase (a : V) (B : List V) (ha : InL a B)
    (x y : V) (hx : InL x B) (hy : InL y B) :
    gf112Product 𝟘 x y (omegaComputedTerminalHullEdges a B) =
        if x = y then 𝟙 else 𝟘 := by
    rw [gf112_hull_product 𝟘 a B ha x y hx hy]
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl, omegaComputedDistance_self_zero]
      rfl
    · rw [ite_eq_right hxy]
      exact gf112_zero_power (omegaComputedDistance x y) (omegaConfluentDistance_ne_zero x y _ hxy)

end LocalStar.Rootless
