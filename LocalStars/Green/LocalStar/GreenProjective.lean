module

public import LocalStar.GreenCore

@[expose] public section

/-!
# Task 05 — A3. Projective consistency of the inverse responses

For nonempty duplicate-free terminal enumerations `B ⊆ C` the inverse responses satisfy

  `G_B(x,y) = G_C(x,y)`   for all `x, y ∈ B`   (`Ginv_projective`).

Derivation (no additional law is assumed):

* `schurStep_solve`, `schurSeq_solve` — finite linear-system identity: if `M u = j` on a carrier
  `L` and `j` vanishes at the eliminated vertices `l ⊆ L`, then the Schur-eliminated matrix
  `schurSeq M l` still satisfies `(schurSeq M l) u = j` on `L` (no pivot hypothesis is needed for
  this direction);
* `Klim_schur_compat` (Task 04): `schurSeq (Klim C) (C \ B) = Klim B` entrywise;
* the column of `G_C` at `y ∈ B` therefore solves the `B`-system of `Klim B`, and uniqueness
  (`Ginv_unique`, from `Klim_pos_def`) identifies it with the column of `G_B`.

Schur consistency of the *responses* is **not** equality of principal submatrices of the
responses; it is the *inverse* responses whose principal entries agree (see `GreenTests` for an
exact two-terminal regression detecting the difference).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-! ## Schur elimination preserves solutions with zero source at the eliminated vertices -/

/-- One elimination step. -/
theorem schurStep_solve {L : List (Word (Child b))} {M : WOp b} {u j : Word (Child b) → QStar}
    (h : ∀ x, InL x L → sumL L (fun z => M x z * u z) = j x) {v : Word (Child b)} (hv : InL v L)
    (hj : j v = 𝟘) : ∀ x, InL x L → sumL L (fun z => schurStep M v x z * u z) = j x := by
  intro x hx
  unfold schurStep
  rw [sumL_congr (g := fun z => M x z * u z + -(M x v * inv (M v v) * (M v z * u z))) (fun z _ => by
    rw [right_distrib, neg_mul, mul_right_comm (M x v) (M v z), mul_assoc (M x v * inv (M v v))]),
    sumL_add, sumL_neg, sumL_mul_left, h x hx, h v hv, hj, mul_zero, neg_zero, add_zero]

/-- Successive elimination along a list of vertices with zero source. -/
theorem schurSeq_solve {L : List (Word (Child b))} :
    (l : List (Word (Child b))) → {M : WOp b} → {u j : Word (Child b) → QStar} →
    (∀ x, InL x L → sumL L (fun z => M x z * u z) = j x) → (∀ v, InL v l → InL v L) →
    (∀ v, InL v l → j v = 𝟘) → ∀ x, InL x L → sumL L (fun z => schurSeq M l x z * u z) = j x
  | [], _, _, _, h, _, _ => h
  | v :: l, _, _, _, h, hsub, hj =>
    schurSeq_solve l (schurStep_solve h (hsub v (Or.inl rfl)) (hj v (Or.inl rfl)))
      (fun w hw => hsub w (Or.inr hw)) (fun w hw => hj w (Or.inr hw))

/-! ## The complementary list `C \ B` -/

/-- The listed elements not selected by `P`, in order. -/
def dropL {α : Type} (P : α → Bool) : List α → List α
  | [] => []
  | a :: l => match P a with
    | true => dropL P l
    | false => a :: dropL P l

theorem mem_dropL {α : Type} (P : α → Bool) (x : α) :
    (l : List α) → (InL x (dropL P l) ↔ InL x l ∧ P x = false)
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)
  | a :: l => by
    have ih := mem_dropL P x l
    unfold dropL
    cases hP : P a with
    | true =>
      refine ⟨fun h => ⟨Or.inr (ih.mp h).1, (ih.mp h).2⟩, fun ⟨h1, h2⟩ => ?_⟩
      cases h1 with
      | inl e => rw [e, hP] at h2; exact nomatch h2
      | inr h => exact ih.mpr ⟨h, h2⟩
    | false =>
      refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · cases h with
        | inl e => exact ⟨Or.inl e, by rw [e]; exact hP⟩
        | inr h => exact ⟨Or.inr (ih.mp h).1, (ih.mp h).2⟩
      · cases h1 with
        | inl e => exact Or.inl e
        | inr h => exact Or.inr (ih.mpr ⟨h, h2⟩)

theorem nodup_dropL {α : Type} (P : α → Bool) : (l : List α) → NodupL l → NodupL (dropL P l)
  | [], _ => trivial
  | a :: l, ⟨ha, hl⟩ => by
    unfold dropL
    cases P a with
    | true => exact nodup_dropL P l hl
    | false => exact ⟨fun h => ha ((mem_dropL P a l).mp h).1, nodup_dropL P l hl⟩

/-- The column of the derived response vanishes off the terminal carrier. -/
theorem Klim_col_zero (hb : PathLT TreeN.one b) (B : Terminals b) {z : Word (Child b)}
    (hz : ¬ InL z B.list) (x : Word (Child b)) : Klim B x z = 𝟘 :=
  dtnMatS_col_zero (levelShunt_nonneg _ _ (Ginf_nonneg hb)) (terminals_nonempty B _
    (cutoff_admissible B)) (fun _ => Terminals.memB_false hz) x

/-- Sums of a derived-response row over a larger carrier reduce to the terminal carrier. -/
theorem Klim_row_sum_sub (hb : PathLT TreeN.one b) {B C : Terminals b}
    (hsub : ∀ z, InL z B.list → InL z C.list) (u : Word (Child b) → QStar) (x : Word (Child b)) :
    sumL C.list (fun z => Klim B x z * u z) = mv B (Klim B) u x :=
  (sumL_sub_carrier B.nodup C.nodup hsub (fun z _ hz => by
    show Klim B x z * u z = 𝟘
    rw [Klim_col_zero hb B hz, zero_mul])).symm

/-- Schur compatibility in the `B ⊆ C` form: eliminating `C \ B` from `Klim C` gives `Klim B`. -/
theorem Klim_schur_sub (hb : PathLT TreeN.one b) {B C : Terminals b}
    (hsub : ∀ z, InL z B.list → InL z C.list) (x y : Word (Child b)) :
    schurSeq (Klim C) (dropL B.memB C.list) x y = Klim B x y := by
  refine Klim_schur_compat hb (nodup_dropL _ _ C.nodup) (fun z => ⟨fun hz => ?_, fun h => ?_⟩)
    (fun z hz hzB => ?_) x y
  · cases hm : B.memB z with
    | true => exact Or.inl (Terminals.mem_of_memB hm)
    | false => exact Or.inr ((mem_dropL _ z _).mpr ⟨hz, hm⟩)
  · cases h with
    | inl h => exact hsub z h
    | inr h => exact ((mem_dropL _ z _).mp h).1
  · have h2 := ((mem_dropL _ z _).mp hz).2
    rw [Terminals.memB_true hzB] at h2
    exact nomatch h2

/-- **Projective identity** (A3): for `B ⊆ C`, `G_B(x,y) = G_C(x,y)` for all `x, y ∈ B`. -/
theorem Ginv_projective (hb : PathLT TreeN.one b) {B C : Terminals b}
    (hsub : ∀ z, InL z B.list → InL z C.list) {x y : Word (Child b)} (hx : InL x B.list)
    (hy : InL y B.list) : Ginv C x y = Ginv B x y := by
  have hC : ∀ w, InL w C.list → sumL C.list (fun z => Klim C w z * Ginv C z y) = pt y w :=
    fun w hw => Ginv_right hb C w y hw (hsub y hy)
  have hS := schurSeq_solve (dropL B.memB C.list) hC (fun v hv => ((mem_dropL _ v _).mp hv).1)
    (fun v hv => pt_ne (fun e => by
      have h2 := ((mem_dropL _ v _).mp hv).2
      rw [e, Terminals.memB_true hy] at h2
      exact nomatch h2))
  refine Ginv_unique hb B (u := fun z => Ginv C z y) (fun w hw => ?_) x hx
  rw [← Klim_row_sum_sub hb hsub, ← hS w (hsub w hw)]
  exact sumL_congr fun z _ => by rw [Klim_schur_sub hb hsub]

end Green

end LocalStar
end
