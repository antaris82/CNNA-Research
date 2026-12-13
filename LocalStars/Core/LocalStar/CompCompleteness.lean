module

public import LocalStar.ModCompletion

@[expose] public section

/-!
# Task 07 — A/C. Unrestricted sequential completeness of `Comp Q`: exact characterization

This module works with the Task 06 completion `Comp Q` itself (no new carrier).  It quantifies over
**arbitrary** sequences of quotient classes `f : TreeN → Comp Q` — no representative data.

**Definitions.**
* `CompCauchyMod Q f ν` — `f` is Cauchy for the completed squared distance `cdist2`, with the
  supplied modulus `ν` (`d²(f i, f j) ≤ 2^{−k}·2^{−k}` for `i, j ≥ ν k`).
* `CompConvergesTo f L` / `CompConvMod f L μ` — convergence without / with an output modulus.
* `CompComplete Q`, `CompCompleteMod Q` — the two unrestricted completeness statements.
* `CompCauchyApprox Q` — the **missing principle**: every quotient-class Cauchy sequence with a
  modulus admits a *sequence* of finitely supported approximants `u : TreeN → F₀(b)` with an error
  schedule.  Pointwise existence of approximants (which holds, `exists_approx`) is *not* this
  principle; the principle is the sequence-level selection.
* `CompCauchyLifting Q`, `CompSeqLifting Q` — representative lifting principles;
  `FinPotChoice b` — countable choice with values in `F₀(b)`.  All are `Prop`s used only as explicit
  hypotheses; none is asserted.

**Results (all proved).**
* `cdist2_comm`, `cdist2_tri` (quadratic triangle inequality `d²(x,z) ≤ 2d²(x,y) + 2d²(y,z)` in
  `TreeRStar`), `eq_of_cdist2_eq_zero`, `comp_limit_unique`.
* `convMod_of_converges`: a limit of a Cauchy sequence with modulus `ν` is reached with modulus
  `k ↦ ν (k+1)`; hence `CompComplete Q ↔ CompCompleteMod Q` (`completeMod_iff_complete`).
* `complete_of_approx`: **`CompCauchyApprox Q` suffices** for completeness with an explicit output
  modulus (through the Task 06 `Tower`).
* `approx_of_complete`: **completeness implies `CompCauchyApprox Q`** (the limit has *one*
  representative, obtained at `Prop` level; density gives the approximants).
* `complete_iff_approx`: the exact equivalence.
* Sufficient premises: `CompCauchyLifting`, `CompSeqLifting`, `CompSeqApprox`, `FinPotChoice`.
* `complete_of_exists_lift`: every quotient-class Cauchy sequence that propositionally admits a
  sequence of representatives converges (strictly more than `Tower`, which carries the data).

The unconditional statement `CompComplete Q` is **not** proved here.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Energy

variable {b : TreeN}

/-! ## Arithmetic of the dyadic squared tolerances -/

/-- The squared dyadic tolerance `E k = 2^{−k}·2^{−k}`. -/
def epsq (k : TreeN) : QStar := eps k * eps k

theorem epsq_nonneg' (k : TreeN) : 𝟘 ≤ epsq k := mul_self_nonneg _

theorem two_nonneg_q : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := le_of_lt (lt_of_lt_of_le zero_lt_one (by
  have h := add_le_add_left (𝟙 : QStar) zero_le_one
  rw [add_zero] at h
  exact h))

/-- `2 E(k+1) + 2 E(k+1) = E k` (as an inequality). -/
theorem two_epsq_le (k : TreeN) :
    (𝟙 + 𝟙) * epsq (succ k) + (𝟙 + 𝟙) * epsq (succ k) ≤ epsq k := by
  unfold epsq
  rw [← eps_succ_add k, add_mul_self]
  generalize eps (K := QStar) (succ k) * eps (succ k) = E
  rw [two_mul' E]
  exact le_of_eq (add4_assoc E)

theorem epsq_le_eps (k : TreeN) : epsq k ≤ eps k := by
  have h1 := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
  rw [mul_one] at h1
  exact h1

theorem epsq_mono {m n : TreeN} (h : PathLE m n) : epsq n ≤ epsq m :=
  mul_le_mul (eps_nonneg _) (eps_le_eps h) (eps_nonneg _) (eps_le_eps h)

theorem two_slack (A B d : QStar) :
    (𝟙 + 𝟙) * (A + d) + (𝟙 + 𝟙) * (B + d) = ((𝟙 + 𝟙) * A + (𝟙 + 𝟙) * B) + ((d + d) + (d + d)) := by
  rw [left_distrib, left_distrib, two_mul' d]
  exact add_add_add_comm _ _ _ _

theorem four_eps (j : TreeN) :
    (eps (K := QStar) (succ (succ j)) + eps (succ (succ j))) +
      (eps (succ (succ j)) + eps (succ (succ j))) = eps j := by
  rw [eps_succ_add, eps_succ_add]

/-! ## The completed squared distance: symmetry, triangle, null distance -/

section Dist

variable {Q : PosForm b}

theorem cdist2_cls (X Y : MC Q) :
    cdist2 (cls X) (cls Y) = mkR (MC.pairCSeq (MC.sub X Y) (MC.sub X Y)) := rfl

theorem cdist2_comm (x y : Comp Q) : cdist2 x y = cdist2 y x := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact mkR_sound (seqEquiv_of_eq fun n => Q.sq_sub_comm _ _)

theorem cdist2_embed (u v : FinPot b) : cdist2 (embed Q u) (embed Q v) = ofQ (Q.sq (u.sub v)) :=
  mkR_sound (seqEquiv_of_eq fun _ => rfl)

theorem cdist2_nonneg (x y : Comp Q) : (𝟘 : TreeRStar) ≤ cdist2 x y := cnorm2_nonneg _

/-- **Quadratic triangle inequality** for the completed squared distance. -/
theorem cdist2_tri {x y z : Comp Q} {e1 e2 : QStar} (h1 : cdist2 x y ≤ ofQ e1)
    (h2 : cdist2 y z ≤ ofQ e2) : cdist2 x z ≤ ofQ ((𝟙 + 𝟙) * e1 + (𝟙 + 𝟙) * e2) := by
  revert h1 h2
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  rename_i X Y Z
  intro h1 h2
  apply TreeR.le_of_forall_le_add_eps
  intro j
  rw [← ofQ_add]
  obtain ⟨N1, hN1⟩ := eventually_le_of_mkR_le h1 (succ (succ j))
  obtain ⟨N2, hN2⟩ := eventually_le_of_mkR_le h2 (succ (succ j))
  refine mkR_le_ofQ (maxN N1 N2) fun n hn => ?_
  show Q.sq ((X.seq n).sub (Z.seq n)) ≤ _
  rw [Q.sq_congr (sub_add_sub_eqv _ (Y.seq n) _)]
  refine le_trans (Q.sq_add_le _ _) ?_
  have a1 : Q.sq ((X.seq n).sub (Y.seq n)) ≤ e1 + eps (succ (succ j)) :=
    hN1 n (TreeN.le_of_maxN_le_left hn)
  have a2 : Q.sq ((Y.seq n).sub (Z.seq n)) ≤ e2 + eps (succ (succ j)) :=
    hN2 n (TreeN.le_of_maxN_le_right hn)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left two_nonneg_q a1)
    (mul_le_mul_of_nonneg_left two_nonneg_q a2)) ?_
  rw [two_slack, four_eps]
  exact TOField.le_refl _

/-- Dyadic form of the triangle inequality. -/
theorem cdist2_tri_eps {x y z : Comp Q} {k : TreeN} (h1 : cdist2 x y ≤ ofQ (epsq (succ k)))
    (h2 : cdist2 y z ≤ ofQ (epsq (succ k))) : cdist2 x z ≤ ofQ (epsq k) :=
  TreeR.le_trans (cdist2_tri h1 h2) (ofQ_le_ofQ (two_epsq_le k))

/-- Monotonicity of the dyadic tolerance in `TreeRStar`. -/
theorem le_epsq_mono {z : TreeRStar} {m n : TreeN} (h : z ≤ ofQ (epsq n)) (hmn : PathLE m n) :
    z ≤ ofQ (epsq m) :=
  TreeR.le_trans h (ofQ_le_ofQ (epsq_mono hmn))

theorem sub_zero_eqv (u : FinPot b) : FinPot.Eqv (u.sub FinPot.zero) u := fun x => by
  show u.fn x + -𝟘 = u.fn x
  rw [neg_zero, add_zero]

/-- Two classes at completed distance zero coincide. -/
theorem eq_of_cdist2_eq_zero {x y : Comp Q} (h : cdist2 x y = 𝟘) : x = y := by
  revert h
  induction x using Quotient.ind
  induction y using Quotient.ind
  rename_i X Y
  intro h
  have h0 := (cpair_self_eq_zero (MC.sub X Y)).mp h
  have hr := (cls_eq_iff _ _).mp h0
  refine (cls_eq_iff _ _).mpr fun k => ?_
  obtain ⟨N, hN⟩ := hr k
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  change Q.sq (((X.seq n).sub (Y.seq n)).sub FinPot.zero) ≤ _ at h2
  rw [Q.sq_congr (sub_zero_eqv _)] at h2
  exact h2

/-- A completed distance below every dyadic tolerance vanishes. -/
theorem cdist2_eq_zero_of_le {x y : Comp Q} (h : ∀ k, cdist2 x y ≤ ofQ (epsq k)) :
    cdist2 x y = 𝟘 := by
  refine TreeR.le_antisymm ?_ (cdist2_nonneg x y)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  rw [zero_add]
  exact TreeR.le_trans (h k) (ofQ_le_ofQ (epsq_le_eps k))

end Dist

/-! ## Unrestricted Cauchy sequences of quotient classes -/

/-- **Cauchy condition with a supplied modulus** for an arbitrary sequence of quotient classes. -/
def CompCauchyMod (Q : PosForm b) (f : TreeN → Comp Q) (ν : TreeN → TreeN) : Prop :=
  ∀ k i j, PathLE (ν k) i → PathLE (ν k) j → cdist2 (f i) (f j) ≤ ofQ (eps k * eps k)

/-- Modulus-free Cauchy condition (`Prop`-level thresholds only). -/
def CompCauchy (Q : PosForm b) (f : TreeN → Comp Q) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ i j, PathLE N i → PathLE N j → cdist2 (f i) (f j) ≤ ofQ (eps k * eps k)

/-- Convergence (thresholds exist for every precision). -/
def CompConvergesTo {Q : PosForm b} (f : TreeN → Comp Q) (L : Comp Q) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ i, PathLE N i → cdist2 (f i) L ≤ ofQ (eps k * eps k)

/-- Convergence with an explicit output modulus `μ`. -/
def CompConvMod {Q : PosForm b} (f : TreeN → Comp Q) (L : Comp Q) (μ : TreeN → TreeN) : Prop :=
  ∀ k i, PathLE (μ k) i → cdist2 (f i) L ≤ ofQ (eps k * eps k)

/-- **Unrestricted sequential completeness** (with supplied Cauchy modulus). -/
def CompComplete (Q : PosForm b) : Prop :=
  ∀ (f : TreeN → Comp Q) (ν : TreeN → TreeN), CompCauchyMod Q f ν → ∃ L : Comp Q, CompConvergesTo f L

/-- Unrestricted sequential completeness with an explicit output modulus. -/
def CompCompleteMod (Q : PosForm b) : Prop :=
  ∀ (f : TreeN → Comp Q) (ν : TreeN → TreeN), CompCauchyMod Q f ν →
    ∃ (L : Comp Q) (μ : TreeN → TreeN), CompConvMod f L μ

/-- Sequential completeness **without** a supplied modulus. -/
def CompModFreeComplete (Q : PosForm b) : Prop :=
  ∀ f : TreeN → Comp Q, CompCauchy Q f → ∃ L : Comp Q, CompConvergesTo f L

/-- Approximation data: a sequence of finitely supported approximants with error schedule `M`. -/
def CompApproxData {Q : PosForm b} (f : TreeN → Comp Q) (u : TreeN → FinPot b) (M : TreeN → TreeN) :
    Prop :=
  ∀ k i, PathLE (M k) i → cdist2 (f i) (embed Q (u i)) ≤ ofQ (eps k * eps k)

/-- **The missing principle**: sequence-level finite approximation of quotient-class Cauchy
sequences with a modulus. -/
def CompCauchyApprox (Q : PosForm b) : Prop :=
  ∀ (f : TreeN → Comp Q) (ν : TreeN → TreeN), CompCauchyMod Q f ν →
    ∃ (u : TreeN → FinPot b) (M : TreeN → TreeN), CompApproxData f u M

/-- Pointwise approximants for every sequence of classes (no Cauchy hypothesis). -/
def CompSeqApprox (Q : PosForm b) : Prop :=
  ∀ f : TreeN → Comp Q, ∃ u : TreeN → FinPot b, ∀ i, cdist2 (f i) (embed Q (u i)) ≤ ofQ (eps i * eps i)

/-- Representative lifting for quotient-class Cauchy sequences with a modulus. -/
def CompCauchyLifting (Q : PosForm b) : Prop :=
  ∀ (f : TreeN → Comp Q) (ν : TreeN → TreeN), CompCauchyMod Q f ν →
    ∃ r : TreeN → MC Q, ∀ i, cls (r i) = f i

/-- Representative lifting for every sequence of classes. -/
def CompSeqLifting (Q : PosForm b) : Prop :=
  ∀ f : TreeN → Comp Q, ∃ r : TreeN → MC Q, ∀ i, cls (r i) = f i

/-- Countable choice with values in `F₀(b)` (a hypothesis only). -/
def FinPotChoice (b : TreeN) : Prop :=
  ∀ P : TreeN → FinPot b → Prop, (∀ i, ∃ u, P i u) → ∃ g : TreeN → FinPot b, ∀ i, P i (g i)

section Completeness

variable {Q : PosForm b}

/-! ## Elementary facts -/

/-- **Uniqueness of limits.** -/
theorem comp_limit_unique {f : TreeN → Comp Q} {L L' : Comp Q} (h : CompConvergesTo f L)
    (h' : CompConvergesTo f L') : L = L' := by
  refine eq_of_cdist2_eq_zero (cdist2_eq_zero_of_le fun k => ?_)
  obtain ⟨N1, hN1⟩ := h (succ k)
  obtain ⟨N2, hN2⟩ := h' (succ k)
  have a := hN1 (maxN N1 N2) (TreeN.le_maxN_left _ _)
  have c := hN2 (maxN N1 N2) (TreeN.le_maxN_right _ _)
  rw [cdist2_comm] at a
  exact cdist2_tri_eps a c

/-- Pointwise existence of approximants for each single class (`Prop`-level; no selection). -/
theorem exists_approx (x : Comp Q) (k : TreeN) :
    ∃ u : FinPot b, cdist2 x (embed Q u) ≤ ofQ (eps k * eps k) := by
  induction x using Quotient.ind
  rename_i X
  exact ⟨X.seq (X.mod k), density X k _ (TreeN.le_refl _)⟩

/-- **A limit of a Cauchy sequence with modulus `ν` is reached with modulus `k ↦ ν (k+1)`.** -/
theorem convMod_of_converges {f : TreeN → Comp Q} {ν : TreeN → TreeN} (hc : CompCauchyMod Q f ν)
    {L : Comp Q} (hL : CompConvergesTo f L) : CompConvMod f L (fun k => ν (succ k)) := by
  intro k i hi
  obtain ⟨N, hN⟩ := hL (succ k)
  let j := maxN N (ν (succ k))
  exact cdist2_tri_eps (hc (succ k) i j hi (TreeN.le_maxN_right _ _)) (hN j (TreeN.le_maxN_left _ _))

theorem converges_of_convMod {f : TreeN → Comp Q} {L : Comp Q} {μ : TreeN → TreeN}
    (h : CompConvMod f L μ) : CompConvergesTo f L := fun k => ⟨μ k, h k⟩

/-- Convergent sequences with an output modulus are Cauchy with modulus `k ↦ μ (k+1)`. -/
theorem cauchyMod_of_convMod {f : TreeN → Comp Q} {L : Comp Q} {μ : TreeN → TreeN}
    (h : CompConvMod f L μ) : CompCauchyMod Q f (fun k => μ (succ k)) := by
  intro k i j hi hj
  have a := h (succ k) i hi
  have c := h (succ k) j hj
  rw [cdist2_comm] at c
  exact cdist2_tri_eps a c

/-- The two forms of unrestricted completeness are equivalent. -/
theorem completeMod_iff_complete :
    (CompCompleteMod Q → CompComplete Q) ∧ (CompComplete Q → CompCompleteMod Q) := by
  constructor
  · intro h f ν hc
    obtain ⟨L, μ, hL⟩ := h f ν hc
    exact ⟨L, converges_of_convMod hL⟩
  · intro h f ν hc
    obtain ⟨L, hL⟩ := h f ν hc
    exact ⟨L, fun k => ν (succ k), convMod_of_converges hc hL⟩

/-- Modulus-free completeness implies completeness with modulus. -/
theorem complete_of_modFree (h : CompModFreeComplete Q) : CompComplete Q :=
  fun f ν hc => h f fun k => ⟨ν k, hc k⟩

/-! ## The approximation principle suffices -/

/-- The Cauchy modulus of the embedded approximants. -/
def apxMod (ν M : TreeN → TreeN) (k : TreeN) : TreeN := maxN (M (succ (succ k))) (ν (succ (succ k)))

/-- The embedded approximants form a tracked tower. -/
def apxTower {f : TreeN → Comp Q} {ν : TreeN → TreeN} (hc : CompCauchyMod Q f ν)
    {u : TreeN → FinPot b} {M : TreeN → TreeN} (hu : CompApproxData f u M) : Tower Q where
  r := fun i => MC.const Q (u i)
  ν := apxMod ν M
  cauchy := fun k i j hi hj => by
    have hiM := TreeN.le_of_maxN_le_left hi
    have hjM := TreeN.le_of_maxN_le_left hj
    have hiν := TreeN.le_of_maxN_le_right hi
    have hjν := TreeN.le_of_maxN_le_right hj
    have a := hu _ i hiM
    rw [cdist2_comm] at a
    have c := hc _ i j hiν hjν
    have d := le_epsq_mono (hu _ j hjM) (TreeN.le_succ (succ k))
    exact cdist2_tri_eps (cdist2_tri_eps a c) d

/-- The output modulus of `complete_of_approx`. -/
def apxOut (ν M : TreeN → TreeN) (k : TreeN) : TreeN :=
  maxN (M (succ k)) (apxMod ν M (succ (succ (succ (succ k)))))

/-- **The approximation principle suffices**: approximation data for one Cauchy sequence give an
explicit limit with explicit output modulus. -/
theorem converges_of_approxData {f : TreeN → Comp Q} {ν : TreeN → TreeN} (hc : CompCauchyMod Q f ν)
    {u : TreeN → FinPot b} {M : TreeN → TreeN} (hu : CompApproxData f u M) :
    CompConvMod f (apxTower hc hu).limit (apxOut ν M) := by
  intro k i hi
  have a := hu (succ k) i (TreeN.le_of_maxN_le_left hi)
  have c := (apxTower hc hu).converges (succ k) i (TreeN.le_of_maxN_le_right hi)
  exact cdist2_tri_eps a c

theorem complete_of_approx (h : CompCauchyApprox Q) : CompCompleteMod Q := by
  intro f ν hc
  obtain ⟨u, M, hu⟩ := h f ν hc
  exact ⟨_, _, converges_of_approxData hc hu⟩

/-! ## Completeness implies the approximation principle -/

/-- **Completeness implies sequence-level approximation**: the limit `L` has one representative `X`
(obtained at `Prop` level, a single class); `u i := X_{mod_X i}` approximates `f i`. -/
theorem approx_of_complete (h : CompComplete Q) : CompCauchyApprox Q := by
  intro f ν hc
  obtain ⟨L, hL⟩ := h f ν hc
  have hm := convMod_of_converges hc hL
  revert hm
  induction L using Quotient.ind
  rename_i X
  intro hm
  refine ⟨fun i => X.seq (X.mod i), fun k => maxN (ν (succ (succ k))) (succ k), fun k i hi => ?_⟩
  have a := hm (succ k) i (TreeN.le_of_maxN_le_left hi)
  have c := le_epsq_mono (density X i (X.mod i) (TreeN.le_refl _))
    (TreeN.le_of_maxN_le_right hi)
  exact cdist2_tri_eps a c

/-- **Exact characterization (C).** Unrestricted completeness of `Comp Q` holds iff every
quotient-class Cauchy sequence with a modulus admits sequence-level finite approximation data. -/
theorem complete_iff_approx :
    (CompComplete Q → CompCauchyApprox Q) ∧ (CompCauchyApprox Q → CompComplete Q) :=
  ⟨approx_of_complete, fun h => completeMod_iff_complete.1 (complete_of_approx h)⟩

/-! ## Further sufficient premises -/

/-- Representatives give approximation data with the identity schedule. -/
theorem approxData_of_lift {f : TreeN → Comp Q} {r : TreeN → MC Q} (hr : ∀ i, cls (r i) = f i) :
    CompApproxData f (fun i => (r i).seq ((r i).mod i)) (fun k => k) := by
  intro k i hi
  have d := density (r i) i ((r i).mod i) (TreeN.le_refl _)
  rw [hr i] at d
  exact le_epsq_mono d hi

theorem approx_of_cauchyLifting (h : CompCauchyLifting Q) : CompCauchyApprox Q := by
  intro f ν hc
  obtain ⟨r, hr⟩ := h f ν hc
  exact ⟨_, _, approxData_of_lift hr⟩

theorem cauchyLifting_of_seqLifting (h : CompSeqLifting Q) : CompCauchyLifting Q :=
  fun f _ _ => h f

theorem approx_of_seqApprox (h : CompSeqApprox Q) : CompCauchyApprox Q := by
  intro f _ _
  obtain ⟨u, hu⟩ := h f
  exact ⟨u, fun k => k, fun k i hi => le_epsq_mono (hu i) hi⟩

theorem seqApprox_of_choice (hc : FinPotChoice b) : CompSeqApprox Q := fun f =>
  hc (fun i u => cdist2 (f i) (embed Q u) ≤ ofQ (eps i * eps i)) (fun i => exists_approx (f i) i)

/-- Representative lifting for Cauchy sequences suffices. -/
theorem complete_of_cauchyLifting (h : CompCauchyLifting Q) : CompCompleteMod Q :=
  complete_of_approx (approx_of_cauchyLifting h)

/-- Countable choice with values in `F₀(b)` suffices (applied to finite approximants only). -/
theorem complete_of_finPotChoice (hc : FinPotChoice b) : CompCompleteMod Q :=
  complete_of_approx (approx_of_seqApprox (seqApprox_of_choice hc))

/-- With countable `TreeN`-valued choice (`ChoiceNN`, Foundation) for the thresholds, completeness
with modulus gives modulus-free completeness. -/
theorem modFree_of_choiceNN (hN : ChoiceNN) (h : CompComplete Q) : CompModFreeComplete Q := by
  intro f hf
  obtain ⟨ν, hν⟩ := hN _ hf
  exact h f ν hν

/-- **Restricted completeness**: a Cauchy sequence of classes which (propositionally) admits a
sequence of representatives converges, with explicit output modulus. -/
theorem complete_of_exists_lift {f : TreeN → Comp Q} {ν : TreeN → TreeN} (hc : CompCauchyMod Q f ν)
    (h : ∃ r : TreeN → MC Q, ∀ i, cls (r i) = f i) :
    ∃ (L : Comp Q) (μ : TreeN → TreeN), CompConvMod f L μ := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, _, converges_of_approxData hc (approxData_of_lift hr)⟩

end Completeness

end Energy

end LocalStar
end
