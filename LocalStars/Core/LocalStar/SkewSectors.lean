module

public import LocalStar.LongTrans
public import LocalStar.TransitionAtlas
public import LocalStar.Wedge

@[expose] public section

/-!
# Skew sectors of the response commutators (Task 10, Parts V and XI, Map C)

Classification of the longitudinal–transverse coupling `a = ltA (comp C)` and of the purely
transverse block `S = ttS (comp C)` for the three response families, derived from the response
definitions (see `LongTrans` for the carrier and the block decomposition):

* **`R/R`**: `a = |A| 1_B − |B| 1_A`; for nonempty `A, B`, `a = 0 ↔ A = B` (`ltA_RR_zero_iff`).
  `S = 0` iff at most two of the four regions `A∩B, B∖A, A∖B, (A∪B)ᶜ` are nonempty
  (`ttS_RR_zero_iff`, via the general indicator-wedge classification `tt_ind_zero_iff`).
* **`P/P`**: `a = 0` identically (`ltA_PP_zero`): the longitudinal–transverse coupling does not
  survive center elimination.  `S = 0 ↔ C = 0 ↔` the selections do not overlap without nesting
  (`ttS_PP_zero_iff`, `ttS_PP_zero_iff_class`): every nonzero `P/P` commutator is purely
  transverse.
* **`R/P`**: `a = 0 ↔ [R_A, P_B] = 0` (`ltA_RP_zero_iff`): every nonzero mixed commutator has a
  longitudinal–transverse coupling.  `S = 0` iff at most two of the regions of `(A∩B, B)` are
  nonempty (`ttS_RP_zero_iff`); since `A∩B ⊆ B`, this means `A∩B = ∅`, `B ⊆ A`, or `B` is the full
  child set.
-/

open CSR CRing TField TOField FinSum
open ChildModule (dot projS InS coordSum)

namespace LocalStar

variable {b : TreeN}

/-! ## Elementary pairings -/

theorem dot_ind1_ones (A : Child b → Bool) : dot (ind1 A) ones = card b A := by
  show sumC b (fun i => ind (A i) * 𝟙) = card b A
  rw [card_eq_sum]
  exact sumC_congr fun i => mul_one _

theorem ltA_cwedge (p q : CV b) (i : Child b) :
    ltA (cwedge p q) i = p i * dot q ones + -(q i * dot p ones) := cact_cwedge p q ones i

theorem dot_cact_cwedge (y p q x : CV b) :
    dot y (cact (cwedge p q) x) = dot y p * dot q x + -(dot y q * dot p x) := by
  have e : ∀ i, y i * cact (cwedge p q) x i = y i * p i * dot q x + -(y i * q i * dot p x) :=
    fun i => by rw [cact_cwedge, left_distrib, mul_neg, mul_assoc, mul_assoc]
  show sumC b (fun i => y i * cact (cwedge p q) x i) = _
  rw [sumC_congr e, sumC_sub, sumC_mul_right, sumC_mul_right]
  rfl

/-! ## `R/R`: the coupling vector -/

theorem comp_RR_eq (A B : Child b → Bool) :
    comp (comm (respR B) (respR A)) = cwedge (ind1 B) (ind1 A) :=
  funext fun i => funext fun j => comm_respR_wedge A B (LV.leaf i) (LV.leaf j)

theorem ltA_RR (A B : Child b → Bool) (i : Child b) :
    ltA (comp (comm (respR B) (respR A))) i = ind (B i) * card b A + -(ind (A i) * card b B) := by
  rw [comp_RR_eq, ltA_cwedge, dot_ind1_ones, dot_ind1_ones]
  rfl

/-- **`R/R` coupling**: for nonempty `A, B`, `a = 0` iff `A = B`. -/
theorem ltA_RR_zero_iff {A B : Child b → Bool} (hA : ∃ i, A i = true) (hB : ∃ i, B i = true) :
    (∀ i, ltA (comp (comm (respR B) (respR A))) i = 𝟘) ↔ A = B := by
  constructor
  · intro h
    apply sel_ext
    · intro l hl
      cases hBl : B l with
      | true => rfl
      | false =>
        exfalso
        have e := h l
        rw [ltA_RR, hl, hBl] at e
        have e2 : (𝟘 : QStar) * card b A + -(𝟙 * card b B) = 𝟘 := e
        rw [zero_mul, zero_add, one_mul] at e2
        obtain ⟨j, hj⟩ := hB
        exact card_ne_zero (K := QStar) hj (neg_eq_zero' e2)
    · intro l hl
      cases hAl : A l with
      | true => rfl
      | false =>
        exfalso
        have e := h l
        rw [ltA_RR, hl, hAl] at e
        have e2 : (𝟙 : QStar) * card b A + -(𝟘 * card b B) = 𝟘 := e
        rw [zero_mul, one_mul, sub_zero'] at e2
        obtain ⟨j, hj⟩ := hA
        exact card_ne_zero (K := QStar) hj e2
  · intro e
    subst e
    intro i
    rw [ltA_RR]
    exact add_neg_cancel _

/-! ## The transverse block of an indicator wedge -/

/-- The transverse block vanishes identically. -/
def TTZero (M : COp b) : Prop := ∀ x i, ttS M x i = 𝟘

/-- The bilinear form `⟨projS y, S x⟩` of a wedge `p ∧ q`. -/
def TTForm (p q x y : CV b) : QStar :=
  dot (projS y) p * dot q (projS x) + -(dot (projS y) q * dot p (projS x))

theorem tt_cwedge_zero_iff (hb : TreeN.PathLT TreeN.zero b) (p q : CV b) :
    TTZero (cwedge p q) ↔ ∀ x y, TTForm p q x y = 𝟘 := by
  constructor
  · intro h x y
    have e : dot (projS y) (ttS (cwedge p q) x) = TTForm p q x y := by
      unfold ttS
      rw [dot_inS_projS (ChildModule.projS_inS hb y), dot_cact_cwedge]
      rfl
    rw [← e, show ttS (cwedge p q) x = fun _ => (𝟘 : QStar) from funext (h x)]
    exact ChildModule.dot_zeroV_right _
  · intro h x i
    apply inS_eq_zero_of_orth hb (ChildModule.projS_inS hb _)
    intro y
    rw [dot_inS_projS (ChildModule.projS_inS hb y), dot_cact_cwedge]
    exact h x y

theorem dot_affine_inS {p q : CV b} {α β : QStar} (h : ∀ i, p i = α * q i + β) {t : CV b}
    (ht : InS t) : dot p t = α * dot q t := by
  show sumC b (fun i => p i * t i) = α * sumC b (fun i => q i * t i)
  rw [sumC_congr (g := fun i => α * (q i * t i) + β * t i) (fun i => by rw [h i, right_distrib, mul_assoc]),
    sumC_add, sumC_mul_left, sumC_mul_left, show sumC b t = 𝟘 from ht, mul_zero, add_zero]

theorem form_zero_left (hb : TreeN.PathLT TreeN.zero b) {p q : CV b} {α β : QStar}
    (h : ∀ i, p i = α * q i + β) (x y : CV b) : TTForm p q x y = 𝟘 := by
  unfold TTForm
  rw [ChildModule.dot_comm (projS y) p, ChildModule.dot_comm (projS y) q,
    dot_affine_inS h (ChildModule.projS_inS hb y), dot_affine_inS h (ChildModule.projS_inS hb x),
    mul_left_comm (dot q (projS y)) α, ← mul_assoc]
  exact add_neg_cancel _

theorem form_zero_right (hb : TreeN.PathLT TreeN.zero b) {p q : CV b} {α β : QStar}
    (h : ∀ i, q i = α * p i + β) (x y : CV b) : TTForm p q x y = 𝟘 := by
  unfold TTForm
  rw [ChildModule.dot_comm (projS y) p, ChildModule.dot_comm (projS y) q,
    dot_affine_inS h (ChildModule.projS_inS hb y), dot_affine_inS h (ChildModule.projS_inS hb x),
    mul_left_comm (dot p (projS y)) α, ← mul_assoc]
  exact add_neg_cancel _

/-- The test vector `e_a − e_c` (transverse). -/
def ediffC (a c : Child b) : CV b := fun i => delta a 𝟙 i + -delta c 𝟙 i

theorem ediffC_inS (a c : Child b) : InS (ediffC a c) := by
  show sumC b (fun i => delta a 𝟙 i + -delta c 𝟙 i) = 𝟘
  rw [sumC_sub, sumC_delta, sumC_delta, add_neg_cancel]

theorem dot_ediffC (p : CV b) (a c : Child b) : dot p (ediffC a c) = p a + -p c := by
  show sumC b (fun i => p i * (delta a 𝟙 i + -delta c 𝟙 i)) = _
  rw [sumC_congr (g := fun i => p i * delta a 𝟙 i + -(p i * delta c 𝟙 i)) (fun i => by
    rw [left_distrib, mul_neg]), sumC_sub, sumC_mul_delta, sumC_mul_delta]

theorem form_ediff (hb : TreeN.PathLT TreeN.zero b) (X Y : Child b → Bool) (a c d : Child b) :
    TTForm (ind1 X) (ind1 Y) (ediffC a c) (ediffC d c) =
      (ind (X d) + -ind (X c)) * (ind (Y a) + -ind (Y c)) +
        -((ind (Y d) + -ind (Y c)) * (ind (X a) + -ind (X c))) := by
  unfold TTForm
  rw [ChildModule.projS_of_inS hb (ediffC_inS a c), ChildModule.projS_of_inS hb (ediffC_inS d c),
    ChildModule.dot_comm (ediffC d c), ChildModule.dot_comm (ediffC d c), dot_ediffC, dot_ediffC,
    dot_ediffC, dot_ediffC]
  rfl

/-! ### Region tests for a pair of selections -/

/-- `[(X ∪ Y)ᶜ ≠ ∅]`. -/
def regN (X Y : Child b → Bool) : Bool := anyC b (fun i => !X i && !Y i)

theorem regN_false_iff (X Y : Child b → Bool) :
    regN X Y = false ↔ ∀ i, X i = false → Y i = true := by
  constructor
  · intro h i hX
    have h2 := (anyC_false_iff b _).mp h i
    rw [hX] at h2
    cases hY : Y i with
    | true => rfl
    | false => rw [hY] at h2; exact nomatch h2
  · intro h
    apply (anyC_false_iff b _).mpr
    intro i
    cases hX : X i with
    | true => rfl
    | false => rw [h i hX]; rfl

theorem regN_true_iff (X Y : Child b → Bool) :
    regN X Y = true ↔ ∃ i, X i = false ∧ Y i = false := by
  rw [regN, anyC_true_iff]
  constructor
  · intro ⟨i, hi⟩
    refine ⟨i, ?_, ?_⟩
    · cases hX : X i with
      | false => rfl
      | true => rw [hX] at hi; exact nomatch hi
    · cases hY : Y i with
      | false => rfl
      | true => rw [hY] at hi; cases hx : X i <;> rw [hx] at hi <;> exact nomatch hi
  · intro ⟨i, hX, hY⟩
    exact ⟨i, by rw [hX, hY]; rfl⟩

/-- At least three of the four regions `X∩Y, X∖Y, Y∖X, (X∪Y)ᶜ` are nonempty. -/
def threeR (X Y : Child b → Bool) : Bool :=
  (regI X Y && regD X Y && regD Y X) || (regI X Y && regD X Y && regN X Y) ||
    (regI X Y && regD Y X && regN X Y) || (regD X Y && regD Y X && regN X Y)

/-! ### Vanishing cases (two empty regions give an affine relation) -/

theorem tt_zero_eq (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regD X Y = false) (h2 : regD Y X = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regD_false_iff X Y).mp h1
  have s2 := (regD_false_iff Y X).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_left hb (α := 𝟙) (β := 𝟘) (fun i => ?_))
  show ind (X i) = 𝟙 * ind (Y i) + 𝟘
  cases hX : X i with
  | true => rw [s1 i hX]; show (𝟙 : QStar) = 𝟙 * 𝟙 + 𝟘; rw [mul_one, add_zero]
  | false =>
    cases hY : Y i with
    | true => rw [s2 i hY] at hX; exact nomatch hX
    | false => show (𝟘 : QStar) = 𝟙 * 𝟘 + 𝟘; rw [mul_zero, add_zero]

theorem tt_zero_emptyX (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regI X Y = false) (h2 : regD X Y = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regI_false_iff X Y).mp h1
  have s2 := (regD_false_iff X Y).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_left hb (α := 𝟘) (β := 𝟘) (fun i => ?_))
  show ind (X i) = 𝟘 * ind (Y i) + 𝟘
  cases hX : X i with
  | true => have e := s1 i hX; rw [s2 i hX] at e; exact nomatch e
  | false => show (𝟘 : QStar) = 𝟘 * _ + 𝟘; rw [zero_mul, add_zero]

theorem tt_zero_emptyY (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regI X Y = false) (h2 : regD Y X = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regI_false_iff X Y).mp h1
  have s2 := (regD_false_iff Y X).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_right hb (α := 𝟘) (β := 𝟘) (fun i => ?_))
  show ind (Y i) = 𝟘 * ind (X i) + 𝟘
  cases hY : Y i with
  | true => have e := s1 i (s2 i hY); rw [hY] at e; exact nomatch e
  | false => show (𝟘 : QStar) = 𝟘 * _ + 𝟘; rw [zero_mul, add_zero]

theorem tt_zero_fullX (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regN X Y = false) (h2 : regD Y X = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regN_false_iff X Y).mp h1
  have s2 := (regD_false_iff Y X).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_left hb (α := 𝟘) (β := 𝟙) (fun i => ?_))
  show ind (X i) = 𝟘 * ind (Y i) + 𝟙
  cases hX : X i with
  | true => show (𝟙 : QStar) = 𝟘 * _ + 𝟙; rw [zero_mul, zero_add]
  | false => have e := s2 i (s1 i hX); rw [hX] at e; exact nomatch e

theorem tt_zero_fullY (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regN X Y = false) (h2 : regD X Y = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regN_false_iff X Y).mp h1
  have s2 := (regD_false_iff X Y).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_right hb (α := 𝟘) (β := 𝟙) (fun i => ?_))
  show ind (Y i) = 𝟘 * ind (X i) + 𝟙
  cases hY : Y i with
  | true => show (𝟙 : QStar) = 𝟘 * _ + 𝟙; rw [zero_mul, zero_add]
  | false =>
    cases hX : X i with
    | true => rw [s2 i hX] at hY; exact nomatch hY
    | false => rw [s1 i hX] at hY; exact nomatch hY

theorem tt_zero_compl (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool}
    (h1 : regI X Y = false) (h2 : regN X Y = false) : TTZero (cwedge (ind1 X) (ind1 Y)) := by
  have s1 := (regI_false_iff X Y).mp h1
  have s2 := (regN_false_iff X Y).mp h2
  refine (tt_cwedge_zero_iff hb _ _).mpr (form_zero_left hb (α := -𝟙) (β := 𝟙) (fun i => ?_))
  show ind (X i) = -𝟙 * ind (Y i) + 𝟙
  cases hX : X i with
  | true => rw [s1 i hX]; show (𝟙 : QStar) = -𝟙 * 𝟘 + 𝟙; rw [mul_zero, zero_add]
  | false => rw [s2 i hX]; show (𝟘 : QStar) = -𝟙 * 𝟙 + 𝟙; rw [mul_one, neg_add_cancel]

/-! ### Nonvanishing cases (three nonempty regions give an explicit witness) -/

theorem not_tt_zero_of_form (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool} (a c d : Child b)
    (h : (ind (X d) + -ind (X c)) * (ind (Y a) + -ind (Y c)) +
        -((ind (Y d) + -ind (Y c)) * (ind (X a) + -ind (X c))) ≠ (𝟘 : QStar)) :
    ¬ TTZero (cwedge (ind1 X) (ind1 Y)) := fun hz =>
  h ((form_ediff hb X Y a c d).symm.trans ((tt_cwedge_zero_iff hb _ _).mp hz _ _))

theorem negOne_ne_zero : (-𝟙 : QStar) ≠ 𝟘 := fun e => one_ne_zero' (neg_eq_zero' e)

/-- Witness for the regions `X∩Y`, `Y∖X`, `(X∪Y)ᶜ`. -/
theorem tt_nonzero_1 (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool} {a c d : Child b}
    (ha : X a = true ∧ Y a = true) (hd : X d = false ∧ Y d = true) (hc : X c = false ∧ Y c = false) :
    ¬ TTZero (cwedge (ind1 X) (ind1 Y)) := by
  apply not_tt_zero_of_form hb a c d
  rw [ha.1, ha.2, hd.1, hd.2, hc.1, hc.2]
  show (𝟘 + -𝟘) * (𝟙 + -𝟘) + -((𝟙 + -𝟘) * (𝟙 + -𝟘)) ≠ (𝟘 : QStar)
  rw [sub_zero', sub_zero', mul_one, mul_one, zero_add]
  exact negOne_ne_zero

/-- Witness for the regions `X∩Y`, `X∖Y`, `(X∪Y)ᶜ`. -/
theorem tt_nonzero_2 (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool} {a c d : Child b}
    (ha : X a = true ∧ Y a = true) (hd : X d = true ∧ Y d = false) (hc : X c = false ∧ Y c = false) :
    ¬ TTZero (cwedge (ind1 X) (ind1 Y)) := by
  apply not_tt_zero_of_form hb a c d
  rw [ha.1, ha.2, hd.1, hd.2, hc.1, hc.2]
  show (𝟙 + -𝟘) * (𝟙 + -𝟘) + -((𝟘 + -𝟘) * (𝟙 + -𝟘)) ≠ (𝟘 : QStar)
  rw [sub_zero', sub_zero', mul_one, mul_one, neg_zero, add_zero]
  exact one_ne_zero'

/-- Witness for the regions `X∩Y`, `X∖Y`, `Y∖X`. -/
theorem tt_nonzero_3 (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool} {a c d : Child b}
    (ha : X a = true ∧ Y a = false) (hd : X d = false ∧ Y d = true) (hc : X c = true ∧ Y c = true) :
    ¬ TTZero (cwedge (ind1 X) (ind1 Y)) := by
  apply not_tt_zero_of_form hb a c d
  rw [ha.1, ha.2, hd.1, hd.2, hc.1, hc.2]
  show (𝟘 + -𝟙) * (𝟘 + -𝟙) + -((𝟙 + -𝟙) * (𝟙 + -𝟙)) ≠ (𝟘 : QStar)
  rw [zero_add, neg_mul_neg, mul_one, add_neg_cancel, zero_mul, sub_zero']
  exact one_ne_zero'

/-- Witness for the regions `X∖Y`, `Y∖X`, `(X∪Y)ᶜ`. -/
theorem tt_nonzero_4 (hb : TreeN.PathLT TreeN.zero b) {X Y : Child b → Bool} {a c d : Child b}
    (ha : X a = true ∧ Y a = false) (hd : X d = false ∧ Y d = true) (hc : X c = false ∧ Y c = false) :
    ¬ TTZero (cwedge (ind1 X) (ind1 Y)) := by
  apply not_tt_zero_of_form hb a c d
  rw [ha.1, ha.2, hd.1, hd.2, hc.1, hc.2]
  show (𝟘 + -𝟘) * (𝟘 + -𝟘) + -((𝟙 + -𝟘) * (𝟙 + -𝟘)) ≠ (𝟘 : QStar)
  rw [sub_zero', sub_zero', zero_mul, mul_one, zero_add]
  exact negOne_ne_zero

/-- **Classification of the transverse block of an indicator wedge**: `S(1_X ∧ 1_Y) = 0` iff
at most two of the four regions are nonempty. -/
theorem tt_ind_zero_iff (hb : TreeN.PathLT TreeN.zero b) (X Y : Child b → Bool) :
    TTZero (cwedge (ind1 X) (ind1 Y)) ↔ threeR X Y = false := by
  have w1 : regI X Y = true → regD Y X = true → regN X Y = true → ¬ TTZero (cwedge (ind1 X) (ind1 Y)) :=
    fun h1 h2 h3 => by
      obtain ⟨a, ha⟩ := (regI_true_iff X Y).mp h1
      obtain ⟨d, hd2, hd1⟩ := (regD_true_iff Y X).mp h2
      obtain ⟨c, hc⟩ := (regN_true_iff X Y).mp h3
      exact tt_nonzero_1 hb ha ⟨hd1, hd2⟩ hc
  have w2 : regI X Y = true → regD X Y = true → regN X Y = true → ¬ TTZero (cwedge (ind1 X) (ind1 Y)) :=
    fun h1 h2 h3 => by
      obtain ⟨a, ha⟩ := (regI_true_iff X Y).mp h1
      obtain ⟨d, hd⟩ := (regD_true_iff X Y).mp h2
      obtain ⟨c, hc⟩ := (regN_true_iff X Y).mp h3
      exact tt_nonzero_2 hb ha hd hc
  have w3 : regI X Y = true → regD X Y = true → regD Y X = true → ¬ TTZero (cwedge (ind1 X) (ind1 Y)) :=
    fun h1 h2 h3 => by
      obtain ⟨c, hc⟩ := (regI_true_iff X Y).mp h1
      obtain ⟨a, ha⟩ := (regD_true_iff X Y).mp h2
      obtain ⟨d, hd2, hd1⟩ := (regD_true_iff Y X).mp h3
      exact tt_nonzero_3 hb ha ⟨hd1, hd2⟩ hc
  have w4 : regD X Y = true → regD Y X = true → regN X Y = true → ¬ TTZero (cwedge (ind1 X) (ind1 Y)) :=
    fun h1 h2 h3 => by
      obtain ⟨a, ha⟩ := (regD_true_iff X Y).mp h1
      obtain ⟨d, hd2, hd1⟩ := (regD_true_iff Y X).mp h2
      obtain ⟨c, hc⟩ := (regN_true_iff X Y).mp h3
      exact tt_nonzero_4 hb ha ⟨hd1, hd2⟩ hc
  unfold threeR
  cases h11 : regI X Y <;> cases h10 : regD X Y <;> cases h01 : regD Y X <;> cases h00 : regN X Y
  -- (11,10,01,00) = (f,f,f,f)
  · exact ⟨fun _ => rfl, fun _ => tt_zero_eq hb h10 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_eq hb h10 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_emptyX hb h11 h10⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_emptyX hb h11 h10⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_emptyY hb h11 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_emptyY hb h11 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_compl hb h11 h00⟩
  · exact ⟨fun h => absurd h (w4 h10 h01 h00), fun e => nomatch e⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_eq hb h10 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_eq hb h10 h01⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_fullY hb h00 h10⟩
  · exact ⟨fun h => absurd h (w1 h11 h01 h00), fun e => nomatch e⟩
  · exact ⟨fun _ => rfl, fun _ => tt_zero_fullX hb h00 h01⟩
  · exact ⟨fun h => absurd h (w2 h11 h10 h00), fun e => nomatch e⟩
  · exact ⟨fun h => absurd h (w3 h11 h10 h01), fun e => nomatch e⟩
  · exact ⟨fun h => absurd h (w3 h11 h10 h01), fun e => nomatch e⟩

/-- **`R/R` transverse block**: `S([R_B, R_A]) = 0` iff at most two of the regions of `(B, A)`
are nonempty. -/
theorem ttS_RR_zero_iff (hb : TreeN.PathLT TreeN.zero b) (A B : Child b → Bool) :
    TTZero (comp (comm (respR B) (respR A))) ↔ threeR B A = false := by
  rw [comp_RR_eq]
  exact tt_ind_zero_iff hb B A

/-! ## `P/P`: no longitudinal coupling, purely transverse -/

theorem commPP_center_col (A B : Child b → Bool) (u : LV b) :
    comm (respP B) (respP A) u LV.center = 𝟘 := by
  show sumV b (fun x => respP B u x * respP A x LV.center) +
    -sumV b (fun x => respP A u x * respP B x LV.center) = 𝟘
  rw [sumV_eq_zero (fun x => by rw [respP_center_col, mul_zero]),
    sumV_eq_zero (fun x => by rw [respP_center_col, mul_zero]), add_neg_cancel]

/-- **`P/P` coupling vanishes identically.** -/
theorem ltA_PP_zero (A B : Child b → Bool) (i : Child b) :
    ltA (comp (comm (respP B) (respP A))) i = 𝟘 := by
  have h := comm_rowZero (respP_rowZero B) (respP_rowZero A) (LV.leaf i)
  rw [sumV_eq, commPP_center_col, zero_add] at h
  show sumC b (fun j => comm (respP B) (respP A) (LV.leaf i) (LV.leaf j) * 𝟙) = 𝟘
  rw [sumC_congr (fun j => mul_one _)]
  exact h

theorem ttS_of_zero (M : COp b) (hM : ∀ i j, M i j = 𝟘) (x : CV b) (i : Child b) : ttS M x i = 𝟘 := by
  have hc : ∀ z i, cact M z i = 𝟘 := fun z i => sumC_eq_zero fun j => by rw [hM i j, zero_mul]
  show cact M (projS x) i + -(inv (natCast b) * coordSum (cact M (projS x)) * 𝟙) = 𝟘
  rw [hc, show coordSum (cact M (projS x)) = 𝟘 from sumC_eq_zero (fun j => hc _ j), mul_zero,
    zero_mul, sub_zero']

/-- A skew child operator with vanishing coupling and transverse blocks is zero. -/
theorem cop_zero_of_blocks {M : COp b} (hM : IsSkewC M)
    (ha : ∀ i, ltA M i = 𝟘) (hS : TTZero M) (i j : Child b) : M i j = 𝟘 := by
  rw [← cact_delta M j i, lt_decomp hM, ha i, hS, mul_zero, zero_add, add_zero,
    show ltA M = fun _ => (𝟘 : QStar) from funext ha]
  rw [show dot (fun _ => (𝟘 : QStar)) (projS (delta j 𝟙)) = 𝟘 from ChildModule.dot_zeroV_left _,
    mul_zero, neg_zero]

/-- **`P/P` transverse block**: `S = 0` iff the commutator vanishes. -/
theorem ttS_PP_zero_iff (A B : Child b → Bool) :
    TTZero (comp (comm (respP B) (respP A))) ↔ IsZeroOp (comm (respP B) (respP A)) := by
  constructor
  · intro hS
    apply eq_zero_of_comp (comm_skew (respP_symm B) (respP_symm A))
      (comm_rowZero (respP_rowZero B) (respP_rowZero A))
    exact cop_zero_of_blocks (comp_skew (comm_skew (respP_symm B) (respP_symm A)))
      (ltA_PP_zero A B) hS
  · intro hz x i
    exact ttS_of_zero _ (fun i j => hz _ _) x i

/-- **`P/P` transverse block, class form**: `S ≠ 0` iff the selections overlap without nesting;
nonzero `P/P` commutators are purely transverse (their coupling is `0` by `ltA_PP_zero`). -/
theorem ttS_PP_zero_iff_class (A B : Child b → Bool) :
    TTZero (comp (comm (respP B) (respP A))) ↔ relOver B A = false := by
  rw [ttS_PP_zero_iff, commPP_zero_iff]
  constructor
  · intro h
    cases hr : relOver B A with
    | false => rfl
    | true => exact absurd ((commPP_nonzero_iff B A).mp ((commPP_nonzero_iff_over B A).mpr hr)) h
  · intro h hc
    have e := (commPP_nonzero_iff_over B A).mp ((commPP_nonzero_iff B A).mpr hc)
    rw [h] at e
    exact nomatch e

/-! ## `R/P`: coupling present exactly when the commutator is nonzero -/

/-- The compressed mixed commutator: `comp [R_A, P_B] = 1_{A∩B} ∧ (−|B|⁻¹ 1_B)`. -/
theorem comp_RP_eq (A B : Child b → Bool) :
    comp (comm (respR A) (respP B)) =
      cwedge (ind1 (fun i => A i && B i)) (fun l => -(inv (card b B) * ind (B l))) :=
  funext fun i => funext fun j => comm_respR_respP_wedge A B (LV.leaf i) (LV.leaf j)

theorem ltA_RP (A B : Child b → Bool) (i : Child b) :
    ltA (comp (comm (respR A) (respP B))) i =
      ind (A i && B i) * -(inv (card b B) * card b B) +
        -(-(inv (card b B) * ind (B i)) * card b (fun l => A l && B l)) := by
  rw [comp_RP_eq, ltA_cwedge, dot_ind1_ones]
  refine congr (congrArg HAdd.hAdd (congr (congrArg HMul.hMul rfl) ?_)) rfl
  show sumC b (fun l => -(inv (card b B) * ind (B l)) * 𝟙) = _
  rw [sumC_congr (fun l => mul_one _), sumC_neg, sumC_mul_left, ← card_eq_sum]

theorem ltA_of_zero {X : Op b} (hX : IsZeroOp X) (i : Child b) : ltA (comp X) i = 𝟘 :=
  show sumC b (fun j => X (LV.leaf i) (LV.leaf j) * 𝟙) = 𝟘 from
    sumC_eq_zero fun j => by rw [hX, zero_mul]

/-- **`R/P` coupling**: `a = 0` iff `[R_A, P_B] = 0`. -/
theorem ltA_RP_zero_iff (A B : Child b → Bool) :
    (∀ i, ltA (comp (comm (respR A) (respP B))) i = 𝟘) ↔ IsZeroOp (comm (respR A) (respP B)) := by
  constructor
  · intro h
    apply (commRP_zero_iff A B).mpr
    intro ⟨⟨i, hAi, hBi⟩, ⟨l, hBl, hAl⟩⟩
    have e := h l
    rw [ltA_RP, hAl, hBl] at e
    have e2 : (𝟘 : QStar) * -(inv (card b B) * card b B) + -(-(inv (card b B) * 𝟙) * card b (fun l => A l && B l)) = 𝟘 := e
    rw [zero_mul, zero_add, neg_mul, neg_neg, mul_one] at e2
    have hk : card (K := QStar) b B ≠ 𝟘 := card_ne_zero hBl
    have hm : card (K := QStar) b (fun l => A l && B l) ≠ 𝟘 := card_ne_zero (i := i) (by rw [hAi, hBi]; rfl)
    exact mul_ne_zero' (inv_ne_zero hk) hm e2
  · intro hz i
    exact ltA_of_zero hz i

/-- Scaling the second factor of a wedge scales its transverse form. -/
theorem form_smul_right (p q : CV b) (c : QStar) (x y : CV b) :
    TTForm p (fun l => c * q l) x y = c * TTForm p q x y := by
  unfold TTForm
  have e1 : ∀ z, dot (fun l => c * q l) z = c * dot q z := fun z => ChildModule.dot_smul_left c q z
  have e2 : ∀ z, dot z (fun l => c * q l) = c * dot z q := fun z => ChildModule.dot_smul_right c z q
  rw [e1, e2, left_distrib, mul_neg, mul_left_comm, mul_assoc]

/-- **`R/P` transverse block**: `S([R_A, P_B]) = 0` iff at most two of the regions of
`(A∩B, B)` are nonempty. -/
theorem ttS_RP_zero_iff (hb : TreeN.PathLT TreeN.zero b) (A B : Child b → Bool) (hB : ∃ l, B l = true) :
    TTZero (comp (comm (respR A) (respP B))) ↔ threeR (fun i => A i && B i) B = false := by
  obtain ⟨l0, hl0⟩ := hB
  have hk : -(inv (card (K := QStar) b B)) ≠ 𝟘 := fun e => inv_ne_zero (card_ne_zero hl0) (neg_eq_zero' e)
  rw [comp_RP_eq, ← tt_ind_zero_iff hb, tt_cwedge_zero_iff hb, tt_cwedge_zero_iff hb]
  have e : (fun l => -(inv (card b B) * ind (B l))) = fun l => -(inv (card (K := QStar) b B)) * ind1 B l :=
    funext fun l => (neg_mul _ _).symm
  rw [e]
  constructor
  · intro h x y
    have h2 := h x y
    rw [form_smul_right] at h2
    exact (mul_eq_zero_left hk h2)
  · intro h x y
    rw [form_smul_right, h x y, mul_zero]
where
  mul_eq_zero_left {c z : QStar} (hc : c ≠ 𝟘) (h : c * z = 𝟘) : z = 𝟘 := by
    rw [← inv_mul_mul_self hc (x := z), h, mul_zero]

end LocalStar
end
