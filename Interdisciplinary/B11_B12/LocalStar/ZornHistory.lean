module

public import LocalStar.ZornPerm
public import LocalStar.HistoryOrders

@[expose] public section

/-!
# History-induced orientation and history-dependent products (Task 14, Part VI §14, §16)

**Histories.**  The complete strict four-child selection histories are the 24 orders
`R ∈ orders4` of Task 11 (stored latest first, `R = [c₃, c₂, c₁, c₀]`: `c₀` selected first),
with the existing classification (`orders4_valid`, `orders4_complete`, `orders4_final`).

**Frame.**  A complete order determines the ordered transverse frame
`g_k = e_{c_k} − e_{c₀}` (`ediffT`, `frameVol`).  Kernel-checked over all `4⁴` tuples
(`frame_check`): `vol(g₁, g₂, g₃) = sign(c₀ c₁ c₂ c₃)` (`frameVol_eq`).  Hence for every complete
history the frame is a basis of `T` (`hist_frame_basis`) and its orientation is `±1`, positive
exactly for even selection orders (`hist_orientation`).

**Classification** (domain: the 24 complete orders on the fixed labelled carrier):
* 12 histories induce the orientation `+vol`, 12 induce `−vol` (`hist_even_count`,
  `hist_odd_count`);
* **reversal** of the historical order preserves the orientation (`hist_reverse`: reversing four
  elements is an even permutation);
* exchanging the last two selections reverses it (`hist_swap_last`), so a **two-step partial
  history does not determine the orientation**, whereas a three-step one has a unique
  completion (`hist_three_determines`);
* relabelling a history by `σ` multiplies its orientation by `sgn σ` (`histVol_relabel`).

**Products.**  The orientation `ω_H = s_H · vol` (normalised by `ω_H(g_H) = 1`,
`omegaH_normalised`) determines the product `prodH R = zmulSZ s_H s_H` (crossTT scaled by
`s_H`, crossDD by `s_H⁻¹ = s_H`).  Then: `prodH R = zmul` for even and `= zmulOpp` for odd
histories (`prodH_even`, `prodH_odd`); two histories give the same product on the fixed carrier
iff they have the same parity (`prodH_eq_iff`); all are isomorphic (`prodH_iso`); relabelling
transports `prodH R` to `prodH (σR)` (`prodH_transport`).  The static final response is the same
for all 24 histories while the orientation is not (`static_response_no_orientation`): the
static tree does not single out an orientation.
-/

open CSR CRing TField TOField FinSum ChildModule ListOps

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Frames of selection orders -/

/-- `e_c − e_d` as an element of `T`. -/
def ediffT (c d : Child four) : TT := ⟨ediffC c d, ediffC_inS c d⟩

/-- The volume of the frame `(e_{c₁} − e_{c₀}, e_{c₂} − e_{c₀}, e_{c₃} − e_{c₀})`. -/
def frameVol (c0 c1 c2 c3 : Child four) : QStar := vol (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0)

/-- Symbolic indicator `[q = c]`. -/
def indP (c q : Child four) : PE :=
  match Child.decEq q c with
  | isTrue _ => PE.one
  | isFalse _ => PE.zero

def fe (c d q : Child four) : PE := indP c q + -indP d q

theorem fe_eval (ρ : TreeN → QStar) (c d q : Child four) : (fe c d q).eval ρ = ediffC c d q := by
  show (indP c q).eval ρ + -(indP d q).eval ρ = delta c 𝟙 q + -delta d 𝟙 q
  unfold indP delta
  cases Child.decEq q c <;> cases Child.decEq q d <;> rfl

def frameDetP (c0 c1 c2 c3 : Child four) : PE :=
  det3 (fe c1 c0 q2) (fe c1 c0 q3) (fe c1 c0 q4) (fe c2 c0 q2) (fe c2 c0 q3) (fe c2 c0 q4)
    (fe c3 c0 q2) (fe c3 c0 q3) (fe c3 c0 q4)

def frameCheck (c0 c1 c2 c3 : Child four) : Bool :=
  !distinctB c0 c1 c2 c3 || polyCheck (frameDetP c0 c1 c2 c3) (sgnP c0 c1 c2 c3)

/-- **Kernel certificate** over all `4⁴` tuples. -/
theorem frame_check :
    allQ (fun c0 => allQ (fun c1 => allQ (fun c2 => allQ (fun c3 => frameCheck c0 c1 c2 c3)))) = true := by
  decide +kernel

/-- **Frame volume = sign of the selection order.** -/
theorem frameVol_eq {c0 c1 c2 c3 : Child four} (h : distinctB c0 c1 c2 c3 = true) :
    frameVol c0 c1 c2 c3 = (sgnP c0 c1 c2 c3).eval (lookup []) := by
  have hc := allQ_spec (allQ_spec (allQ_spec (allQ_spec frame_check c0) c1) c2) c3
  unfold frameCheck at hc
  rw [h] at hc
  have e := polyCheck_sound (lookup ([] : List QStar)) (show polyCheck (frameDetP c0 c1 c2 c3) (sgnP c0 c1 c2 c3) = true from hc)
  rw [← e]
  unfold frameVol vol
  rw [cx_a, cx_b, cx_c, cx_a, cx_b, cx_c, cx_a, cx_b, cx_c]
  show det3 (ediffC c1 c0 q2) (ediffC c1 c0 q3) (ediffC c1 c0 q4) (ediffC c2 c0 q2) (ediffC c2 c0 q3)
    (ediffC c2 c0 q4) (ediffC c3 c0 q2) (ediffC c3 c0 q3) (ediffC c3 c0 q4) =
    det3 ((fe c1 c0 q2).eval (lookup [])) ((fe c1 c0 q3).eval (lookup [])) ((fe c1 c0 q4).eval (lookup []))
      ((fe c2 c0 q2).eval (lookup [])) ((fe c2 c0 q3).eval (lookup [])) ((fe c2 c0 q4).eval (lookup []))
      ((fe c3 c0 q2).eval (lookup [])) ((fe c3 c0 q3).eval (lookup [])) ((fe c3 c0 q4).eval (lookup []))
  rw [fe_eval, fe_eval, fe_eval, fe_eval, fe_eval, fe_eval, fe_eval, fe_eval, fe_eval]

theorem sgnP_values {c0 c1 c2 c3 : Child four} (h : distinctB c0 c1 c2 c3 = true) :
    ((sgnP c0 c1 c2 c3).eval (lookup ([] : List QStar)) = (𝟙 : QStar) ∧ evenB4 c0 c1 c2 c3 = true) ∨
    ((sgnP c0 c1 c2 c3).eval (lookup ([] : List QStar)) = -(𝟙 : QStar) ∧ evenB4 c0 c1 c2 c3 = false) := by
  rw [sgnP_distinct h]
  cases evenB4 c0 c1 c2 c3
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-! ## Histories (orders, latest first) -/

/-- List destructors (total, with default values outside the four-element shape). -/
def hdC : List (Child four) → Child four
  | [] => q1
  | c :: _ => c

def tlC : List (Child four) → List (Child four)
  | [] => []
  | _ :: t => t

/-- The selections of an order `R = [c₃, c₂, c₁, c₀]` (`c₀` selected first). -/
def sel3 (R : List (Child four)) : Child four := hdC R
def sel2 (R : List (Child four)) : Child four := hdC (tlC R)
def sel1 (R : List (Child four)) : Child four := hdC (tlC (tlC R))
def sel0 (R : List (Child four)) : Child four := hdC (tlC (tlC (tlC R)))

/-- The history frame volume of an order `R = [c₃, c₂, c₁, c₀]`. -/
def histVol (R : List (Child four)) : QStar := frameVol (sel0 R) (sel1 R) (sel2 R) (sel3 R)

/-- Parity of the selection order `(c₀, c₁, c₂, c₃)`. -/
def histEven (R : List (Child four)) : Bool := evenB4 (sel0 R) (sel1 R) (sel2 R) (sel3 R)

def shapeOK (R : List (Child four)) : Bool := decide (R = [sel3 R, sel2 R, sel1 R, sel0 R])

def distOK (R : List (Child four)) : Bool := distinctB (sel0 R) (sel1 R) (sel2 R) (sel3 R)

theorem orders4_dist_check : allL distOK orders4 = true := by decide +kernel

theorem orders4_shape_check : allL shapeOK orders4 = true := by decide +kernel

theorem orders4_shape {R : List (Child four)} (h : InL R orders4) :
    ∃ c3 c2 c1 c0, R = [c3, c2, c1, c0] ∧ distinctB c0 c1 c2 c3 = true :=
  ⟨sel3 R, sel2 R, sel1 R, sel0 R, of_decide_eq_true (allL_spec shapeOK orders4 orders4_shape_check R h),
    allL_spec distOK orders4 orders4_dist_check R h⟩

/-- **Orientation of a complete history**: `±1`, positive iff the selection order is even. -/
theorem hist_orientation {R : List (Child four)} (h : InL R orders4) :
    (histVol R = 𝟙 ∧ histEven R = true) ∨ (histVol R = -𝟙 ∧ histEven R = false) := by
  obtain ⟨c3, c2, c1, c0, rfl, hd⟩ := orders4_shape h
  show (frameVol c0 c1 c2 c3 = 𝟙 ∧ evenB4 c0 c1 c2 c3 = true) ∨
    (frameVol c0 c1 c2 c3 = -𝟙 ∧ evenB4 c0 c1 c2 c3 = false)
  rw [frameVol_eq hd]
  exact sgnP_values hd

theorem histVol_ne_zero {R : List (Child four)} (h : InL R orders4) : histVol R ≠ 𝟘 := by
  rcases hist_orientation h with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact one_ne_zero'
  · exact fun h0 => one_ne_zero' (by rw [← neg_neg (𝟙 : QStar), h0, neg_zero])

/-- **A complete history determines a basis of `T`**: its frame has nonzero volume, hence spans
and is linearly independent. -/
theorem hist_frame_basis {R : List (Child four)} (h : InL R orders4) :
    ∃ c3 c2 c1 c0, R = [c3, c2, c1, c0] ∧
      vol (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0) ≠ 𝟘 ∧
      (∀ x : TT, ∃ a1 a2 a3 : QStar, x = comb a1 a2 a3 (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0)) ∧
      (∀ a1 a2 a3 : QStar, comb a1 a2 a3 (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0) = zeroT →
        a1 = 𝟘 ∧ a2 = 𝟘 ∧ a3 = 𝟘) := by
  obtain ⟨c3, c2, c1, c0, hR, hd⟩ := orders4_shape h
  have hv : vol (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0) ≠ 𝟘 := by
    have := histVol_ne_zero h
    rw [hR] at this
    exact this
  exact ⟨c3, c2, c1, c0, hR, hv, (frame_basis hv).1, (frame_basis hv).2⟩

/-! ## Counting, reversal, partial histories -/

def twelve : TreeN := six + six

theorem hist_even_count : countP histEven orders4 = twelve := by decide +kernel

theorem hist_odd_count : countP (fun R => !histEven R) orders4 = twelve := by decide +kernel

/-- Reversal of a four-step order. -/
def rev4 (R : List (Child four)) : List (Child four) := [sel0 R, sel1 R, sel2 R, sel3 R]

/-- Exchange of the last two selections. -/
def swapLast (R : List (Child four)) : List (Child four) := [sel2 R, sel3 R, sel1 R, sel0 R]

theorem rev_check : allL (fun R => decide (histEven (rev4 R) = histEven R)) orders4 = true := by
  decide +kernel

/-- **Reversal of the historical order preserves the orientation** (a reversal of four entries is
even). -/
theorem hist_reverse {R : List (Child four)} (h : InL R orders4) :
    histEven (rev4 R) = histEven R := by
  exact of_decide_eq_true (allL_spec _ orders4 rev_check R h)

theorem swap_check : allL (fun R => decide (histEven (swapLast R) = !histEven R)) orders4 = true := by
  decide +kernel

theorem swap_shape_check : allL (fun R => distOK (swapLast R)) orders4 = true := by
  decide +kernel

/-- **Exchanging the last two selections reverses the orientation.** -/
theorem hist_swap_last {R : List (Child four)} (h : InL R orders4) :
    histEven (swapLast R) = !histEven R :=
  of_decide_eq_true (allL_spec _ orders4 swap_check R h)

/-- **Two-step partial histories do not determine the orientation**: the completions `R` and
`swapLast R` (same first two selections) have opposite orientations. -/
theorem two_step_ambiguous {R : List (Child four)} (h : InL R orders4) :
    histVol (swapLast R) = -histVol R := by
  obtain ⟨c3, c2, c1, c0, rfl, hd⟩ := orders4_shape h
  have hd' : distinctB c0 c1 c3 c2 = true :=
    allL_spec _ orders4 swap_shape_check [c3, c2, c1, c0] h
  have e1 := hist_swap_last h
  show frameVol c0 c1 c3 c2 = -frameVol c0 c1 c2 c3
  rw [frameVol_eq hd, frameVol_eq hd']
  rcases sgnP_values hd with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases sgnP_values hd' with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exfalso
    have : evenB4 c0 c1 c3 c2 = !evenB4 c0 c1 c2 c3 := e1
    rw [b1, b2] at this
    exact Bool.noConfusion this
  · rw [a1, a2]
  · rw [a1, a2, neg_neg]
  · exfalso
    have : evenB4 c0 c1 c3 c2 = !evenB4 c0 c1 c2 c3 := e1
    rw [b1, b2] at this
    exact Bool.noConfusion this

def tail3 (R : List (Child four)) : List (Child four) := tlC R

theorem three_check : allL (fun R => allL (fun R' =>
    !decide (tail3 R = tail3 R') || decide (R = R')) orders4) orders4 = true := by
  decide +kernel

/-- **Three-step partial histories have a unique completion** (hence determine the orientation). -/
theorem hist_three_determines {R R' : List (Child four)} (h : InL R orders4) (h' : InL R' orders4)
    (ht : tail3 R = tail3 R') : R = R' := by
  have e := allL_spec _ orders4 (allL_spec _ orders4 three_check R h) R' h'
  rw [decide_eq_true ht] at e
  exact of_decide_eq_true e

/-! ## Relabelling of histories -/

theorem ediffT_push (σ : CPerm four) (c d : Child four) :
    ediffT (σ.fwd c) (σ.fwd d) = pushT σ (ediffT c d) := by
  apply TT_ext
  intro i
  show delta (σ.fwd c) 𝟙 i + -delta (σ.fwd d) 𝟙 i = delta c 𝟙 (σ.bwd i) + -delta d 𝟙 (σ.bwd i)
  rw [← delta_perm σ (σ.bwd i) c, ← delta_perm σ (σ.bwd i) d, σ.fb]

/-- **Relabelling multiplies the history orientation by the sign of the relabelling.** -/
theorem histVol_relabel (σ : CPerm four) (c3 c2 c1 c0 : Child four) :
    histVol (mapL σ.fwd [c3, c2, c1, c0]) = sgnQ σ * histVol [c3, c2, c1, c0] := by
  show vol (ediffT (σ.fwd c1) (σ.fwd c0)) (ediffT (σ.fwd c2) (σ.fwd c0)) (ediffT (σ.fwd c3) (σ.fwd c0)) =
    sgnQ σ * vol (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0)
  rw [ediffT_push, ediffT_push, ediffT_push, vol_push]

/-! ## History-dependent products -/

/-- The orientation `ω_H = s_H · vol` of a history, normalised on its frame. -/
def omegaH (R : List (Child four)) (x y z : TT) : QStar := histVol R * vol x y z

theorem omegaH_normalised (c3 c2 c1 c0 : Child four) (h : InL [c3, c2, c1, c0] orders4) :
    omegaH [c3, c2, c1, c0] (ediffT c1 c0) (ediffT c2 c0) (ediffT c3 c0) = 𝟙 := by
  unfold omegaH
  show histVol [c3, c2, c1, c0] * histVol [c3, c2, c1, c0] = 𝟙
  rcases hist_orientation h with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact mul_one _
  · rw [neg_mul_neg, one_mul]

/-- The product determined by the history `R` (cross products of `ω_H` and of its inverse). -/
def prodH (R : List (Child four)) (z w : Z4) : Z4 := zmulSZ (histVol R) (histVol R) z w

theorem prodH_even {R : List (Child four)} (h : InL R orders4) (he : histEven R = true) (z w : Z4) :
    prodH R z w = zmul z w := by
  rcases hist_orientation h with ⟨e, _⟩ | ⟨_, e2⟩
  · unfold prodH; rw [e, zmulSZ_one]
  · rw [he] at e2; exact Bool.noConfusion e2

theorem prodH_odd {R : List (Child four)} (h : InL R orders4) (he : histEven R = false) (z w : Z4) :
    prodH R z w = zmulOpp z w := by
  rcases hist_orientation h with ⟨_, e2⟩ | ⟨e, _⟩
  · rw [he] at e2; exact Bool.noConfusion e2
  · unfold prodH; rw [e]; rfl

/-- **Equality of history products on the fixed labelled carrier iff equal parity.** -/
theorem prodH_eq_iff {R R' : List (Child four)} (h : InL R orders4) (h' : InL R' orders4) :
    (∀ z w, prodH R z w = prodH R' z w) ↔ histEven R = histEven R' := by
  constructor
  · intro hall
    cases e1 : histEven R <;> cases e2 : histEven R'
    · rfl
    · exfalso
      have := hall X1 X2
      rw [prodH_odd h e1, prodH_even h' e2] at this
      exact opposite_ne this
    · exfalso
      have := hall X1 X2
      rw [prodH_even h e1, prodH_odd h' e2] at this
      exact opposite_ne this.symm
    · rfl
  · intro he z w
    cases e1 : histEven R
    · rw [prodH_odd h e1, prodH_odd h' (he ▸ e1)]
    · rw [prodH_even h e1, prodH_even h' (he ▸ e1)]

/-- **All history products are isomorphic** to the standard one (identity for even, `θ` for odd
histories). -/
theorem prodH_iso {R : List (Child four)} (h : InL R orders4) :
    (histEven R = true ∧ ∀ z w, prodH R z w = zmul z w) ∨
    (histEven R = false ∧ ∀ z w, thetaZ (prodH R z w) = zmul (thetaZ z) (thetaZ w)) := by
  cases e : histEven R
  · exact Or.inr ⟨rfl, fun z w => by rw [prodH_odd h e, theta_iso]⟩
  · exact Or.inl ⟨rfl, fun z w => prodH_even h e z w⟩

/-- **Transport**: relabelling by `σ` maps the product of `R` to the product of `σ R`. -/
theorem prodH_transport (σ : CPerm four) (c3 c2 c1 c0 : Child four) (z w : Z4) :
    actZ σ (prodH [c3, c2, c1, c0] z w) =
    prodH (mapL σ.fwd [c3, c2, c1, c0]) (actZ σ z) (actZ σ w) := by
  unfold prodH
  rw [actZ_zmulSZ, histVol_relabel]

/-! ## The static response does not determine an orientation -/

def ordId : List (Child four) := [q4, q3, q2, q1]
def ordSw : List (Child four) := [q4, q3, q1, q2]

theorem ordId_mem : InL ordId orders4 := (memB_iff ordId orders4).mp (by decide +kernel)

theorem ordSw_mem : InL ordSw orders4 := (memB_iff ordSw orders4).mp (by decide +kernel)

/-- **No canonical orientation from the static structure**: two complete histories with the same
final network (`orders4_final`) induce opposite orientations and different products on the fixed
carrier. -/
theorem static_response_no_orientation (v : Word (Child four)) :
    EndpointEq (ordHist v ordId) (ordHist v ordSw) ∧ histVol ordId = 𝟙 ∧ histVol ordSw = -𝟙 ∧
    ¬ ∀ z w, prodH ordId z w = prodH ordSw z w := by
  refine ⟨orders4_final v ordId_mem ordSw_mem, ?_, ?_, ?_⟩
  · rcases hist_orientation ordId_mem with ⟨e, _⟩ | ⟨_, e⟩
    · exact e
    · exact absurd e (by decide)
  · rcases hist_orientation ordSw_mem with ⟨_, e⟩ | ⟨e, _⟩
    · exact absurd e (by decide)
    · exact e
  · intro hall
    have := (prodH_eq_iff ordId_mem ordSw_mem).mp hall
    exact absurd this (by decide)

end Zorn
end LocalStar
end
