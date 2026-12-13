module

public import LocalStar.InformationFibers
public import LocalStar.ZornTransport

@[expose] public section

/-!
# Task 15 — Part XI. Histories, orientations, Zorn products and the Schur projection

Domain: the 24 complete four-child selection orders `R ∈ orders4` (Task 11/14), the historical
orientation `histVol R ∈ {±1}`, its parity `histEven R`, the history product
`prodH R : Z4 → Z4 → Z4`, and the concrete Schur projection `schurZ (a,x,α,d) = (0,x,α,0)`.

* **Orientation classes** (CASE I): on `orders4`, the fibers of the orientation, of the parity and
  of the product all coincide (`orientation_fibers`, `product_fibers`); the product is recovered
  from the orientation class (`product_from_parity`: `zmul` for even, `zmulOpp` for odd), so
  24 labelled histories collapse to exactly two fixed-carrier products.
* **No orientation from the static endpoint**: two complete histories with the same final network
  have different orientations and products (`orientation_collision`, `product_collision`); the
  orientation is additional historical data, not a function of the final network.
* **Schur projection** (CASE J): `schurZ` has fibers "same transverse components"
  (`schurZ_fiber`): it forgets exactly the two longitudinal scalars.  Product descent along
  `schurZ` is literally the factorization of `(z,w) ↦ schurZ(zw)` through
  `(z,w) ↦ (schurZ z, schurZ w)` (`descends_iff_factors`), and the pair `(e_L, X₁)`, `(0, X₁)`
  is an explicit collision (`schur_collision`), giving a second proof of
  `¬ Descends schurZ` (`schur_not_descends'`).
-/

open CSR CRing TField TOField FinSum ChildModule ListOps

namespace LocalStar
namespace ZornInfo

open Info Zorn

theorem one_ne_neg_one : (𝟙 : QStar) ≠ -𝟙 := fun h => by
  have e : (𝟙 : QStar) + 𝟙 = -𝟙 + 𝟙 := congrArg (fun t => t + 𝟙) h
  rw [neg_add_cancel] at e
  apply natCast_succ_ne_zero (K := QStar) TreeN.one
  show 𝟙 + (𝟙 + 𝟘) = 𝟘
  rw [add_zero]
  exact e

/-- The domain of complete four-child histories. -/
def Complete (R : List (Child four)) : Prop := InL R orders4

/-- **Orientation and parity have the same fibers** on complete histories. -/
theorem orientation_fibers : SameFibersOn Complete histVol histEven := by
  intro R R' h h'
  rcases hist_orientation h with ⟨v1, e1⟩ | ⟨v1, e1⟩ <;>
    rcases hist_orientation h' with ⟨v2, e2⟩ | ⟨v2, e2⟩ <;> rw [v1, v2, e1, e2]
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun e => absurd e one_ne_neg_one, fun e => nomatch e⟩
  · exact ⟨fun e => absurd e.symm one_ne_neg_one, fun e => nomatch e⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Products and parity have the same fibers** on complete histories. -/
theorem product_fibers : SameFibersOn Complete prodH histEven := fun _ _ h h' =>
  ⟨fun e => (prodH_eq_iff h h').mp (fun z w => congrFun (congrFun e z) w),
   fun e => funext fun z => funext fun w => (prodH_eq_iff h h').mpr e z w⟩

/-- **The product is reconstructed from the orientation class.** -/
theorem product_from_parity {R : List (Child four)} (h : Complete R) :
    prodH R = (match histEven R with | true => zmul | false => zmulOpp) := by
  cases e : histEven R with
  | true => exact funext fun z => funext fun w => prodH_even h e z w
  | false => exact funext fun z => funext fun w => prodH_odd h e z w

/-- The final network of the complete order `R` at the center `v`. -/
def finalNet (v : Word (Child four)) (R : List (Child four)) : Word (Child four) × Sel four :=
  ((ordHist v R).center, (ordHist v R).final)

theorem finalNet_same (v : Word (Child four)) : finalNet v ordId = finalNet v ordSw := by
  obtain ⟨⟨hc, hf⟩, _, _, _⟩ := static_response_no_orientation v
  unfold finalNet
  rw [hc, hf]

theorem histVol_differ : histVol ordId ≠ histVol ordSw := by
  obtain ⟨_, h1, h2, _⟩ := static_response_no_orientation Word.root
  rw [h1, h2]
  exact one_ne_neg_one

theorem prodH_differ : prodH ordId ≠ prodH ordSw := by
  obtain ⟨_, _, _, h⟩ := static_response_no_orientation Word.root
  exact fun e => h (fun z w => congrFun (congrFun e z) w)

/-- **The orientation is not a function of the final network.** -/
def orientation_collision (v : Word (Child four)) : Collision (finalNet v) histVol :=
  ⟨ordId, ordSw, finalNet_same v, histVol_differ⟩

/-- The fixed-carrier product is not a function of the final network. -/
def product_collision (v : Word (Child four)) : Collision (finalNet v) prodH :=
  ⟨ordId, ordSw, finalNet_same v, prodH_differ⟩

/-! ## The Schur projection -/

theorem schurZ_fiber (z z' : Z4) : FiberEq schurZ z z' ↔ z.x = z'.x ∧ z.al = z'.al := by
  constructor
  · intro h
    have h' : schurZ z = schurZ z' := h
    have h1 := congrArg Z4.x h'
    have h2 := congrArg Z4.al h'
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    show (⟨𝟘, z.x, z.al, 𝟘⟩ : Z4) = ⟨𝟘, z'.x, z'.al, 𝟘⟩
    rw [h1, h2]

/-- The pair map and the product observable. -/
def schurPair (p : Z4 × Z4) : Z4 × Z4 := (schurZ p.1, schurZ p.2)
def schurProd (p : Z4 × Z4) : Z4 := schurZ (zmul p.1 p.2)

/-- **Descent is factorization.** -/
theorem descends_iff_factors : Descends schurZ ↔ Factors schurPair schurProd := by
  constructor
  · intro h p p' e
    exact h p.1 p'.1 p.2 p'.2 (congrArg Prod.fst e) (congrArg Prod.snd e)
  · intro h z z' w w' e1 e2
    exact h (z, w) (z', w') (by show (schurZ z, schurZ w) = (schurZ z', schurZ w'); rw [e1, e2])

/-- **CASE J**: `(e_L, X₁)` and `(0, X₁)` have the same projections, different projected products. -/
def schur_collision : Collision schurPair schurProd :=
  ⟨(eL, X1), (zeroZ, X1), rfl, fun h => by
    have h' : schurZ (zmul eL X1) = schurZ (zmul zeroZ X1) := h
    rw [zmul_zero_left] at h'
    exact schurZ_X1_ne h'⟩

theorem schur_not_descends' : ¬ Descends schurZ := fun h =>
  schur_collision.not_factors (descends_iff_factors.mp h)

end ZornInfo
end LocalStar
end
