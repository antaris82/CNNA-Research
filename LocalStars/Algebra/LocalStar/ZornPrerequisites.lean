module

public import LocalStar.ZornInformation

@[expose] public section

/-!
# Task 16 — Parts VII and VIII (items 25–28, 35–36). Orientation and product data on the
24 complete four-child histories

All statements are on the explicit domain `ZornInfo.Complete` (membership in `orders4`, the 24
duplicate-free complete orders of the four children); the ordering parameter is not time.

**H05 / item 28 — product versus orientation.**  On the 24 histories the fixed-carrier product
`prodH` and the orientation `histVol` have the **same fibers** (`product_orientation_fibers`): the
product determines the orientation and conversely (`orientation_from_product`,
`product_from_orientation`).  This is uniqueness inside the two-product family `{zmul, zmulOpp}`
only; no classification of all bilinear products is claimed.

**H03 — weaker observables.**  Final endpoint, orientation and last commutator **together** do not
determine the history: `[q4, q3, q2, q1]` and `[q4, q2, q1, q3]` have the same endpoint, the same
orientation (an even relabelling: a three-cycle), the same last commutator and are different
(`endpoint_orientation_last_insufficient`).  Hence final endpoint alone, final endpoint plus
orientation, and final endpoint plus last commutator are each insufficient on this domain
(`endpoint_orientation_collision`), whereas `Ω` alone is sufficient there
(`HistPre.omega_alone_complete`).  No minimality claim for `Ω` is made.

**Item 26.**  A child relabelling preserves the fixed oriented product iff it is even
(`actZ_aut_iff`, from Task 14 `actZ_even_aut`, `actZ_odd_not_aut`); `no_full_S4_equivariance`
excludes exactly the odd relabellings for this fixed product and this action.

**Item 36 — factorization.**  `History → Orientation → ZornProduct` on the 24 histories:
`prodH` factors through `histVol` (`product_factors_orientation`), the final network does not
determine either (Task 15 `orientation_collision`, `product_collision`).
-/

open CSR CRing TField TOField FinSum ChildModule ListOps

namespace LocalStar
namespace ZornPre

open Info Zorn ZornInfo

/-- A second even complete order with the same last child as `ordId` (a three-cycle of the
earlier three children). -/
def ordAlt : List (Child four) := [q4, q2, q1, q3]

theorem ordAlt_mem : InL ordAlt orders4 := (memB_iff ordAlt orders4).mp (by decide +kernel)

theorem ordAlt_ne : ordId ≠ ordAlt := by decide +kernel

theorem histEven_ordId_ordAlt : histEven ordId = histEven ordAlt := by decide +kernel

/-- **Product and orientation have the same fibers** on the 24 complete histories. -/
theorem product_orientation_fibers : SameFibersOn Complete prodH histVol := fun R R' h h' =>
  (product_fibers R R' h h').trans (orientation_fibers R R' h h').symm

theorem orientation_from_product {R R' : List (Child four)} (h : Complete R) (h' : Complete R')
    (e : prodH R = prodH R') : histVol R = histVol R' :=
  (product_orientation_fibers R R' h h').mp e

theorem product_from_orientation {R R' : List (Child four)} (h : Complete R) (h' : Complete R')
    (e : histVol R = histVol R') : prodH R = prodH R' :=
  (product_orientation_fibers R R' h h').mpr e

/-- The factorization `History → Orientation → Product` on the domain. -/
theorem product_factors_orientation : FactorsOn Complete histVol prodH :=
  fun _ _ h h' e => product_from_orientation h h' e

/-- **Endpoint, orientation and last commutator together are insufficient.** -/
theorem endpoint_orientation_last_insufficient (v : Word (Child four)) :
    EndpointEq (ordHist v ordId) (ordHist v ordAlt) ∧ histVol ordId = histVol ordAlt ∧
    (∀ u w, (ordHist v ordId).lastComm u w = (ordHist v ordAlt).lastComm u w) ∧ ordId ≠ ordAlt :=
  ⟨orders4_final v ordId_mem ordAlt_mem,
    (orientation_fibers ordId ordAlt ordId_mem ordAlt_mem).mpr histEven_ordId_ordAlt,
    (orders4_last_iff v (c := q4) (d := q4) (R₁ := [q3, q2, q1]) (R₂ := [q2, q1, q3])
      ordId_mem ordAlt_mem).mpr rfl,
    ordAlt_ne⟩

/-- The pair (final network, orientation) collides on the domain. -/
def endpoint_orientation_collision (v : Word (Child four)) :
    Collision (pairMap (finalNet v) histVol) (fun R => R) :=
  ⟨ordId, ordAlt, by
    show (finalNet v ordId, histVol ordId) = (finalNet v ordAlt, histVol ordAlt)
    obtain ⟨⟨hc, hf⟩, hv, _, _⟩ := endpoint_orientation_last_insufficient v
    have e : finalNet v ordId = finalNet v ordAlt := by
      unfold finalNet
      rw [hc, hf]
    rw [e, hv], ordAlt_ne⟩

/-- **Item 26 — necessary and sufficient condition**: a child relabelling preserves the fixed
oriented product `zmul` iff it is even.  (This concerns the labelled action `actZ` on the fixed
carrier only; it is not a statement about other actions or other products.) -/
theorem actZ_aut_iff (σ : CPerm four) :
    (∀ z w, actZ σ (zmul z w) = zmul (actZ σ z) (actZ σ w)) ↔ evenP σ = true := by
  constructor
  · intro h
    cases e : evenP σ with
    | true => rfl
    | false => exact absurd h (actZ_odd_not_aut σ e)
  · intro h z w
    exact actZ_even_aut σ h z w

end ZornPre
end LocalStar
end
