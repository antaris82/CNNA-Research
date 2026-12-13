module

public import LocalStar.ZornHistory

@[expose] public section

/-!
# Algebra transport, interface data and Schur-reduction obstructions (Task 14, Parts VIII–IX)

All maps below are maps of **algebra elements** `Z₄ → Z₄`, constructed explicitly; the operator
transport `tr` of `CompositionTransport` (a map of response operators) is *not* such a map.

**Descent ⇔ kernel ideal** (`descends_iff`).  For an additive map `F : Z₄ → Z₄`, the product
descends to the image (`F(zw)` depends only on `F z`, `F w`; `Descends F`) **iff** the kernel of
`F` is a two-sided ideal (`KerIdeal F`).  If the unit lies in the kernel, descent forces `F = 0`
(`descends_unit_kernel`).

**Associator transport** (`assoc_transport`).  An additive multiplicative `F` satisfies
`F(Assoc(x,y,z)) = Assoc(F x, F y, F z)`; if `F` is injective a nonzero associator stays nonzero
(`assoc_nonzero_of_injective`; e.g. every even relabelling, `actZ_even_assoc`).  Injectivity cannot be
dropped: the zero map is additive and multiplicative and kills the nonzero associator
(`zero_map_kills_assoc`).

**Schur elimination of the center** (`schurZ`).  The reduced response `P_all` of the four-ary star
(center eliminated, all children retained) fixes `T` pointwise and kills the constants
(`respP_all_T`, `respP_all_ones`), so the induced map on the algebra carrier is
`E(a, x, α, d) = (0, x, α, 0)` (`P` on `L ⊕ T`, its contragredient on `T* ⊕ L*`; `schurZ_LT`).
It is additive and idempotent but kills the unit, its kernel is **not** an ideal
(`schurZ_not_kerIdeal`, explicit witness `e_L · X₁`), so the Zorn product does **not** descend to
the reduced carrier (`schurZ_not_descends`), and `E` is not multiplicative
(`schurZ_not_multiplicative`).

**Retained interface** (Part VIII).  Both local carriers are built on the same labelled child
module, so the label identification is the identity of `Z₄` (multiplicative, norm- and
unit-preserving); a relabelling `σ` transports the product iff `σ` is even (`actZ_even_aut`,
`actZ_odd_not_aut`).  With orientations taken from complete local histories at the two centers, the
two products agree under the identification iff the histories have equal parity
(`interface_product_iff`), and every history at one center is matched by histories of *both*
parities at the other (`interface_ambiguity`): the interface does not identify orientations
canonically.  The pair algebra `Z₄ × Z₄` with the sum norm is not a composition algebra
(`pair_not_composition`): two local Zorn algebras do not compose into a larger one this way.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Elementary `Z₄` arithmetic -/

theorem toZ8_eL : toZ8 eL = ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := rfl

def s4 : Z8 PE := symZ k24

theorem c_zmul_zero_l : checkZ (zmulG pZero sW) pZero = true := by decide +kernel
theorem c_zmul_zero_r : checkZ (zmulG sZ pZero) pZero = true := by decide +kernel
theorem c_split : checkZ (zmulG sZ sW)
    (addG (zmulG (addG sZ (negG sU)) sW) (addG (zmulG sU (addG sW (negG s4))) (zmulG sU s4))) = true := by
  decide +kernel
theorem c_add_zero_l : checkZ (addG pZero sZ) sZ = true := by decide +kernel
theorem c_add_neg : checkZ (addG sZ (negG sZ)) pZero = true := by decide +kernel

theorem zmul_zero_left (w : Z4) : zmul zeroZ w = zeroZ :=
  Z4_ext (by rw [toZ8_zmul, toZ8_zero]; exact eqZ_of_check (lookup (toL (toZ8 zeroZ) ++ toL (toZ8 w))) c_zmul_zero_l)

theorem zmul_zero_right (z : Z4) : zmul z zeroZ = zeroZ :=
  Z4_ext (by rw [toZ8_zmul, toZ8_zero]; exact eqZ_of_check (lookup (toL (toZ8 z))) c_zmul_zero_r)

theorem addZ_zero_left (z : Z4) : addZ zeroZ z = z :=
  Z4_ext (by rw [toZ8_add, toZ8_zero]; exact eqZ_of_check (lookup (toL (toZ8 z))) c_add_zero_l)

theorem addZ_negZ (z : Z4) : addZ z (negZ z) = zeroZ :=
  Z4_ext (by rw [toZ8_add, toZ8_neg, toZ8_zero]; exact eqZ_of_check (lookup (toL (toZ8 z))) c_add_neg)

theorem zmul_split (z w z' w' : Z4) :
    zmul z w = addZ (zmul (addZ z (negZ z')) w) (addZ (zmul z' (addZ w (negZ w'))) (zmul z' w')) :=
  Z4_ext (by
    rw [toZ8_zmul, toZ8_add, toZ8_zmul, toZ8_add, toZ8_neg, toZ8_add, toZ8_zmul, toZ8_add, toZ8_neg,
      toZ8_zmul]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ (toL (toZ8 z') ++ toL (toZ8 w'))))) c_split)

/-! ## Descent of the product along additive maps -/

/-- Additive endomorphisms of the carrier. -/
structure Additive (F : Z4 → Z4) : Prop where
  map_add : ∀ z w, F (addZ z w) = addZ (F z) (F w)
  map_neg : ∀ z, F (negZ z) = negZ (F z)

theorem Additive.map_zero {F : Z4 → Z4} (hF : Additive F) : F zeroZ = zeroZ := by
  apply toZ8_addZ_self
  rw [← hF.map_add, addZ_zero_left]

theorem Additive.sub_eq {F : Z4 → Z4} (hF : Additive F) {z z' : Z4} (h : F z = F z') :
    F (addZ z (negZ z')) = zeroZ := by
  rw [hF.map_add, hF.map_neg, h, addZ_negZ]

/-- The product descends along `F`: `F(zw)` depends only on `F z` and `F w`. -/
def Descends (F : Z4 → Z4) : Prop :=
  ∀ z z' w w', F z = F z' → F w = F w' → F (zmul z w) = F (zmul z' w')

/-- The kernel of `F` is a two-sided ideal. -/
def KerIdeal (F : Z4 → Z4) : Prop :=
  ∀ k z, F k = zeroZ → F (zmul k z) = zeroZ ∧ F (zmul z k) = zeroZ

/-- **Descent ⇔ kernel ideal** (for additive maps). -/
theorem descends_iff {F : Z4 → Z4} (hF : Additive F) : Descends F ↔ KerIdeal F := by
  constructor
  · intro hD k z hk
    have hk' : F k = F zeroZ := hk.trans hF.map_zero.symm
    constructor
    · rw [hD k zeroZ z z hk' rfl, zmul_zero_left, hF.map_zero]
    · rw [hD z z k zeroZ rfl hk', zmul_zero_right, hF.map_zero]
  · intro hI z z' w w' hz hw
    rw [zmul_split z w z' w', hF.map_add, hF.map_add, (hI _ w (hF.sub_eq hz)).1,
      (hI _ z' (hF.sub_eq hw)).2, addZ_zero_left, addZ_zero_left]

/-- If the unit lies in the kernel, descent forces `F = 0`. -/
theorem descends_unit_kernel {F : Z4 → Z4} (hF : Additive F) (hD : Descends F) (h1 : F oneZ = zeroZ)
    (z : Z4) : F z = zeroZ := by
  have e := ((descends_iff hF).mp hD oneZ z h1).1
  rw [zmul_one_left] at e
  exact e

/-! ## Associator transport -/

/-- **Associator transport** for additive multiplicative maps. -/
theorem assoc_transport {F : Z4 → Z4} (hF : Additive F) (hmul : ∀ z w, F (zmul z w) = zmul (F z) (F w))
    (x y z : Z4) : F (assocZ x y z) = assocZ (F x) (F y) (F z) := by
  unfold assocZ
  rw [hF.map_add, hF.map_neg, hmul, hmul, hmul, hmul]

/-- Injective additive multiplicative maps preserve nonzero associators. -/
theorem assoc_nonzero_of_injective {F : Z4 → Z4} (hF : Additive F)
    (hmul : ∀ z w, F (zmul z w) = zmul (F z) (F w)) (hinj : ∀ a b, F a = F b → a = b) {x y z : Z4}
    (h : assocZ x y z ≠ zeroZ) : assocZ (F x) (F y) (F z) ≠ zeroZ := fun e =>
  h (hinj _ _ (by rw [assoc_transport hF hmul, e, hF.map_zero]))

theorem actZ_additive (σ : CPerm four) : Additive (actZ σ) :=
  ⟨fun _ _ => Z4_mk_eq rfl (TT_ext fun _ => rfl) (TD_ext fun _ => rfl) rfl,
   fun _ => Z4_mk_eq rfl (TT_ext fun _ => rfl) (TD_ext fun _ => rfl) rfl⟩

/-- Even relabellings transport the nonzero associator `Assoc(X₁, X₂, X₃)` to a nonzero one. -/
theorem actZ_even_assoc (σ : CPerm four) (h : evenP σ = true) :
    assocZ (actZ σ X1) (actZ σ X2) (actZ σ X3) ≠ zeroZ :=
  assoc_nonzero_of_injective (actZ_additive σ) (actZ_even_aut σ h)
    (fun a c e => by rw [← actZ_inv σ a, e, actZ_inv]) assoc_witness.2

/-- **Injectivity is needed**: the zero map is additive and multiplicative but kills the nonzero
associator. -/
theorem zero_map_kills_assoc :
    Additive (fun _ => zeroZ) ∧ (∀ z w : Z4, (fun _ => zeroZ) (zmul z w) = zmul ((fun _ => zeroZ) z) ((fun _ => zeroZ) w)) ∧
    assocZ X1 X2 X3 ≠ zeroZ ∧ (fun _ => zeroZ) (assocZ X1 X2 X3) = zeroZ :=
  ⟨⟨fun _ _ => (addZ_zero_left zeroZ).symm,
    fun _ => Z4_ext (z8_ext neg_zero.symm neg_zero.symm neg_zero.symm neg_zero.symm neg_zero.symm
      neg_zero.symm neg_zero.symm neg_zero.symm)⟩,
   fun _ _ => (zmul_zero_left zeroZ).symm, assoc_witness.2, rfl⟩

/-! ## Schur elimination of the center -/

/-- The full selection of the four children. -/
def allA : Child four → Bool := fun _ => true

theorem sumC_one_eq : sumC four (fun j => ind (K := QStar) (allA j) * 𝟙) = natCast four := by
  rw [← coordSum_u (K := QStar) (b := four)]
  exact sumC_congr fun j => one_mul _

/-- `P_all` fixes `T` pointwise. -/
theorem respP_all_T (y : TT) (i : Child four) : cact (comp (respP allA)) y.1 i = y.1 i := by
  rw [← act_ground, act_respP_leaf]
  unfold meanA
  have hs : sumC four (fun j => ind (K := QStar) (allA j) * ground y.1 (LV.leaf j)) = 𝟘 := by
    show sumC four (fun j => 𝟙 * ground y.1 (LV.leaf j)) = 𝟘
    rw [sumC_congr (fun j => one_mul (ground y.1 (LV.leaf j)))]
    exact y.2
  rw [hs, mul_zero, neg_zero, add_zero]
  exact one_mul _

/-- `P_all` kills the constants. -/
theorem respP_all_ones (i : Child four) : cact (comp (respP allA)) ones i = 𝟘 := by
  rw [← act_ground, act_respP_leaf]
  unfold meanA
  have hc : card (K := QStar) four allA = natCast four := by
    unfold card
    rfl
  show 𝟙 * (𝟙 + -(inv (card four allA) * sumC four (fun j => ind (K := QStar) (allA j) * 𝟙))) = 𝟘
  rw [sumC_one_eq, hc, inv_mul_cancel' (natCast_ne_zero_of_pos (K := QStar) (n := four) (TreeN.zero_lt_succ three)), add_neg_cancel, mul_zero]

/-- The induced map on the algebra carrier: `E(a, x, α, d) = (0, x, α, 0)`. -/
def schurZ (z : Z4) : Z4 := ⟨𝟘, z.x, z.al, 𝟘⟩

/-- `E` is `P_all` on `L ⊕ T`: `P(a u + x) = x` (`= (E z).x`) for `x ∈ T`. -/
theorem schurZ_LT (z : Z4) (i : Child four) :
    cact (comp (respP allA)) (addV (smul z.a ones) z.x.1) i = (schurZ z).x.1 i := by
  rw [cact_add, cact_smul, respP_all_ones, respP_all_T, mul_zero, zero_add]
  rfl

theorem schurZ_additive : Additive schurZ :=
  ⟨fun _ _ => Z4_ext (z8_ext (add_zero 𝟘).symm rfl rfl rfl rfl rfl rfl (add_zero 𝟘).symm),
   fun _ => Z4_ext (z8_ext neg_zero.symm rfl rfl rfl rfl rfl rfl neg_zero.symm)⟩

theorem schurZ_idem (z : Z4) : schurZ (schurZ z) = schurZ z := rfl

theorem schurZ_one : schurZ oneZ = zeroZ := rfl

theorem c_eLX1 : polyCheck (zmulG ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩ pX1).x1
    PE.one = true := by decide +kernel

theorem schurZ_eLX1 : (toZ8 (schurZ (zmul eL X1))).x1 = 𝟙 := by
  show (toZ8 (zmul eL X1)).x1 = 𝟙
  rw [toZ8_zmul, toZ8_eL, toZ8_X1]
  exact polyCheck_sound (K := QStar) (lookup []) c_eLX1

theorem schurZ_X1_ne : schurZ (zmul eL X1) ≠ zeroZ := fun e => by
  have h := schurZ_eLX1
  rw [e] at h
  exact one_ne_zero' h.symm

/-- **The kernel of `E` is not an ideal**: `E(e_L) = 0` but `E(e_L · X₁) ≠ 0`. -/
theorem schurZ_not_kerIdeal : schurZ eL = zeroZ ∧ schurZ (zmul eL X1) ≠ zeroZ ∧ ¬ KerIdeal schurZ :=
  ⟨rfl, schurZ_X1_ne, fun h => schurZ_X1_ne (h eL X1 rfl).1⟩

/-- **The Zorn product does not descend along the Schur reduction.** -/
theorem schurZ_not_descends : ¬ Descends schurZ := fun h =>
  schurZ_not_kerIdeal.2.2 ((descends_iff schurZ_additive).mp h)

/-- `E` is not multiplicative. -/
theorem schurZ_not_multiplicative : ¬ ∀ z w, schurZ (zmul z w) = zmul (schurZ z) (schurZ w) := by
  intro h
  have e := h eL X1
  rw [show schurZ eL = zeroZ from rfl, zmul_zero_left] at e
  exact schurZ_X1_ne e

/-! ## Retained interface: orientation data from local histories -/

theorem swap_mem_check : allL (fun R => memB (swapLast R) orders4) orders4 = true := by decide +kernel

theorem swapLast_mem {R : List (Child four)} (h : ListOps.InL R orders4) : ListOps.InL (swapLast R) orders4 :=
  (memB_iff _ _).mp (allL_spec _ orders4 swap_mem_check R h)

/-- Under the label identification of the two local carriers, the history products agree iff the
two complete histories have equal parity. -/
theorem interface_product_iff {Rv Rw : List (Child four)} (hv : ListOps.InL Rv orders4) (hw : ListOps.InL Rw orders4) :
    (∀ z w, prodH Rv z w = prodH Rw z w) ↔ histEven Rv = histEven Rw :=
  prodH_eq_iff hv hw

/-- **Interface ambiguity**: for every complete history at one center there are complete histories
at the other center giving the same and giving a different product. -/
theorem interface_ambiguity {Rv : List (Child four)} (hv : ListOps.InL Rv orders4) :
    (∃ Rw, ListOps.InL Rw orders4 ∧ ∀ z w, prodH Rv z w = prodH Rw z w) ∧
    (∃ Rw, ListOps.InL Rw orders4 ∧ ¬ ∀ z w, prodH Rv z w = prodH Rw z w) := by
  refine ⟨⟨Rv, hv, fun _ _ => rfl⟩, ⟨swapLast Rv, swapLast_mem hv, fun h => ?_⟩⟩
  have e := (prodH_eq_iff hv (swapLast_mem hv)).mp h
  rw [hist_swap_last hv] at e
  cases ev : histEven Rv <;> rw [ev] at e <;> exact Bool.noConfusion e

/-! ## The pair algebra is not a composition algebra -/

def pmul (p q : Z4 × Z4) : Z4 × Z4 := (zmul p.1 q.1, zmul p.2 q.2)
def pnorm (p : Z4 × Z4) : QStar := normZ p.1 + normZ p.2

theorem normZ_one : normZ oneZ = 𝟙 := by
  show 𝟙 * 𝟙 + -𝟘 = 𝟙
  rw [neg_zero, add_zero, one_mul]

theorem two_ne_four : ((𝟙 : QStar) + 𝟙) ≠ (𝟙 + 𝟙) * (𝟙 + 𝟙) := fun e => by
  have d : ((𝟙 : QStar) + 𝟙) * (𝟙 + 𝟙) = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
    rw [left_distrib, mul_one]
  rw [d] at e
  exact two_ne_zero' (self_add_eq e)

/-- **`Z₄ × Z₄` with the sum norm is not a composition algebra.** -/
theorem pair_not_composition : ¬ ∀ p q, pnorm (pmul p q) = pnorm p * pnorm q := fun h => by
  have e := h (oneZ, oneZ) (oneZ, oneZ)
  unfold pmul pnorm at e
  rw [zmul_one_left, normZ_one] at e
  exact two_ne_four e

end Zorn
end LocalStar
end
