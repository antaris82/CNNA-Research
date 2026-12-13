module

public import LocalStar.ZornProduct

@[expose] public section

/-!
# The oriented Zorn algebra on `Z₄`: composition, alternativity, nonassociativity, complex
structures (Task 14, Parts IV–V)

All statements are about the intrinsic carrier `Z4 = L ⊕ T ⊕ T* ⊕ L*` and the product `zmul`
built from the dual evaluation and the two cross products (`LocalStar.ZornProduct`).  The
proofs transport the coordinate identities of `LocalStar.ZornCoord` through the linear
isomorphism `toZ8` (`toZ8_zmul`, `Z4_ext`).

* **Unit and conjugation** — `zmul_one_left/right`, `conjZ_conjZ`, `zmul_conjZ`
  (`z z̄ = N(z) 1`), `conjZ_zmul` (`z̄ z = N(z) 1`), `conjZ_anti` (`conj(zw) = w̄ z̄`),
  `normZ_conj`, `quadratic_relationZ`.
* **Norm composition** — `normZ_mul : N(zw) = N(z) N(w)` (principal theorem).
* **Alternative laws** — `altZ_left`, `altZ_right`, `flexibleZ`.
* **Nonassociativity** — `assoc_witness`: an explicit associator `= (−1, 0, 0, 1) ≠ 0`.
* **Zero divisors** — `zero_divisors`: `E_L · E_{L*} = 0` with both factors nonzero.
* **Normalisation classification** — `zmulSZ_composition_iff`: the product with cross products
  scaled by `(λ, μ)` is norm-multiplicative **iff** `λ μ = 1`.
* **Orientation reversal** — `theta_iso`: reversing the orientation (`λ = μ = −1`) yields an
  algebra isomorphic to the original via `θ = (a, −x, −α, d)`; `opposite_ne` shows the two
  products differ on the fixed labelled carrier.
* **Zorn identification** — `zorn_identification`: `toZ8` is a unital, norm-preserving linear
  algebra isomorphism onto Zorn's vector-matrix algebra over `QStar`.
* **Complex structures on `Z₄`** — `sq_neg_one_of_pair`, `qJ_sq`, `JqJq`: left multiplication by
  `q = (0, x, α, 0)` with `α(x) = −1` squares to `−id` (by left alternativity); it does not
  preserve `T` (`Jq_not_preserve_T`), so it does not contradict `no_complex_T4`
  (`carriers_distinguished`).  The norm is indefinite (`normZ_indefinite`), so no Hilbert
  structure is implied.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Unit, conjugation, associator -/

def oneZ : Z4 := ⟨𝟙, zeroT, zeroD, 𝟙⟩

def conjZ (z : Z4) : Z4 := ⟨z.d, negT z.x, negD z.al, z.a⟩

/-- The associator `(xy)z − x(yz)`. -/
def assocZ (x y z : Z4) : Z4 := addZ (zmul (zmul x y) z) (negZ (zmul x (zmul y z)))

theorem toZ8_one : toZ8 oneZ = oneK := rfl
theorem toZ8_conj (z : Z4) : toZ8 (conjZ z) = conjG (toZ8 z) := rfl

theorem toZ8_assoc (x y z : Z4) : toZ8 (assocZ x y z) = assocG (toZ8 x) (toZ8 y) (toZ8 z) := by
  unfold assocZ
  rw [toZ8_add, toZ8_neg, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul]
  rfl

theorem zmul_one_left (z : Z4) : zmul oneZ z = z :=
  Z4_ext (by rw [toZ8_zmul, toZ8_one, zmulG_one_left])

theorem zmul_one_right (z : Z4) : zmul z oneZ = z :=
  Z4_ext (by rw [toZ8_zmul, toZ8_one, zmulG_one_right])

theorem conjZ_conjZ (z : Z4) : conjZ (conjZ z) = z :=
  Z4_ext (by rw [toZ8_conj, toZ8_conj, conjG_conjG])

/-- `z · z̄ = N(z) 1`. -/
theorem zmul_conjZ (z : Z4) : zmul z (conjZ z) = smulZ (normZ z) oneZ :=
  Z4_ext (by rw [toZ8_zmul, toZ8_conj, toZ8_smul, normZ_coord, toZ8_one, zmulG_conj])

/-- `z̄ · z = N(z) 1`. -/
theorem conjZ_zmul (z : Z4) : zmul (conjZ z) z = smulZ (normZ z) oneZ :=
  Z4_ext (by rw [toZ8_zmul, toZ8_conj, toZ8_smul, normZ_coord, toZ8_one, conjG_zmulG])

/-- Conjugation is an anti-automorphism: `conj(z w) = conj(w) conj(z)`. -/
theorem conjZ_anti (z w : Z4) : conjZ (zmul z w) = zmul (conjZ w) (conjZ z) :=
  Z4_ext (by rw [toZ8_conj, toZ8_zmul, toZ8_zmul, toZ8_conj, toZ8_conj, conjG_anti])

theorem normZ_conj (z : Z4) : normZ (conjZ z) = normZ z := by
  rw [normZ_coord, normZ_coord, toZ8_conj, normG_conj]

/-- **Norm composition** `N(z w) = N(z) N(w)` (principal theorem). -/
theorem normZ_mul (z w : Z4) : normZ (zmul z w) = normZ z * normZ w := by
  rw [normZ_coord, normZ_coord, normZ_coord, toZ8_zmul, normG_mul]

/-- **Left alternativity** `z(zw) = (zz)w`. -/
theorem altZ_left (z w : Z4) : zmul z (zmul z w) = zmul (zmul z z) w :=
  Z4_ext (by rw [toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul, alt_left])

/-- **Right alternativity** `(wz)z = w(zz)`. -/
theorem altZ_right (z w : Z4) : zmul (zmul w z) z = zmul w (zmul z z) :=
  Z4_ext (by rw [toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul, alt_right])

/-- **Flexibility** `(zw)z = z(wz)`. -/
theorem flexibleZ (z w : Z4) : zmul (zmul z w) z = zmul z (zmul w z) :=
  Z4_ext (by rw [toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul, flexible])

/-- Every element satisfies `z² + N(z) 1 = B(z, 1) z` (degree two). -/
theorem quadratic_relationZ (z : Z4) :
    addZ (zmul z z) (smulZ (normZ z) oneZ) = smulZ (polZ z oneZ) z :=
  Z4_ext (by rw [toZ8_add, toZ8_zmul, toZ8_smul, toZ8_smul, normZ_coord, polZ_coord, toZ8_one,
    quadratic_relation])

/-! ## Bilinearity -/

theorem c_bil_l : checkZ (zmulG (addG sZ sW) sU) (addG (zmulG sZ sU) (zmulG sW sU)) = true := by
  decide +kernel
theorem c_bil_r : checkZ (zmulG sU (addG sZ sW)) (addG (zmulG sU sZ) (zmulG sU sW)) = true := by
  decide +kernel
theorem c_sm_l : checkZ (zmulG (smulG (PE.var k24) sZ) sW) (smulG (PE.var k24) (zmulG sZ sW)) = true := by
  decide +kernel
theorem c_sm_r : checkZ (zmulG sZ (smulG (PE.var k24) sW)) (smulG (PE.var k24) (zmulG sZ sW)) = true := by
  decide +kernel

theorem zmul_add_left (z w u : Z4) : zmul (addZ z w) u = addZ (zmul z u) (zmul w u) :=
  Z4_ext (by
    rw [toZ8_zmul, toZ8_add, toZ8_add, toZ8_zmul, toZ8_zmul]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ toL (toZ8 u)))) c_bil_l)

theorem zmul_add_right (u z w : Z4) : zmul u (addZ z w) = addZ (zmul u z) (zmul u w) :=
  Z4_ext (by
    rw [toZ8_zmul, toZ8_add, toZ8_add, toZ8_zmul, toZ8_zmul]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ toL (toZ8 u)))) c_bil_r)

theorem zmul_smul_left (c : QStar) (z w : Z4) : zmul (smulZ c z) w = smulZ c (zmul z w) :=
  Z4_ext (by
    rw [toZ8_zmul, toZ8_smul, toZ8_smul, toZ8_zmul]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ (toL (toZ8 w) ++ [c])))) c_sm_l)

theorem zmul_smul_right (c : QStar) (z w : Z4) : zmul z (smulZ c w) = smulZ c (zmul z w) :=
  Z4_ext (by
    rw [toZ8_zmul, toZ8_smul, toZ8_smul, toZ8_zmul]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ (toL (toZ8 w) ++ [c])))) c_sm_r)

/-! ## Explicit elements -/

/-- The elements `(0, fT j, 0, 0)` and `(0, 0, fT* j, 0)` and the two scalar units. -/
def X1 : Z4 := ofZ8 ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩
def X2 : Z4 := ofZ8 ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩
def X3 : Z4 := ofZ8 ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩

theorem X1_x : X1.x = fT t3a := by
  apply TT_ext_cx
  · rw [cx_fT_aa]; exact cx_mkT_a _ _ _
  · rw [cx_fT_ab]; exact cx_mkT_b _ _ _
  · rw [cx_fT_ac]; exact cx_mkT_c _ _ _

theorem toZ8_X1 : toZ8 X1 = ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := toZ8_ofZ8 _
theorem toZ8_X2 : toZ8 X2 = ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := toZ8_ofZ8 _
theorem toZ8_X3 : toZ8 X3 = ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩ := toZ8_ofZ8 _

def pX1 : Z8 PE := ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def pX2 : Z8 PE := ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def pX3 : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero⟩
def pZero : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩

theorem c_assoc : checkZ (assocG pX1 pX2 pX3)
    ⟨-PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩ = true := by decide +kernel

/-- **Nonassociativity** (explicit witness): with `X₁ = (0, e₁ − e₀, 0, 0)` etc.,
`(X₁X₂)X₃ − X₁(X₂X₃) = (−1, 0, 0, 1)`, which is nonzero. -/
theorem assoc_witness :
    toZ8 (assocZ X1 X2 X3) = ⟨-𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩ ∧ assocZ X1 X2 X3 ≠ zeroZ := by
  have e : toZ8 (assocZ X1 X2 X3) = ⟨-𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩ := by
    rw [toZ8_assoc, toZ8_X1, toZ8_X2, toZ8_X3]
    exact eqZ_of_check (K := QStar) (lookup []) c_assoc
  refine ⟨e, fun h => ?_⟩
  have e2 := congrArg Z8.d e
  rw [h] at e2
  exact one_ne_zero' e2.symm

/-- The algebra is **not associative**. -/
theorem not_associative : ∃ x y z : Z4, zmul (zmul x y) z ≠ zmul x (zmul y z) := by
  refine ⟨X1, X2, X3, fun h => (assoc_witness).2 ?_⟩
  unfold assocZ
  rw [h]
  apply Z4_ext
  rw [toZ8_add, toZ8_neg]
  exact z8_ext (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _)
    (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _)

theorem c_zd : checkZ (zmulG ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
    ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩) pZero = true := by decide +kernel

/-- **Zero divisors**: `E_L · E_{L*} = 0` with `E_L ≠ 0 ≠ E_{L*}`. -/
theorem zero_divisors : eL ≠ zeroZ ∧ eLs ≠ zeroZ ∧ zmul eL eLs = zeroZ := by
  refine ⟨fun h => one_ne_zero' (congrArg Z4.a h), fun h => one_ne_zero' (congrArg Z4.d h), ?_⟩
  apply Z4_ext
  rw [toZ8_zmul]
  exact eqZ_of_check (K := QStar) (lookup []) c_zd

/-! ## The normalisation of the cross products is forced -/

theorem c_phi : polyCheck (phiG ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero⟩
    ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.one, PE.zero, PE.zero⟩) PE.one = true := by decide +kernel

/-- **Classification of the scaled family**: the product whose `T × T → T*` cross product is
scaled by `λ` and whose `T* × T* → T` cross product is scaled by `μ` satisfies norm composition
for all elements **iff** `λ μ = 1`. -/
theorem zmulSZ_composition_iff (lam mu : QStar) :
    (∀ z w, normZ (zmulSZ lam mu z w) = normZ z * normZ w) ↔ lam * mu = 𝟙 := by
  constructor
  · intro h
    let u : Z8 QStar := ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩
    let v : Z8 QStar := ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩
    have e := h (ofZ8 u) (ofZ8 v)
    rw [normZ_coord, normZ_coord, normZ_coord, toZ8_zmulSZ, toZ8_ofZ8, toZ8_ofZ8, normS_defect] at e
    have hp : phiG u v = 𝟙 := polyCheck_sound (K := QStar) (lookup []) c_phi
    rw [hp, mul_one] at e
    have e2 : normG u * normG v + (lam * mu + -𝟙) = normG u * normG v + 𝟘 := by rw [add_zero]; exact e
    exact eq_of_add_neg_eq_zero (add_left_cancel e2)
  · intro h z w
    rw [normZ_coord, normZ_coord, normZ_coord, toZ8_zmulSZ, normS_defect, h, add_neg_cancel, zero_mul,
      add_zero]

/-- The standard product is the member `λ = μ = 1` of the family. -/
theorem zmulSZ_one (z w : Z4) : zmulSZ 𝟙 𝟙 z w = zmul z w :=
  Z4_ext (by rw [toZ8_zmulSZ, toZ8_zmul, zmulS_one])

/-! ## Orientation reversal -/

/-- The orientation-reversed product (both cross products negated, i.e. `vol ↦ −vol`). -/
def zmulOpp (z w : Z4) : Z4 := zmulSZ (-𝟙) (-𝟙) z w

/-- `θ(a, x, α, d) = (a, −x, −α, d)`. -/
def thetaZ (z : Z4) : Z4 := ⟨z.a, negT z.x, negD z.al, z.d⟩

theorem toZ8_theta (z : Z4) : toZ8 (thetaZ z) = thetaG (toZ8 z) := rfl

theorem thetaZ_invol (z : Z4) : thetaZ (thetaZ z) = z :=
  Z4_ext (by
    rw [toZ8_theta, toZ8_theta]
    exact z8_ext rfl (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _) rfl)

/-- **The opposite orientation gives an isomorphic algebra**: `θ(z ·₋ w) = θ(z) · θ(w)`,
`θ` an involutive linear bijection preserving unit and norm. -/
theorem theta_iso (z w : Z4) : thetaZ (zmulOpp z w) = zmul (thetaZ z) (thetaZ w) :=
  Z4_ext (by
    unfold zmulOpp
    rw [toZ8_theta, toZ8_zmulSZ, toZ8_zmul, toZ8_theta, toZ8_theta, thetaG_mul])

theorem theta_norm (z : Z4) : normZ (thetaZ z) = normZ z := by
  unfold normZ thetaZ
  show z.a * z.d + -(-z.al.fn (negT z.x)) = z.a * z.d + -z.al.fn z.x
  have e : z.al.fn (negT z.x) = -z.al.fn z.x := by
    have h := z.al.map_smul (-𝟙) z.x
    have hx : smulT (-𝟙) z.x = negT z.x := TT_ext fun i => by
      show -𝟙 * z.x.1 i = -z.x.1 i
      rw [neg_mul, one_mul]
    rw [hx, neg_mul, one_mul] at h
    exact h
  rw [e, neg_neg]

theorem theta_one : thetaZ oneZ = oneZ :=
  Z4_ext (z8_ext rfl neg_zero neg_zero neg_zero neg_zero neg_zero neg_zero rfl)

theorem c_opp : polyCheck (zmulS (-PE.one) (-PE.one) pX1 pX2).l3 (-PE.one) = true := by decide +kernel
theorem c_std : polyCheck (zmulG pX1 pX2).l3 PE.one = true := by decide +kernel

/-- **On the fixed labelled carrier the two orientations give different products**:
`X₁ ·₋ X₂ ≠ X₁ · X₂`. -/
theorem opposite_ne : zmulOpp X1 X2 ≠ zmul X1 X2 := by
  intro h
  have e := congrArg (fun z => (toZ8 z).l3) h
  have e1 : (toZ8 (zmulOpp X1 X2)).l3 = -𝟙 := by
    unfold zmulOpp
    rw [toZ8_zmulSZ, toZ8_X1, toZ8_X2]
    exact polyCheck_sound (K := QStar) (lookup []) c_opp
  have e2 : (toZ8 (zmul X1 X2)).l3 = 𝟙 := by
    rw [toZ8_zmul, toZ8_X1, toZ8_X2]
    exact polyCheck_sound (K := QStar) (lookup []) c_std
  have e3 : -𝟙 = (𝟙 : QStar) := e1.symm.trans (e.trans e2)
  exact one_ne_neg_one' e3.symm

/-- `θ` is **not** an automorphism of the standard product: `θ(X₁X₂) ≠ θ(X₁)θ(X₂)`. -/
theorem theta_not_aut : thetaZ (zmul X1 X2) ≠ zmul (thetaZ X1) (thetaZ X2) := by
  intro h
  have e : thetaZ (zmul X1 X2) = thetaZ (zmulOpp X1 X2) := h.trans (theta_iso X1 X2).symm
  have e2 := congrArg thetaZ e
  rw [thetaZ_invol, thetaZ_invol] at e2
  exact opposite_ne e2.symm

/-! ## Identification with Zorn's vector-matrix algebra -/

/-- **Zorn identification**: `toZ8` is a linear bijection `Z4 → Z8 QStar` carrying the oriented
product to Zorn's vector-matrix product, the unit to `(1, 0, 0, 1)` and the norm `N` to the Zorn
determinant norm `a d − α·x`. -/
theorem zorn_identification :
    (∀ z w, toZ8 (zmul z w) = zmulG (toZ8 z) (toZ8 w)) ∧ toZ8 oneZ = oneK ∧
    (∀ z, normZ z = normG (toZ8 z)) ∧ (∀ z w, toZ8 (addZ z w) = addG (toZ8 z) (toZ8 w)) ∧
    (∀ c z, toZ8 (smulZ c z) = smulG c (toZ8 z)) ∧ (∀ u, toZ8 (ofZ8 u) = u) ∧
    (∀ z, ofZ8 (toZ8 z) = z) :=
  ⟨toZ8_zmul, toZ8_one, normZ_coord, toZ8_add, toZ8_smul, toZ8_ofZ8, ofZ8_toZ8⟩

/-- **Composition algebra** (bundled): dimension eight (`zBasis`), two-sided unit,
nondegenerate multiplicative quadratic norm with nonzero isotropic vectors, alternative. -/
theorem composition_algebra :
    (∀ z, zmul oneZ z = z ∧ zmul z oneZ = z) ∧ (∀ z w, normZ (zmul z w) = normZ z * normZ w) ∧
    (∀ z, (∀ w, polZ z w = 𝟘) → z = zeroZ) ∧ (∃ z, z ≠ zeroZ ∧ normZ z = 𝟘) ∧
    (∀ z w, zmul z (zmul z w) = zmul (zmul z z) w ∧ zmul (zmul w z) z = zmul w (zmul z z)) :=
  ⟨fun z => ⟨zmul_one_left z, zmul_one_right z⟩, normZ_mul, polZ_nondegenerate,
   ⟨eL, normZ_isotropic⟩, fun z w => ⟨altZ_left z w, altZ_right z w⟩⟩

/-! ## Square roots of `−1` and complex structures on `Z₄` -/

def negOneP : Z8 PE := ⟨-PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, -PE.one⟩

/-- Symbolic purely transverse element `(0, x, α, 0)`. -/
def sQ : Z8 PE := ⟨PE.zero, sZ.x1, sZ.x2, sZ.x3, sZ.l1, sZ.l2, sZ.l3, PE.zero⟩

theorem c_qsq : checkZ (zmulG sQ sQ) (smulG (dot3 sZ.l1 sZ.l2 sZ.l3 sZ.x1 sZ.x2 sZ.x3) oneP) = true := by
  decide +kernel

/-- For `q = (0, x, α, 0)`: `q² = α(x) · 1`.  In particular `q² = −1` iff `α(x) = −1`. -/
theorem sq_of_pair (x : TT) (α : TD) : zmul ⟨𝟘, x, α, 𝟘⟩ ⟨𝟘, x, α, 𝟘⟩ = smulZ (α.fn x) oneZ := by
  apply Z4_ext
  rw [toZ8_zmul, toZ8_smul, evalD, toZ8_one]
  exact eqZ_of_check (lookup (toL (toZ8 ⟨𝟘, x, α, 𝟘⟩))) c_qsq

theorem c_smneg : checkZ (smulG (-PE.one) oneP) (negG oneP) = true := by decide +kernel

theorem sq_neg_one_of_pair (x : TT) (α : TD) (h : α.fn x = -𝟙) :
    zmul ⟨𝟘, x, α, 𝟘⟩ ⟨𝟘, x, α, 𝟘⟩ = negZ oneZ := by
  rw [sq_of_pair, h]
  apply Z4_ext
  rw [toZ8_smul, toZ8_neg, toZ8_one]
  exact eqZ_of_check (K := QStar) (lookup []) c_smneg

/-- The explicit element `q = (0, e₁ − e₀, −fT*₁, 0)`. -/
def qJ : Z4 := ⟨𝟘, fT t3a, negD fDa, 𝟘⟩

theorem qJ_pair : (negD fDa).fn (fT t3a) = -𝟙 := by
  show -fDa.fn (fT t3a) = -𝟙
  rw [show fDa.fn (fT t3a) = 𝟙 from cl_mkD_a 𝟙 𝟘 𝟘]

/-- **A square root of `−1` in `Z₄`**: `q² = −1`. -/
theorem qJ_sq : zmul qJ qJ = negZ oneZ := sq_neg_one_of_pair _ _ qJ_pair

/-- Left multiplication by `q`. -/
def Jq (z : Z4) : Z4 := zmul qJ z

theorem c_negone : checkZ (zmulG negOneP sZ) (negG sZ) = true := by decide +kernel

/-- **`J_q ∘ J_q = −id`** on the eight-dimensional `QStar`-space `Z₄` (from `q² = −1` and left
alternativity). -/
theorem JqJq (z : Z4) : Jq (Jq z) = negZ z := by
  unfold Jq
  rw [altZ_left, qJ_sq]
  apply Z4_ext
  rw [toZ8_zmul, toZ8_neg, toZ8_neg, toZ8_one]
  exact eqZ_of_check (lookup (toL (toZ8 z))) c_negone

/-- `J_q` is `QStar`-linear. -/
theorem Jq_linear (z w : Z4) (c : QStar) : Jq (addZ z w) = addZ (Jq z) (Jq w) ∧ Jq (smulZ c z) = smulZ c (Jq z) :=
  ⟨zmul_add_right qJ z w, zmul_smul_right c qJ z⟩

theorem c_Jq_T : checkZ (zmulG ⟨PE.zero, PE.one, PE.zero, PE.zero, -PE.one, PE.zero, PE.zero, PE.zero⟩ pX1)
    ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, -PE.one⟩ = true := by decide +kernel

theorem toZ8_qJ : toZ8 qJ = ⟨𝟘, 𝟙, 𝟘, 𝟘, -𝟙, -𝟘, -𝟘, 𝟘⟩ := by
  apply z8_ext rfl cx_fT_aa cx_fT_ab cx_fT_ac
  · show -fDa.fn (fT t3a) = -𝟙
    rw [show fDa.fn (fT t3a) = 𝟙 from cl_mkD_a 𝟙 𝟘 𝟘]
  · show -fDa.fn (fT t3b) = -𝟘
    rw [show fDa.fn (fT t3b) = 𝟘 from cl_mkD_b 𝟙 𝟘 𝟘]
  · show -fDa.fn (fT t3c) = -𝟘
    rw [show fDa.fn (fT t3c) = 𝟘 from cl_mkD_c 𝟙 𝟘 𝟘]
  · rfl

/-- **`J_q` does not preserve `T`**: it maps `X₁ = (0, e₁ − e₀, 0, 0)` to `(0, 0, 0, −1) ∈ L*`.
Hence `J_q` is not a complex structure on the transverse space, consistent with
`no_complex_T4`. -/
theorem Jq_not_preserve_T : toZ8 (Jq X1) = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -𝟙⟩ := by
  unfold Jq
  rw [toZ8_zmul, toZ8_qJ, toZ8_X1, neg_zero]
  exact eqZ_of_check (K := QStar) (lookup []) c_Jq_T

/-- **The carriers are distinguished**: the eight-dimensional `Z₄` carries a linear `J` with
`J² = −id` (`J_q`), whereas no linear endomorphism of the three-dimensional transverse carrier
`T₄` squares to `−id` (the unchanged Task 9 theorem `no_complex_T4`). -/
theorem carriers_distinguished :
    (∀ z, Jq (Jq z) = negZ z) ∧
    (∀ J : CV four → CV four, IsLinS J → ¬ ∀ x, InS x → ∀ i, J (J x) i = -x i) :=
  ⟨JqJq, no_complex_T4⟩

/-- **No positivity**: the norm takes the values `1` and `−1`, so it is not positive definite;
the complex structure `J_q` therefore does not come with a Hilbert inner product from `N`. -/
theorem norm_not_positive : ∃ z w : Z4, normZ z = 𝟙 ∧ normZ w = -𝟙 :=
  ⟨_, _, normZ_indefinite.1, normZ_indefinite.2⟩

/-! ## Cancellation helpers -/

theorem self_add_eq {c : QStar} (h : c = c + c) : c = 𝟘 :=
  add_left_cancel (h.symm.trans (add_zero c).symm)

/-- `z = z + z` forces `z = 0`. -/
theorem toZ8_addZ_self {z : Z4} (h : z = addZ z z) : z = zeroZ := by
  have e := congrArg toZ8 h
  rw [toZ8_add] at e
  exact Z4_ext (z8_ext (self_add_eq (congrArg Z8.a e)) (self_add_eq (congrArg Z8.x1 e))
    (self_add_eq (congrArg Z8.x2 e)) (self_add_eq (congrArg Z8.x3 e)) (self_add_eq (congrArg Z8.l1 e))
    (self_add_eq (congrArg Z8.l2 e)) (self_add_eq (congrArg Z8.l3 e)) (self_add_eq (congrArg Z8.d e)))

end Zorn
end LocalStar
end
