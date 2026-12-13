import Kinematics.CompatibilityImports
import Kinematics.Task9Freeze

/-!
# Task 9, Part C : the purely real spin factor `𝒮 = ℝ ⊕ ℝ³`

This file defines the real rank-three spin factor **without any reference to `ℂ`, to
Hermitian matrices, to determinants or to Lorentz geometry**:

* carrier `Task9.Spin := ℝ × (Fin 3 → ℝ)`;
* Euclidean inner product `sip u v = u₀v₀ + u₁v₁ + u₂v₂`;
* Jordan product `(a,u) ∘ (b,v) = (ab + ⟪u,v⟫, a•v + b•u)`;
* unit `1 = (1,0)`.

**C1** proves that this is a real unital (commutative, power-associative) Jordan algebra.

**C2** constructs the real-linear map `(T,(X,Y,Z)) ↦ [[T+Z, X-iY],[X+iY, T-Z]]` and proves
that it is an isomorphism of real Jordan algebras onto the Task-8 carrier
`Herm₂(ℂ)` with `H ∘ K = ½(HK+KH)`.

**C3** defines `tr_𝒮`, `N_𝒮`, `B_𝒮`, `𝒞_𝒮` intrinsically on `𝒮` and proves that the
equivalence transports them to `tr_J`, `N_intr`, `B_intr`, `𝒞_J`.

**Audit note.** Every definition in the section "the real spin factor" mentions only `ℝ`,
`Fin 3`, addition and multiplication of reals.  The complex carrier appears for the first
time in the section "comparison with the Task-8 carrier", and only inside *theorems*
comparing the two.
-/

noncomputable section

open Matrix Herm2

namespace Task9

/-! ## The real spin factor (no `ℂ`, no matrices, no Lorentz data) -/

/-- The real spin factor carrier `𝒮 = ℝ ⊕ ℝ³`. -/
abbrev Spin : Type := ℝ × (Fin 3 → ℝ)

/-- The standard Euclidean inner product on `V = ℝ³`. -/
def sip (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem sip_comm (u v : Fin 3 → ℝ) : sip u v = sip v u := by unfold sip; ring

theorem sip_add_left (u v w : Fin 3 → ℝ) : sip (u + v) w = sip u w + sip v w := by
  unfold sip; simp [Pi.add_apply]; ring

theorem sip_smul_left (r : ℝ) (u v : Fin 3 → ℝ) : sip (r • u) v = r * sip u v := by
  unfold sip; simp [Pi.smul_apply]; ring

theorem sip_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ sip u u := by
  unfold sip; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem sip_self_eq_zero {u : Fin 3 → ℝ} (h : sip u u = 0) : u = 0 := by
  simp only [sip] at h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  funext i
  fin_cases i <;> simpa using by first | exact h0 | exact h1 | exact h2

/-- **C1 (definition).**  The spin-factor Jordan product. -/
def sJ (x y : Spin) : Spin :=
  (x.1 * y.1 + sip x.2 y.2, x.1 • y.2 + y.1 • x.2)

/-- The spin-factor unit. -/
def sOne : Spin := (1, 0)

@[simp] theorem sJ_fst (x y : Spin) : (sJ x y).1 = x.1 * y.1 + sip x.2 y.2 := rfl
@[simp] theorem sJ_snd (x y : Spin) : (sJ x y).2 = x.1 • y.2 + y.1 • x.2 := rfl

/-- **C1.1 (commutativity).** -/
theorem sJ_comm (x y : Spin) : sJ x y = sJ y x := by
  apply Prod.ext
  · show x.1 * y.1 + sip x.2 y.2 = y.1 * x.1 + sip y.2 x.2
    rw [sip_comm]; ring
  · show x.1 • y.2 + y.1 • x.2 = y.1 • x.2 + x.1 • y.2
    abel

/-- **C1.2 (unit).** -/
@[simp] theorem sJ_one_left (x : Spin) : sJ sOne x = x := by
  apply Prod.ext
  · show 1 * x.1 + sip 0 x.2 = x.1
    unfold sip; simp
  · show (1 : ℝ) • x.2 + x.1 • (0 : Fin 3 → ℝ) = x.2
    simp

@[simp] theorem sJ_one_right (x : Spin) : sJ x sOne = x := by
  rw [sJ_comm, sJ_one_left]

/-- **C1.3 (bilinearity, left).** -/
theorem sJ_add_left (x y z : Spin) : sJ (x + y) z = sJ x z + sJ y z := by
  apply Prod.ext
  · show (x.1 + y.1) * z.1 + sip (x.2 + y.2) z.2
      = (x.1 * z.1 + sip x.2 z.2) + (y.1 * z.1 + sip y.2 z.2)
    rw [sip_add_left]; ring
  · show (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2)
      = (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
    rw [add_smul, smul_add]; abel

theorem sJ_smul_left (r : ℝ) (x y : Spin) : sJ (r • x) y = r • sJ x y := by
  apply Prod.ext
  · show (r * x.1) * y.1 + sip (r • x.2) y.2 = r * (x.1 * y.1 + sip x.2 y.2)
    rw [sip_smul_left]; ring
  · show (r * x.1) • y.2 + y.1 • (r • x.2) = r • (x.1 • y.2 + y.1 • x.2)
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **C1 (Jordan identity).**  `(x ∘ y) ∘ (x ∘ x) = x ∘ (y ∘ (x ∘ x))`. -/
theorem sJ_jordan (x y : Spin) : sJ (sJ x y) (sJ x x) = sJ x (sJ y (sJ x x)) := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  apply Prod.ext
  · show (a * b + sip u v) * (a * a + sip u u) + sip (a • v + b • u) (a • u + a • u)
      = a * (b * (a * a + sip u u) + sip v (a • u + a • u))
        + sip u (b • (a • u + a • u) + (a * a + sip u u) • v)
    simp only [sip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · show (a * b + sip u v) • (a • u + a • u) + (a * a + sip u u) • (a • v + b • u)
      = a • (b • (a • u + a • u) + (a * a + sip u u) • v)
        + (b * (a * a + sip u u) + sip v (a • u + a • u)) • u
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sip, Pi.add_apply]
    ring

/-! ## C3 (intrinsic structures on the spin factor) -/

/-- **C3.** The spin-factor trace. -/
def strS (x : Spin) : ℝ := 2 * x.1

/-- **C3.** The spin-factor quadratic norm. -/
def NS (x : Spin) : ℝ := x.1 ^ 2 - sip x.2 x.2

/-- **C3.** The polarization of `N_𝒮`. -/
def BS (x y : Spin) : ℝ := (NS (x + y) - NS x - NS y) / 2

theorem BS_eq (x y : Spin) : BS x y = x.1 * y.1 - sip x.2 y.2 := by
  unfold BS NS sip
  show ((x.1 + y.1) ^ 2 - ((x.2 + y.2) 0 * (x.2 + y.2) 0 + (x.2 + y.2) 1 * (x.2 + y.2) 1
      + (x.2 + y.2) 2 * (x.2 + y.2) 2)
    - (x.1 ^ 2 - (x.2 0 * x.2 0 + x.2 1 * x.2 1 + x.2 2 * x.2 2))
    - (y.1 ^ 2 - (y.2 0 * y.2 0 + y.2 1 * y.2 1 + y.2 2 * y.2 2))) / 2 = _
  simp only [Pi.add_apply]
  ring

/-- **C3.** The intrinsic square cone of the spin factor. -/
def ConeS : Set Spin := {x : Spin | ∃ y : Spin, x = sJ y y}

/-- The Cayley–Hamilton identity on the spin factor, in intrinsic form. -/
theorem sJ_cayleyHamilton (x : Spin) :
    sJ x x - strS x • x + NS x • sOne = 0 := by
  apply Prod.ext
  · show (x.1 * x.1 + sip x.2 x.2) - (2 * x.1) * x.1 + (x.1 ^ 2 - sip x.2 x.2) * 1 = 0
    ring
  · show (x.1 • x.2 + x.1 • x.2) - (2 * x.1) • x.2 + (x.1 ^ 2 - sip x.2 x.2) • (0 : Fin 3 → ℝ)
      = 0
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

/-! ## C2 : the explicit Jordan equivalence with the Task-8 carrier

From here on the complex Hermitian carrier of Tasks 4–8 appears, **only** for comparison.
-/

/-- The coordinate equivalence `𝒮 ≃ ℝ⁴` (purely real). -/
def spinToVec : Spin ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x.1, x.2 0, x.2 1, x.2 2]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' r x := by funext i; fin_cases i <;> simp
  invFun v := (v 0, ![v 1, v 2, v 3])
  left_inv x := by
    apply Prod.ext
    · simp
    · funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> rfl

@[simp] theorem spinToVec_apply (x : Spin) :
    spinToVec x = ![x.1, x.2 0, x.2 1, x.2 2] := rfl

/-- The real-linear map `(T,(X,Y,Z)) ↦ [[T+Z, X-iY],[X+iY, T-Z]]`. -/
def toHerm : Spin ≃ₗ[ℝ] Herm := spinToVec.trans hermCoordEquiv

@[simp] theorem toHerm_apply (x : Spin) :
    toHerm x = hermCoordEquiv ![x.1, x.2 0, x.2 1, x.2 2] := rfl

/-- **C2 (main).** `toHerm` is a homomorphism of Jordan algebras. -/
theorem toHerm_sJ (x y : Spin) : toHerm (sJ x y) = Task7.jH (toHerm x) (toHerm y) := by
  apply Subtype.ext
  show hMat _ _ _ _ = Carrier.jordan (hMat _ _ _ _) (hMat _ _ _ _)
  rw [Task7.hMat_jordan]
  congr 1 <;>
    simp [spinToVec, sJ, sip] <;> ring

/-- **C2.** `toHerm` sends the spin-factor unit to the carrier unit. -/
@[simp] theorem toHerm_one : toHerm sOne = Carrier.oneH := by
  rw [toHerm_apply]
  rw [show (![(sOne : Spin).1, (sOne : Spin).2 0, (sOne : Spin).2 1, (sOne : Spin).2 2]
      : Fin 4 → ℝ) = ![1, 0, 0, 0] from ?_]
  · exact (Task8.oneH_eq_coords).symm
  · funext i
    fin_cases i <;> simp [sOne]

/-- **C2 (packaged).** `𝒮 ≅ Herm₂(ℂ)` as real unital Jordan algebras. -/
theorem spin_jordan_equiv_herm :
    ∃ E : Spin ≃ₗ[ℝ] Herm,
      (∀ x y, E (sJ x y) = Task7.jH (E x) (E y)) ∧ E sOne = Carrier.oneH :=
  ⟨toHerm, toHerm_sJ, toHerm_one⟩

/-! ## C3 (transport of the intrinsic structures) -/

/-- **C3.** `tr_𝒮 ↔ tr_J`. -/
theorem toHerm_trJ (x : Spin) : Task8.trJ (toHerm x) = strS x := by
  rw [toHerm_apply, Task8.trJ_hermCoordEquiv]
  simp [strS]

/-- **C3.** `N_𝒮 ↔ N_intr`. -/
theorem toHerm_Nintr (x : Spin) : Task8.Nintr (toHerm x) = NS x := by
  rw [toHerm_apply, Task8.Nintr_hermCoordEquiv]
  simp [Qform, NS, sip]
  ring

/-- **C3.** `B_𝒮 ↔ B_intr`. -/
theorem toHerm_Bintr (x y : Spin) : Task8.Bintr (toHerm x) (toHerm y) = BS x y := by
  rw [Task8.Bintr, BS, ← map_add, toHerm_Nintr, toHerm_Nintr, toHerm_Nintr]

/-- **C3.** `𝒞_𝒮 ↔ 𝒞_J`. -/
theorem toHerm_coneS (x : Spin) : x ∈ ConeS ↔ toHerm x ∈ Task8.ConeJ := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨toHerm y, toHerm_sJ y y⟩
  · rintro ⟨X, hX⟩
    refine ⟨toHerm.symm X, ?_⟩
    apply toHerm.injective
    rw [toHerm_sJ, toHerm.apply_symm_apply, hX]

/-- **C3 (cone image).** -/
theorem coneS_image : toHerm '' ConeS = Task8.ConeJ := by
  ext H
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (toHerm_coneS x).1 hx
  · intro hH
    exact ⟨toHerm.symm H, by
      rw [toHerm_coneS, toHerm.apply_symm_apply]; exact hH, toHerm.apply_symm_apply H⟩

/-- **C4.**  Complex scalars are not required to define the Lorentz Jordan carrier: the
carrier, its trace, its quadratic norm, its polarized (Minkowski) form and its positive
cone are all definable on the purely real spin factor `ℝ ⊕ ℝ³`, and the comparison map is
an isomorphism of all four structures with the Task-8 objects. -/
theorem complex_scalars_not_needed_for_carrier :
    ∃ E : Spin ≃ₗ[ℝ] Herm,
      (∀ x y, E (sJ x y) = Task7.jH (E x) (E y)) ∧
      E sOne = Carrier.oneH ∧
      (∀ x, Task8.trJ (E x) = strS x) ∧
      (∀ x, Task8.Nintr (E x) = NS x) ∧
      (∀ x y, Task8.Bintr (E x) (E y) = BS x y) ∧
      (∀ x, x ∈ ConeS ↔ E x ∈ Task8.ConeJ) :=
  ⟨toHerm, toHerm_sJ, toHerm_one, toHerm_trJ, toHerm_Nintr, toHerm_Bintr, toHerm_coneS⟩

/-! ## Part D : the Jordan centroid of the spin factor -/

/-- **D (definition).** The centroid of the real Jordan algebra `𝒮`. -/
def IsCentroid (T : Spin →ₗ[ℝ] Spin) : Prop :=
  ∀ x y : Spin, T (sJ x y) = sJ (T x) y ∧ T (sJ x y) = sJ x (T y)

/-- Basis vectors of `V = ℝ³`, used for the centroid computation. -/
def evec (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then 1 else 0

theorem sip_evec (i j : Fin 3) : sip (evec i) (evec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sip, evec]

/-- **D1.** The centroid of the real spin factor consists exactly of the real multiples of
the identity. -/
theorem centroid_eq_scalars (T : Spin →ₗ[ℝ] Spin) (hT : IsCentroid T) :
    ∃ c : ℝ, ∀ x : Spin, T x = c • x := by
  -- `T x = T 1 ∘ x` for all `x`
  have hTx : ∀ x : Spin, T x = sJ (T sOne) x := by
    intro x
    have h := (hT x sOne).2
    rw [sJ_one_right] at h
    rw [h, sJ_comm]
  set c : Spin := T sOne with hc
  -- the vector part of `c` must vanish
  have hvec : ∀ v w : Fin 3 → ℝ,
      sip v w • c.2 = sip c.2 v • w := by
    intro v w
    have h := (hT ((0 : ℝ), v) ((0 : ℝ), w)).1
    rw [hTx, hTx] at h
    have h2 := congrArg Prod.snd h
    simp only [sJ_snd, sJ_fst] at h2
    -- left side: c ∘ (v∘w) has vector part (sip v w) • c.2
    -- right side: (c ∘ v) ∘ w has vector part (sip c.2 v) • w
    simpa using h2
  have hc2 : c.2 = 0 := by
    have h0 := hvec (evec 0) (evec 0)
    have h1 := hvec (evec 1) (evec 1)
    norm_num [sip_evec] at h0 h1
    have hz1 : c.2 1 = 0 := by simpa [evec] using congrFun h0 1
    have hz2 : c.2 2 = 0 := by simpa [evec] using congrFun h0 2
    have hz0 : c.2 0 = 0 := by simpa [evec] using congrFun h1 0
    funext i
    fin_cases i <;> simp [hz0, hz1, hz2]
  refine ⟨c.1, fun x => ?_⟩
  rw [hTx]
  apply Prod.ext
  · show c.1 * x.1 + sip c.2 x.2 = c.1 * x.1
    rw [hc2]
    simp [sip]
  · show c.1 • x.2 + x.1 • c.2 = c.1 • x.2
    rw [hc2]
    simp

/-- **D2.**  There is no complex structure in the centroid: no centroid element squares to
`-id`.  Hence the real Jordan Lorentz carrier contains no internal central complex scalar
operator. -/
theorem no_complex_structure_in_centroid (T : Spin →ₗ[ℝ] Spin) (hT : IsCentroid T) :
    T ∘ₗ T ≠ -LinearMap.id := by
  intro hsq
  obtain ⟨c, hc⟩ := centroid_eq_scalars T hT
  have h := congrArg (fun (S : Spin →ₗ[ℝ] Spin) => S sOne) hsq
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h
  rw [hc (T sOne), hc sOne] at h
  have h1 : (c * c) * (sOne : Spin).1 = -(sOne : Spin).1 := by
    have := congrArg Prod.fst h
    simpa [smul_smul] using this
  simp only [sOne, mul_one] at h1
  nlinarith [sq_nonneg c]

end Task9
