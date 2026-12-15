import Rootless_Global.G741LabelledDtNReconstruction
import LocalStar.PolyIdentity
-- CL-74 (claim 93f84dc92ea24f49805d4023a2707fd2): accepted candidate TripodIsospectral.lean, body verbatim; integrated as native module Phase3_0212.TripodIsospectral.

/-!
# CL-74 — Steklov-isospectral Omega tripods with different terminal distances (P92)

Native, on the actual rootless tree `Ω = OmegaNode TreeN.zero` and the actual labelled finite
DtN matrix `omegaFiniteDtNMatrix`:

* `tripodDtN_adjugate`: for three distinct terminals with anchor `x₁` and Green values
  `p = G(x₂,x₂)`, `q = G(x₂,x₃) = G(x₃,x₂)`, `r = G(x₃,x₃)`, every entry of the DtN matrix times
  `Δ = p r - q²` is an explicit polynomial in `p, q, r` (from the existing Green-column inverse
  relation `r190DtN_green_column_action`, symmetry and zero row sums).
* Two actual Omega embeddings around `spine 0`: tripod `A` with arms `1, 4, 4`
  (`spine 1`, `side 0 1 [0,0,0]`, `side 0 2 [0,0,0]`) and tripod `B` with arms `2, 2, 5`
  (`spine 2`, `side 0 1 [0]`, `side 0 2 [0,0,0,0]`); `tripod_terminal_distances` computes the
  terminal distances `5, 5, 8` and `4, 7, 7`, so the distance multisets differ.
* `tripodA_green`, `tripodB_green`: Green values `5, 1, 5` and `4, 2, 7` (`Δ = 24` in both cases).
* `tripodA_dtn_eigen`, `tripodB_dtn_eigen`: native spectral certificates, explicit eigenvectors of
  the actual DtN matrices with eigenvalues `0`, `1/4` (`inv 4`), `1/2` (`inv 2`):
  `A`: `(1,1,1)`, `(0,1,-1)`, `(2,-1,-1)`; `B`: `(1,1,1)`, `(1,1,-2)`, `(1,-1,0)`.
* `tripod_eigenvectors_orthogonal`: both eigenbases are orthogonal, hence bases of the three-point
  space, and the two DtN matrices have the same spectrum `{0, 1/4, 1/2}` (so equal trace,
  principal-minor sum and determinant, and equal positive spectral zeta functions).

The full labelled matrices still differ and recover the labelled hull
(`r197DtN_common_labelled_hull`); only the unlabelled spectrum agrees.  No continuum Steklov or
planar rigidity claim.
-/

namespace LocalStar.Rootless

open CSR CRing TField TOField ListOps LocalStar.PolyId

private def k0 : TreeN := TreeN.zero
private def k1 : TreeN := TreeN.succ k0
private def k2 : TreeN := TreeN.succ k1
private def k3 : TreeN := TreeN.succ k2
private def k4 : TreeN := TreeN.succ k3

/-- Solving a `2 × 2` symmetric linear system by the adjugate. -/
private theorem cl74_solve_ring {K : Type} [CRing K] (p q r a b : K) :
    a * (p * r + -(q * q)) = r * (p * a + q * b) + -(q * (q * a + r * b)) ∧
    b * (p * r + -(q * q)) = p * (q * a + r * b) + -(q * (p * a + q * b)) :=
  ⟨polyCheck_sound (ρ := lookup [p,q,r,a,b])
    (show polyCheck (PE.var k3 * (PE.var k0 * PE.var k2 + -(PE.var k1 * PE.var k1)))
      (PE.var k2 * (PE.var k0 * PE.var k3 + PE.var k1 * PE.var k4) +
        -(PE.var k1 * (PE.var k1 * PE.var k3 + PE.var k2 * PE.var k4))) = true from by decide +kernel),
   polyCheck_sound (ρ := lookup [p,q,r,a,b])
    (show polyCheck (PE.var k4 * (PE.var k0 * PE.var k2 + -(PE.var k1 * PE.var k1)))
      (PE.var k0 * (PE.var k1 * PE.var k3 + PE.var k2 * PE.var k4) +
        -(PE.var k1 * (PE.var k0 * PE.var k3 + PE.var k1 * PE.var k4))) = true from by decide +kernel)⟩

/-- The actual labelled DtN matrix of three Omega terminals with anchor `x₁`. -/
def tripodDtN (x₁ x₂ x₃ : OmegaNode TreeN.zero) (v w : OmegaNode TreeN.zero) : QStar :=
  omegaFiniteDtNMatrix x₁ [x₁, x₂, x₃] (Or.inl rfl) v w

/-- **Adjugate form of the three-terminal DtN matrix.**  With the Green values
`p = G(x₂,x₂)`, `q = G(x₂,x₃) = G(x₃,x₂)`, `r = G(x₃,x₃)` from anchor `x₁` and
`Δ = p r - q²`, every entry of the actual DtN matrix times `Δ` is an explicit polynomial in
`p, q, r`. -/
theorem tripodDtN_adjugate (x₁ x₂ x₃ : OmegaNode TreeN.zero)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (p q r : QStar)
    (hp : omegaGreenUnitColumn x₁ x₂ x₂ = p) (hq : omegaGreenUnitColumn x₁ x₂ x₃ = q)
    (hq' : omegaGreenUnitColumn x₁ x₃ x₂ = q) (hr : omegaGreenUnitColumn x₁ x₃ x₃ = r) :
    let D := tripodDtN x₁ x₂ x₃
    let Δ := p * r + -(q * q)
    D x₂ x₂ * Δ = r ∧ D x₃ x₂ * Δ = -q ∧ D x₂ x₃ * Δ = -q ∧ D x₃ x₃ * Δ = p ∧
    D x₁ x₂ * Δ = -(r + -q) ∧ D x₁ x₃ * Δ = -(p + -q) ∧
    D x₂ x₁ * Δ = -(r + -q) ∧ D x₃ x₁ * Δ = -(p + -q) ∧
    D x₁ x₁ * Δ = (r + -q) + (p + -q) := by
  intro D Δ
  have hL : InL x₁ [x₁, x₂, x₃] := Or.inl rfl
  have hn : NodupL [x₁, x₂, x₃] :=
    ⟨fun h => h.elim (fun e => h12 e) (fun h' => h'.elim (fun e => h13 e) False.elim),
     ⟨fun h => h.elim (fun e => h23 e) False.elim, ⟨False.elim, trivial⟩⟩⟩
  have i2 : InL x₂ [x₁, x₂, x₃] := Or.inr (Or.inl rfl)
  have i3 : InL x₃ [x₁, x₂, x₃] := Or.inr (Or.inr (Or.inl rfl))
  have g0 : ∀ t, omegaGreenUnitColumn x₁ t x₁ = 𝟘 := fun t => r190Green_anchor_zero x₁ t
  -- Green-column equations
  have eq (t w : OmegaNode TreeN.zero) (ht : InL t [x₁, x₂, x₃]) (hat : x₁ ≠ t) (hwa : w ≠ x₁) :
      omegaGreenUnitColumn x₁ t x₂ * D x₂ w + omegaGreenUnitColumn x₁ t x₃ * D x₃ w =
        omegaTerminalImpulse t w := by
    have h := r190DtN_green_column_action x₁ t [x₁, x₂, x₃] hL hn ht hat w hwa
    rw [sumL_cons, sumL_cons, sumL_cons, g0, zero_mul, zero_add] at h
    change omegaGreenUnitColumn x₁ t x₂ * D x₂ w + (omegaGreenUnitColumn x₁ t x₃ * D x₃ w + 𝟘) = _ at h
    rwa [add_zero] at h
  have e22 := eq x₂ x₂ i2 h12 (Ne.symm h12)
  have e32 := eq x₃ x₂ i3 h13 (Ne.symm h12)
  have e23 := eq x₂ x₃ i2 h12 (Ne.symm h13)
  have e33 := eq x₃ x₃ i3 h13 (Ne.symm h13)
  rw [hp, hq, omegaTerminalImpulse_self] at e22
  rw [hq', hr, omegaTerminalImpulse_other _ _ h23] at e32
  rw [hp, hq, omegaTerminalImpulse_other _ _ (Ne.symm h23)] at e23
  rw [hq', hr, omegaTerminalImpulse_self] at e33
  have s2 := cl74_solve_ring p q r (D x₂ x₂) (D x₃ x₂)
  have s3 := cl74_solve_ring p q r (D x₂ x₃) (D x₃ x₃)
  rw [e22, e32] at s2
  rw [e23, e33] at s3
  simp only [mul_zero, mul_one, neg_zero, add_zero, zero_add] at s2 s3
  -- symmetry and zero row sums
  have sym (v w : OmegaNode TreeN.zero) (hv : InL v [x₁, x₂, x₃]) (hw : InL w [x₁, x₂, x₃]) :
      D v w = D w v := omegaFiniteDtNMatrix_symmetric x₁ [x₁, x₂, x₃] hL v w hv hw
  have row (s : OmegaNode TreeN.zero) : D s x₁ + (D s x₂ + D s x₃) = 𝟘 := by
    have h := omegaCurrentValue_terminal_total_zero x₁ [x₁, x₂, x₃] hL hn (omegaTerminalImpulse s)
    rw [sumL_cons, sumL_cons, sumL_cons] at h
    change D s x₁ + (D s x₂ + (D s x₃ + 𝟘)) = 𝟘 at h
    rwa [add_zero] at h
  have solve_first (a b c : QStar) (h : a + (b + c) = 𝟘) : a = -(b + c) := by
    have h2 : a + (b + c) + -(b + c) = 𝟘 + -(b + c) := by rw [h]
    rwa [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  have d21 : D x₂ x₁ = -(D x₂ x₂ + D x₂ x₃) := solve_first _ _ _ (row x₂)
  have d31 : D x₃ x₁ = -(D x₃ x₂ + D x₃ x₃) := solve_first _ _ _ (row x₃)
  have d12 : D x₁ x₂ = D x₂ x₁ := sym _ _ hL i2
  have d13 : D x₁ x₃ = D x₃ x₁ := sym _ _ hL i3
  have d11 : D x₁ x₁ = -(D x₁ x₂ + D x₁ x₃) := solve_first _ _ _ (row x₁)
  have t21 : D x₂ x₁ * Δ = -(r + -q) := by
    rw [d21, neg_mul, right_distrib, s2.1, s3.1]
  have t31 : D x₃ x₁ * Δ = -(p + -q) := by
    rw [d31, neg_mul, right_distrib, s2.2, s3.2, add_comm]
  refine ⟨s2.1, s2.2, s3.1, s3.2, by rw [d12]; exact t21, by rw [d13]; exact t31, t21, t31, ?_⟩
  rw [d11, d12, d13, neg_mul, right_distrib, t21, t31, neg_add, neg_neg, neg_neg]

/-! ## A row of an eigen-equation, checked after scaling by the adjugate determinant -/

private theorem cl74_scale_ring {K : Type} [CRing K] (a b c v1 v2 v3 d : K) :
    (a * v1 + b * v2 + c * v3) * d = (a * d) * v1 + (b * d) * v2 + (c * d) * v3 :=
  polyCheck_sound (ρ := lookup [a,b,c,v1,v2,v3,d])
    (show polyCheck ((PE.var k0 * PE.var k3 + PE.var k1 * PE.var k4 + PE.var k2 * PE.var (TreeN.succ k4)) *
        PE.var (TreeN.succ (TreeN.succ k4)))
      ((PE.var k0 * PE.var (TreeN.succ (TreeN.succ k4))) * PE.var k3 +
        (PE.var k1 * PE.var (TreeN.succ (TreeN.succ k4))) * PE.var k4 +
        (PE.var k2 * PE.var (TreeN.succ (TreeN.succ k4))) * PE.var (TreeN.succ k4)) = true from by decide +kernel)

private theorem cl74_row {D1 D2 D3 v1 v2 v3 μ vu Δ m1 m2 m3 mΔ : QStar} (hΔ : Δ ≠ 𝟘)
    (h1 : D1 * Δ = m1) (h2 : D2 * Δ = m2) (h3 : D3 * Δ = m3) (hμ : μ * Δ = mΔ)
    (hc : m1 * v1 + m2 * v2 + m3 * v3 = mΔ * vu) :
    D1 * v1 + D2 * v2 + D3 * v3 = μ * vu := by
  have h : (D1 * v1 + D2 * v2 + D3 * v3) * Δ = (μ * vu) * Δ := by
    rw [cl74_scale_ring, h1, h2, h3, hc, ← hμ, mul_assoc, mul_assoc, mul_comm Δ vu]
  calc D1 * v1 + D2 * v2 + D3 * v3 = (D1 * v1 + D2 * v2 + D3 * v3) * Δ * inv Δ := by
        rw [mul_assoc, mul_inv_cancel' hΔ, mul_one]
    _ = (μ * vu) * Δ * inv Δ := by rw [h]
    _ = μ * vu := by rw [mul_assoc, mul_inv_cancel' hΔ, mul_one]

/-! ## The two actual Omega tripods -/

private def n4 : TreeN := TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))
private def n5 : TreeN := TreeN.succ n4
private def n6 : TreeN := TreeN.succ n5
private def n7 : TreeN := TreeN.succ n6
private def n8 : TreeN := TreeN.succ n7
private def n12 : TreeN := n6 + n6
private def n24 : TreeN := n12 + n12

private theorem one_ne_zeroN : TreeN.one ≠ TreeN.zero := by decide
private theorem two_ne_zeroN : TreeN.two ≠ TreeN.zero := by decide

/-- Tripod `A`, arms `1, 4, 4` around the spine node `spine 0`. -/
def tripodA₁ : OmegaNode TreeN.zero := OmegaNode.spine TreeZ.oneZ
def tripodA₂ : OmegaNode TreeN.zero :=
  OmegaNode.side TreeZ.zeroZ TreeN.one one_ne_zeroN [TreeN.zero, TreeN.zero, TreeN.zero]
def tripodA₃ : OmegaNode TreeN.zero :=
  OmegaNode.side TreeZ.zeroZ TreeN.two two_ne_zeroN [TreeN.zero, TreeN.zero, TreeN.zero]

/-- Tripod `B`, arms `2, 2, 5` around the spine node `spine 0`. -/
def tripodB₁ : OmegaNode TreeN.zero := OmegaNode.spine (TreeZ.mkZ TreeN.two TreeN.zero)
def tripodB₂ : OmegaNode TreeN.zero :=
  OmegaNode.side TreeZ.zeroZ TreeN.one one_ne_zeroN [TreeN.zero]
def tripodB₃ : OmegaNode TreeN.zero :=
  OmegaNode.side TreeZ.zeroZ TreeN.two two_ne_zeroN [TreeN.zero, TreeN.zero, TreeN.zero, TreeN.zero]

/-- **Terminal distances.**  Tripod `A` has terminal distances `5, 5, 8`, tripod `B` has `4, 7, 7`;
in particular `8` occurs only for `A` and `4` only for `B`. -/
theorem tripod_terminal_distances :
    omegaComputedDistance tripodA₁ tripodA₂ = n5 ∧ omegaComputedDistance tripodA₁ tripodA₃ = n5 ∧
    omegaComputedDistance tripodA₂ tripodA₃ = n8 ∧
    omegaComputedDistance tripodB₁ tripodB₂ = n4 ∧ omegaComputedDistance tripodB₁ tripodB₃ = n7 ∧
    omegaComputedDistance tripodB₂ tripodB₃ = n7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem tripodA_distinct : tripodA₁ ≠ tripodA₂ ∧ tripodA₁ ≠ tripodA₃ ∧ tripodA₂ ≠ tripodA₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)

theorem tripodB_distinct : tripodB₁ ≠ tripodB₂ ∧ tripodB₁ ≠ tripodB₃ ∧ tripodB₂ ≠ tripodB₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)

private def n11 : TreeN := TreeN.succ (TreeN.succ (TreeN.succ n8))

private theorem cl74_inv_cancel (a b : QStar) (ha : a ≠ 𝟘) : inv a * (a * b) = b := by
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel' ha, one_mul]

/-- Green values of tripod A from the anchor `A₁`: `5, 1, 5`. -/
theorem tripodA_green :
    omegaGreenUnitColumn tripodA₁ tripodA₂ tripodA₂ = natCast n5 ∧ omegaGreenUnitColumn tripodA₁ tripodA₂ tripodA₃ = natCast TreeN.one ∧
    omegaGreenUnitColumn tripodA₁ tripodA₃ tripodA₂ = natCast TreeN.one ∧ omegaGreenUnitColumn tripodA₁ tripodA₃ tripodA₃ = natCast n5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [r190Green_common_edge_count]; exact congrArg natCast (by decide))

set_option maxRecDepth 40000 in
/-- **Native spectral certificate for tripod A.**  The actual labelled DtN matrix of the three
terminals has the orthogonal eigenvectors below with eigenvalues `0`, `1/4`, `1/2`. -/
theorem tripodA_dtn_eigen :
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₁ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₁ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₁ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₁ * (𝟘) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₃ * (-𝟙) = inv (natCast n4) * (𝟘) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₁ * (𝟘) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₃ * (-𝟙) = inv (natCast n4) * (𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₁ * (𝟘) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₂ * (𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₃ * (-𝟙) = inv (natCast n4) * (-𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₁ * (natCast TreeN.two) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₂ * (-𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₁ tripodA₃ * (-𝟙) = inv (natCast TreeN.two) * (natCast TreeN.two) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₁ * (natCast TreeN.two) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₂ * (-𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₂ tripodA₃ * (-𝟙) = inv (natCast TreeN.two) * (-𝟙) ∧
    tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₁ * (natCast TreeN.two) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₂ * (-𝟙) + tripodDtN tripodA₁ tripodA₂ tripodA₃ tripodA₃ tripodA₃ * (-𝟙) = inv (natCast TreeN.two) * (-𝟙) := by
  obtain ⟨d12, d13, d23⟩ := tripodA_distinct
  obtain ⟨g1, g2, g3, g4⟩ := tripodA_green
  have adj := tripodDtN_adjugate tripodA₁ tripodA₂ tripodA₃ d12 d13 d23 _ _ _ g1 g2 g3 g4
  have hΔe : (natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one) = natCast (TreeN.succ (n12 + n11)) :=
    @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl
  have hΔ : (natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one) ≠ 𝟘 := by
    rw [hΔe]; exact natCast_succ_ne_zero _
  have hμ0 : (𝟘 : QStar) * ((natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one)) = 𝟘 := zero_mul _
  have hμ1 : inv (natCast n4 : QStar) * ((natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one)) = natCast n6 := by
    rw [show (natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one) = natCast n4 * natCast n6 from
      @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl]
    exact cl74_inv_cancel _ _ (natCast_succ_ne_zero _)
  have hμ2 : inv (natCast TreeN.two : QStar) * ((natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one)) = natCast n12 := by
    rw [show (natCast n5 : QStar) * natCast n5 + -(natCast TreeN.one * natCast TreeN.one) = natCast TreeN.two * natCast n12 from
      @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl]
    exact cl74_inv_cancel _ _ (natCast_succ_ne_zero _)
  exact ⟨cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl)⟩

/-- Green values of tripod B from the anchor `B₁`: `4, 2, 7`. -/
theorem tripodB_green :
    omegaGreenUnitColumn tripodB₁ tripodB₂ tripodB₂ = natCast n4 ∧ omegaGreenUnitColumn tripodB₁ tripodB₂ tripodB₃ = natCast TreeN.two ∧
    omegaGreenUnitColumn tripodB₁ tripodB₃ tripodB₂ = natCast TreeN.two ∧ omegaGreenUnitColumn tripodB₁ tripodB₃ tripodB₃ = natCast n7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [r190Green_common_edge_count]; exact congrArg natCast (by decide))

set_option maxRecDepth 40000 in
/-- **Native spectral certificate for tripod B.**  The actual labelled DtN matrix of the three
terminals has the orthogonal eigenvectors below with eigenvalues `0`, `1/4`, `1/2`. -/
theorem tripodB_dtn_eigen :
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₃ * (𝟙) = 𝟘 * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₃ * (-(natCast TreeN.two)) = inv (natCast n4) * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₃ * (-(natCast TreeN.two)) = inv (natCast n4) * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₂ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₃ * (-(natCast TreeN.two)) = inv (natCast n4) * (-(natCast TreeN.two)) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₂ * (-𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₁ tripodB₃ * (𝟘) = inv (natCast TreeN.two) * (𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₂ * (-𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₂ tripodB₃ * (𝟘) = inv (natCast TreeN.two) * (-𝟙) ∧
    tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₁ * (𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₂ * (-𝟙) + tripodDtN tripodB₁ tripodB₂ tripodB₃ tripodB₃ tripodB₃ * (𝟘) = inv (natCast TreeN.two) * (𝟘) := by
  obtain ⟨d12, d13, d23⟩ := tripodB_distinct
  obtain ⟨g1, g2, g3, g4⟩ := tripodB_green
  have adj := tripodDtN_adjugate tripodB₁ tripodB₂ tripodB₃ d12 d13 d23 _ _ _ g1 g2 g3 g4
  have hΔe : (natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two) = natCast (TreeN.succ (n12 + n11)) :=
    @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl
  have hΔ : (natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two) ≠ 𝟘 := by
    rw [hΔe]; exact natCast_succ_ne_zero _
  have hμ0 : (𝟘 : QStar) * ((natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two)) = 𝟘 := zero_mul _
  have hμ1 : inv (natCast n4 : QStar) * ((natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two)) = natCast n6 := by
    rw [show (natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two) = natCast n4 * natCast n6 from
      @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl]
    exact cl74_inv_cancel _ _ (natCast_succ_ne_zero _)
  have hμ2 : inv (natCast TreeN.two : QStar) * ((natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two)) = natCast n12 := by
    rw [show (natCast n4 : QStar) * natCast n7 + -(natCast TreeN.two * natCast TreeN.two) = natCast TreeN.two * natCast n12 from
      @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl]
    exact cl74_inv_cancel _ _ (natCast_succ_ne_zero _)
  exact ⟨cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ0 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ1 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.2 adj.2.2.2.2.1 adj.2.2.2.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.1 adj.1 adj.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl), cl74_row hΔ adj.2.2.2.2.2.2.2.1 adj.2.1 adj.2.2.2.1 hμ2 (@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl)⟩

/-- The two eigenbases are orthogonal for the standard pairing on the three terminals. -/
theorem tripod_eigenvectors_orthogonal :
    ((𝟙 : QStar) * 𝟘 + 𝟙 * 𝟙 + 𝟙 * -𝟙 = 𝟘) ∧ ((𝟙 : QStar) * natCast TreeN.two + 𝟙 * -𝟙 + 𝟙 * -𝟙 = 𝟘) ∧
    ((𝟘 : QStar) * natCast TreeN.two + 𝟙 * -𝟙 + -𝟙 * -𝟙 = 𝟘) ∧
    ((𝟙 : QStar) * 𝟙 + 𝟙 * 𝟙 + 𝟙 * -(natCast TreeN.two) = 𝟘) ∧ ((𝟙 : QStar) * 𝟙 + 𝟙 * -𝟙 + 𝟙 * 𝟘 = 𝟘) ∧
    ((𝟙 : QStar) * 𝟙 + 𝟙 * -𝟙 + -(natCast TreeN.two) * 𝟘 = 𝟘) :=
  ⟨@of_decide_eq_true _ (LocalStar.decEqK _ _) rfl, @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl,
   @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl, @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl,
   @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl, @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl⟩

end LocalStar.Rootless
