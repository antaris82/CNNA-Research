import ConsolidatedR85.HaarEnergyNorm
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G558HaarCompletionCommutator
import Rootless_Global.G637HaarRotationCoordinates
import Rootless_Global.G598HaarHalfAnglePlane


open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless

/-- Abstand auf dem global benannten Haar-Träger, keine zusätzliche Vollständigkeit. -/
def r86C_haarDist (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  r85D_energyNorm p (omegaHaarCompletion_difference p A B)

theorem r86C_haarDist_nonneg (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    (𝟘 : TreeR QStar) ≤ r86C_haarDist p A B :=
  r85D_energyNorm_nonneg p _

theorem r86C_haarDist_square (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r86C_haarDist p A B * r86C_haarDist p A B = r73HaarSqDist p A B := by
  exact r85D_energyNorm_square p (omegaHaarCompletion_difference p A B)

theorem r86C_haarDist_zero_iff (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r86C_haarDist p A B = 𝟘 ↔ A = B := by
  exact (r85D_energyNorm_zero_iff p (omegaHaarCompletion_difference p A B)).trans
    (omegaHaarCompletion_difference_zero_iff p A B)

end Rootless
end LocalStar

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless

/-- Bereits vorhandene komplexe Paaralgebra r173RotationCoord, kein neuer Zahlträger. -/
def r86D_complexModulus (z : r173RotationCoord) : TreeR QStar :=
  r84C_sqrtR (r173RotationNorm z)

theorem r86D_complexModulus_nonneg (z : r173RotationCoord) :
    (𝟘 : TreeR QStar) ≤ r86D_complexModulus z :=
  r84C_sqrtR_nonneg _

theorem r86D_complexModulus_square (z : r173RotationCoord) :
    r86D_complexModulus z * r86D_complexModulus z = r173RotationNorm z := by
  apply r84C_sqrtR_square
  unfold r173RotationNorm
  exact TreeR.add_le_add (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)

/-- Vorzeichenfreie obere Zweigformel. Ihre volle Quadrataussage ist noch Beweispflicht. -/
def r86D_upperCandidate (z : r173RotationCoord) : r173RotationCoord :=
  let h : TreeR QStar := TreeR.ofQ (eps (K := QStar) TreeN.one)
  let m := r86D_complexModulus z
  (r84C_sqrtR ((m + z.1) * h), r84C_sqrtR ((m + -z.1) * h))

theorem r86D_upperCandidate_re_nonneg (z : r173RotationCoord) :
    (𝟘 : TreeR QStar) ≤ (r86D_upperCandidate z).1 :=
  r84C_sqrtR_nonneg _

theorem r86D_upperCandidate_im_nonneg (z : r173RotationCoord) :
    (𝟘 : TreeR QStar) ≤ (r86D_upperCandidate z).2 :=
  r84C_sqrtR_nonneg _


/-! ## R87C – Metrik und komplexe Hauptwurzel (Claude)

Teil A: `r86C_haarDist` ist eine Metrik (Symmetrie, Dreiecksungleichung) auf dem
**globalen benannten** Haar-Träger G546. Teil B: auf dem vorhandenen Paarträger
`r173RotationCoord` (G637, `TreeR × TreeR`, keine Haar-Ebene) gilt für die vorzeichenfreie
obere Formel `S(z)² = (a, |b|)`; daraus Wurzel von `z` für `b ≥ 0`, konjugierte Formel für `b ≤ 0`.
Keine Übertragung auf J-Moden in dieser Datei. -/

section R87Identities
open PolyId
def r87C_X0 : PE := PE.var TreeN.zero
def r87C_X1 : PE := PE.var (TreeN.succ TreeN.zero)
def r87C_X2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
theorem r87C_cNegSub : polyCheck (-(r87C_X0 + -r87C_X1)) (r87C_X1 + -r87C_X0) = true := by decide +kernel
theorem r87C_cChain : polyCheck (r87C_X0 + -r87C_X2) ((r87C_X0 + -r87C_X1) + (r87C_X1 + -r87C_X2)) = true := by
  decide +kernel
theorem r87C_cRe : polyCheck ((r87C_X0 + r87C_X1) * r87C_X2 + -((r87C_X0 + -r87C_X1) * r87C_X2))
    (r87C_X1 * (r87C_X2 + r87C_X2)) = true := by decide +kernel
theorem r87C_cIm : polyCheck ((r87C_X0 * r87C_X1 + r87C_X0 * r87C_X1) * (r87C_X0 * r87C_X1 + r87C_X0 * r87C_X1))
    ((r87C_X0 * r87C_X0 + r87C_X0 * r87C_X0) * (r87C_X1 * r87C_X1 + r87C_X1 * r87C_X1)) = true := by decide +kernel
theorem r87C_cDiff : polyCheck ((r87C_X0 + r87C_X1) * (r87C_X0 + -r87C_X1)) (r87C_X0 * r87C_X0 + -(r87C_X1 * r87C_X1)) = true := by
  decide +kernel
theorem r87C_cCancel : polyCheck ((r87C_X0 * r87C_X0 + r87C_X1 * r87C_X1) + -(r87C_X0 * r87C_X0)) (r87C_X1 * r87C_X1) = true := by
  decide +kernel
theorem r87C_cConjRe : polyCheck (r87C_X0 * r87C_X0 + -((-r87C_X1) * (-r87C_X1))) (r87C_X0 * r87C_X0 + -(r87C_X1 * r87C_X1)) = true := by
  decide +kernel
theorem r87C_cConjIm : polyCheck ((-r87C_X1) * r87C_X0 + r87C_X0 * (-r87C_X1)) (-(r87C_X0 * r87C_X1 + r87C_X0 * r87C_X1)) = true := by
  decide +kernel
theorem r87C_cImComm : polyCheck (r87C_X1 * r87C_X0 + r87C_X0 * r87C_X1) (r87C_X0 * r87C_X1 + r87C_X0 * r87C_X1) = true := by
  decide +kernel

theorem r87C_idNegSub {K : Type} [CRing K] (x y : K) : -(x + -y) = y + -x := polyCheck_sound (lookup [x, y]) r87C_cNegSub
theorem r87C_idChain {K : Type} [CRing K] (x y z : K) : x + -z = (x + -y) + (y + -z) := polyCheck_sound (lookup [x, y, z]) r87C_cChain
theorem r87C_idRe {K : Type} [CRing K] (m a h : K) : (m + a) * h + -((m + -a) * h) = a * (h + h) :=
  polyCheck_sound (lookup [m, a, h]) r87C_cRe
theorem r87C_idIm {K : Type} [CRing K] (u v : K) :
    (u * v + u * v) * (u * v + u * v) = (u * u + u * u) * (v * v + v * v) := polyCheck_sound (lookup [u, v]) r87C_cIm
theorem r87C_idDiff {K : Type} [CRing K] (m a : K) : (m + a) * (m + -a) = m * m + -(a * a) := polyCheck_sound (lookup [m, a]) r87C_cDiff
theorem r87C_idCancel {K : Type} [CRing K] (a b : K) : (a * a + b * b) + -(a * a) = b * b := polyCheck_sound (lookup [a, b]) r87C_cCancel
theorem r87C_idConjRe {K : Type} [CRing K] (u v : K) : u * u + -((-v) * (-v)) = u * u + -(v * v) := polyCheck_sound (lookup [u, v]) r87C_cConjRe
theorem r87C_idConjIm {K : Type} [CRing K] (u v : K) : (-v) * u + u * (-v) = -(u * v + u * v) := polyCheck_sound (lookup [u, v]) r87C_cConjIm
theorem r87C_idImComm {K : Type} [CRing K] (u v : K) : v * u + u * v = u * v + u * v := polyCheck_sound (lookup [u, v]) r87C_cImComm
end R87Identities

/-! ### Teil A: Metrik auf dem globalen benannten Haar-Träger -/

theorem r87C_ext_pinned (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ v, (omegaHaarNamedEnergyCompletion_pinned p A).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p B).potential v) : A = B := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  exact h

theorem r87C_difference_swap (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p B A = omegaHaarCompletion_neg p (omegaHaarCompletion_difference p A B) := by
  apply r87C_ext_pinned
  intro v
  have h1 : (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p B A)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p B).potential v + -(omegaHaarNamedEnergyCompletion_pinned p A).potential v :=
    congrFun (omegaHaarCompletion_difference_pinned p B A) v
  have h2 : (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p B).potential v :=
    congrFun (omegaHaarCompletion_difference_pinned p A B) v
  rw [h1, omegaHaarCompletion_neg_pinned]
  change _ = -(omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential v
  rw [h2, r87C_idNegSub]

theorem r87C_energy_neg (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_neg p A) = omegaHaarCompletion_energy p A := by
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_neg_left, omegaHaarCompletion_pair_neg_right, neg_neg]

/-- **Symmetrie** des Haar-Abstands. -/
theorem r87C_haarDist_comm (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    r86C_haarDist p A B = r86C_haarDist p B A := by
  unfold r86C_haarDist r85D_energyNorm
  rw [r87C_difference_swap p A B, r87C_energy_neg]

theorem r87C_difference_chain (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p A C =
      omegaHaarCompletion_add p (omegaHaarCompletion_difference p A B) (omegaHaarCompletion_difference p B C) := by
  apply r87C_ext_pinned
  intro v
  have h1 : (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A C)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p C).potential v :=
    congrFun (omegaHaarCompletion_difference_pinned p A C) v
  have h2 : (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p B).potential v :=
    congrFun (omegaHaarCompletion_difference_pinned p A B) v
  have h3 : (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p B C)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p B).potential v + -(omegaHaarNamedEnergyCompletion_pinned p C).potential v :=
    congrFun (omegaHaarCompletion_difference_pinned p B C) v
  rw [h1, omegaHaarCompletion_add_pinned]
  change _ = (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential v +
    (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p B C)).potential v
  rw [h2, h3]
  exact r87C_idChain _ _ _

/-- **Dreiecksungleichung** des Haar-Abstands. -/
theorem r87C_haarDist_triangle (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    r86C_haarDist p A C ≤ r86C_haarDist p A B + r86C_haarDist p B C := by
  unfold r86C_haarDist
  rw [r87C_difference_chain p A B C]
  exact r85D_energyNorm_triangle p _ _

/-! ### Teil B: komplexe Hauptwurzel auf dem Paarträger `r173RotationCoord` -/

theorem r87C_half_add : TreeR.ofQ (eps (K := QStar) TreeN.one) + TreeR.ofQ (eps (K := QStar) TreeN.one) = 𝟙 := by
  rw [← TreeR.ofQ_add]
  have h : eps (K := QStar) TreeN.one + eps TreeN.one = eps TreeN.zero := eps_succ_add TreeN.zero
  rw [h, eps_zero]
  rfl

theorem r87C_half_nonneg : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) TreeN.one) :=
  TreeR.ofQ_le_ofQ (le_of_lt (eps_pos _))

theorem r87C_nonneg_of_neg_le {x y : TreeR QStar} (h : -x ≤ y) : (𝟘 : TreeR QStar) ≤ y + x := by
  rw [TreeR.le_def, neg_zero, add_zero]
  rw [TreeR.le_def, neg_neg] at h
  exact h

theorem r87C_nonneg_of_le {x y : TreeR QStar} (h : x ≤ y) : (𝟘 : TreeR QStar) ≤ y + -x := by
  rw [TreeR.le_def, neg_zero, add_zero]
  rw [TreeR.le_def] at h
  exact h

/-- `|a| ≤ |z|`. -/
theorem r87C_absRe_le_modulus (z : r173RotationCoord) : SComplex.absR z.1 ≤ r86D_complexModulus z := by
  apply r67C_le_of_sq_le _ _ (r86D_complexModulus_nonneg z)
  rw [r85D_absR_square, r86D_complexModulus_square]
  unfold r173RotationNorm
  have := TreeR.add_le_add (TreeR.le_refl (z.1 * z.1)) (omegaReal_square_nonneg z.2)
  rw [add_zero] at this
  exact this

theorem r87C_plus_nonneg (z : r173RotationCoord) : (𝟘 : TreeR QStar) ≤ r86D_complexModulus z + z.1 :=
  r87C_nonneg_of_neg_le (TreeR.le_trans (SComplex.neg_le_absR z.1) (r87C_absRe_le_modulus z))

theorem r87C_minus_nonneg (z : r173RotationCoord) : (𝟘 : TreeR QStar) ≤ r86D_complexModulus z + -z.1 :=
  r87C_nonneg_of_le (TreeR.le_trans (SComplex.le_absR z.1) (r87C_absRe_le_modulus z))

/-- **Hauptsatz Teil B**: `S(z)² = (a, |b|)` für jedes `z`, ohne Vorzeichenentscheidung. -/
theorem r87C_upper_square (z : r173RotationCoord) :
    r173RotationMul (r86D_upperCandidate z) (r86D_upperCandidate z) = (z.1, SComplex.absR z.2) := by
  let h := TreeR.ofQ (eps (K := QStar) TreeN.one)
  let m := r86D_complexModulus z
  let U := (m + z.1) * h
  let V := (m + -z.1) * h
  have hU : (𝟘 : TreeR QStar) ≤ U := r84C_mul_nonneg (r87C_plus_nonneg z) r87C_half_nonneg
  have hV : (𝟘 : TreeR QStar) ≤ V := r84C_mul_nonneg (r87C_minus_nonneg z) r87C_half_nonneg
  have huu : r84C_sqrtR U * r84C_sqrtR U = U := r84C_sqrtR_square U hU
  have hvv : r84C_sqrtR V * r84C_sqrtR V = V := r84C_sqrtR_square V hV
  change (r84C_sqrtR U * r84C_sqrtR U + -(r84C_sqrtR V * r84C_sqrtR V),
      r84C_sqrtR V * r84C_sqrtR U + r84C_sqrtR U * r84C_sqrtR V) = (z.1, SComplex.absR z.2)
  apply Prod.ext
  · change r84C_sqrtR U * r84C_sqrtR U + -(r84C_sqrtR V * r84C_sqrtR V) = z.1
    rw [huu, hvv, r87C_idRe, r87C_half_add, mul_one]
  · change r84C_sqrtR V * r84C_sqrtR U + r84C_sqrtR U * r84C_sqrtR V = SComplex.absR z.2
    rw [r87C_idImComm]
    let s := r84C_sqrtR U * r84C_sqrtR V + r84C_sqrtR U * r84C_sqrtR V
    have huv : (𝟘 : TreeR QStar) ≤ r84C_sqrtR U * r84C_sqrtR V :=
      r84C_mul_nonneg (r84C_sqrtR_nonneg U) (r84C_sqrtR_nonneg V)
    have hs : (𝟘 : TreeR QStar) ≤ s := by
      have := TreeR.add_le_add huv huv
      rw [add_zero] at this
      exact this
    have hUU : U + U = m + z.1 := by
      change (m + z.1) * h + (m + z.1) * h = m + z.1
      rw [← left_distrib, r87C_half_add, mul_one]
    have hVV : V + V = m + -z.1 := by
      change (m + -z.1) * h + (m + -z.1) * h = m + -z.1
      rw [← left_distrib, r87C_half_add, mul_one]
    have hss : s * s = z.2 * z.2 := by
      change (r84C_sqrtR U * r84C_sqrtR V + r84C_sqrtR U * r84C_sqrtR V) *
        (r84C_sqrtR U * r84C_sqrtR V + r84C_sqrtR U * r84C_sqrtR V) = z.2 * z.2
      rw [r87C_idIm, huu, hvv, hUU, hVV, r87C_idDiff]
      change r86D_complexModulus z * r86D_complexModulus z + -(z.1 * z.1) = z.2 * z.2
      rw [r86D_complexModulus_square]
      exact r87C_idCancel _ _
    have hu := r84C_sqrtR_unique (z.2 * z.2) s (omegaReal_square_nonneg z.2) hs hss
    rw [r85D_sqrt_square_absR] at hu
    exact hu

/-- Für `b ≥ 0` ist die obere Formel eine echte Wurzel von `z`. -/
theorem r87C_upper_root (z : r173RotationCoord) (hb : (𝟘 : TreeR QStar) ≤ z.2) :
    r173RotationMul (r86D_upperCandidate z) (r86D_upperCandidate z) = z := by
  rw [r87C_upper_square, SComplex.absR_of_nonneg hb]

/-- Konjugierte Formel. -/
def r87C_lowerCandidate (z : r173RotationCoord) : r173RotationCoord :=
  ((r86D_upperCandidate z).1, -(r86D_upperCandidate z).2)

theorem r87C_lower_square (z : r173RotationCoord) :
    r173RotationMul (r87C_lowerCandidate z) (r87C_lowerCandidate z) = (z.1, -SComplex.absR z.2) := by
  have hu := r87C_upper_square z
  have h1 : (r86D_upperCandidate z).1 * (r86D_upperCandidate z).1 +
      -((r86D_upperCandidate z).2 * (r86D_upperCandidate z).2) = z.1 := congrArg Prod.fst hu
  have h2 : (r86D_upperCandidate z).2 * (r86D_upperCandidate z).1 +
      (r86D_upperCandidate z).1 * (r86D_upperCandidate z).2 = SComplex.absR z.2 := congrArg Prod.snd hu
  apply Prod.ext
  · change (r86D_upperCandidate z).1 * (r86D_upperCandidate z).1 +
      -((-(r86D_upperCandidate z).2) * (-(r86D_upperCandidate z).2)) = z.1
    rw [r87C_idConjRe]
    exact h1
  · change (-(r86D_upperCandidate z).2) * (r86D_upperCandidate z).1 +
      (r86D_upperCandidate z).1 * (-(r86D_upperCandidate z).2) = -SComplex.absR z.2
    rw [r87C_idConjIm, ← r87C_idImComm]
    exact congrArg (fun t => -t) h2

/-- Für `b ≤ 0` ist die konjugierte Formel eine echte Wurzel von `z`. -/
theorem r87C_lower_root (z : r173RotationCoord) (hb : z.2 ≤ 𝟘) :
    r173RotationMul (r87C_lowerCandidate z) (r87C_lowerCandidate z) = z := by
  rw [r87C_lower_square]
  have hnb : (𝟘 : TreeR QStar) ≤ -z.2 := by
    rw [TreeR.le_def, neg_zero, add_zero]
    rw [TreeR.le_def, zero_add] at hb
    exact hb
  have habs : SComplex.absR z.2 = -z.2 := by
    rw [← SComplex.absR_neg, SComplex.absR_of_nonneg hnb]
  rw [habs, neg_neg]

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r86C_haarDist_zero_iff
#print axioms LocalStar.Rootless.r86D_upperCandidate_im_nonneg
#print axioms LocalStar.Rootless.r87C_difference_swap
#print axioms LocalStar.Rootless.r87C_energy_neg
#print axioms LocalStar.Rootless.r87C_haarDist_comm
#print axioms LocalStar.Rootless.r87C_difference_chain
#print axioms LocalStar.Rootless.r87C_haarDist_triangle
#print axioms LocalStar.Rootless.r87C_absRe_le_modulus
#print axioms LocalStar.Rootless.r87C_upper_square
#print axioms LocalStar.Rootless.r87C_upper_root
#print axioms LocalStar.Rootless.r87C_lower_square
#print axioms LocalStar.Rootless.r87C_lower_root
