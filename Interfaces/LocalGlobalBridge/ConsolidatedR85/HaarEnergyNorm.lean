import ConsolidatedR84.SqrtTotal
import LocalStar.BarycentricMetric
import LocalStar.BarycentricRealFlow
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G554HaarCompletionScalarPairing
import ConsolidatedR61.HaarCauchySchwarz
import ConsolidatedR67.HaarCompletenessSandwich

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Monotonie der konstruktiven Quadratwurzel auf der nichtnegativen Halbgeraden. -/
theorem r85D_sqrt_mono (x y : TreeR QStar)
    (hx : (𝟘 : TreeR QStar) ≤ x) (hy : (𝟘 : TreeR QStar) ≤ y)
    (hxy : x ≤ y) : r84C_sqrtR x ≤ r84C_sqrtR y := by
  apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg y)
  rw [r84C_sqrtR_square x hx, r84C_sqrtR_square y hy]
  exact hxy

/-- Produktgesetz ohne Wahl oder Vorzeichenentscheidung. -/
theorem r85D_sqrt_mul (x y : TreeR QStar)
    (hx : (𝟘 : TreeR QStar) ≤ x) (hy : (𝟘 : TreeR QStar) ≤ y) :
    r84C_sqrtR (x * y) = r84C_sqrtR x * r84C_sqrtR y := by
  have hz : (𝟘 : TreeR QStar) ≤ x * y := r84C_mul_nonneg hx hy
  have hp : (𝟘 : TreeR QStar) ≤ r84C_sqrtR x * r84C_sqrtR y :=
    r84C_mul_nonneg (r84C_sqrtR_nonneg x) (r84C_sqrtR_nonneg y)
  have he : (r84C_sqrtR x * r84C_sqrtR y) * (r84C_sqrtR x * r84C_sqrtR y) = x * y := by
    rw [← r84C_idP, r84C_sqrtR_square x hx, r84C_sqrtR_square y hy]
  exact (r84C_sqrtR_unique (x * y) (r84C_sqrtR x * r84C_sqrtR y) hz hp he).symm

/-- Wiederverwendung des vorhandenen Betrags auf TreeR, kein neuer Betrag. -/
theorem r85D_absR_square (x : TreeR QStar) :
    SComplex.absR x * SComplex.absR x = x * x := by
  induction x using TreeR.ind_mkR with
  | h c =>
    change TreeR.mkR (mulSeq (SComplex.absSeq c) (SComplex.absSeq c)) =
      TreeR.mkR (mulSeq c c)
    apply TreeR.mkR_sound
    apply seqEquiv_of_eq
    intro n
    change abs (c.seq n) * abs (c.seq n) = c.seq n * c.seq n
    rw [← abs_mul, abs_of_zero_le (mul_self_nonneg _)]

/-- √(x²) ist genau der bereits konstruierte reelle Betrag. -/
theorem r85D_sqrt_square_absR (x : TreeR QStar) :
    r84C_sqrtR (x * x) = SComplex.absR x := by
  exact (r84C_sqrtR_unique (x * x) (SComplex.absR x)
    (omegaReal_square_nonneg x) (SComplex.absR_nonneg x)
    (r85D_absR_square x)).symm

/-- Normkandidat: die Quadratwurzel der globalen benannten Haar-Energie. -/
def r85D_energyNorm (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  r84C_sqrtR (omegaHaarCompletion_energy p A)

theorem r85D_energyNorm_nonneg (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) :
    (𝟘 : TreeR QStar) ≤ r85D_energyNorm p A :=
  r84C_sqrtR_nonneg _

theorem r85D_energyNorm_square (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) :
    r85D_energyNorm p A * r85D_energyNorm p A =
      omegaHaarCompletion_energy p A := by
  exact r84C_sqrtR_square _ (omegaHaarCompletion_energy_nonneg p A)

/-- Definitheit bezüglich des bereits konstruierten Nullvektors. -/
theorem r85D_energyNorm_zero_iff (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) :
    r85D_energyNorm p A = 𝟘 ↔ A = omegaHaarCompletion_zero p := by
  constructor
  · intro hn
    have he : omegaHaarCompletion_energy p A = 𝟘 := by
      have hs := r85D_energyNorm_square p A
      rw [hn, zero_mul] at hs
      exact hs.symm
    apply (omegaHaarCompletion_pair_definite p A).mp
    rw [omegaHaarCompletion_pair_self]
    exact he
  · intro hA
    have he : omegaHaarCompletion_energy p A = 𝟘 := by
      rw [← omegaHaarCompletion_pair_self]
      exact (omegaHaarCompletion_pair_definite p A).mpr hA
    change r84C_sqrtR (omegaHaarCompletion_energy p A) = 𝟘
    rw [he]
    have h0 : (𝟘 : TreeR QStar) = r84C_sqrtR 𝟘 :=
      r84C_sqrtR_unique 𝟘 𝟘 (TreeR.le_refl _) (TreeR.le_refl _)
        (by rw [zero_mul])
    exact h0.symm

/-- Skalierung der globalen Haar-Norm mit dem *bestehenden* TreeR-Betrag. -/
theorem r85D_energyNorm_scale (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    r85D_energyNorm p (omegaHaarCompletion_scale p r A) =
      SComplex.absR r * r85D_energyNorm p A := by
  unfold r85D_energyNorm
  rw [omegaHaarCompletion_energy_scale,
    r85D_sqrt_mul (r * r) (omegaHaarCompletion_energy p A)
      (omegaReal_square_nonneg r) (omegaHaarCompletion_energy_nonneg p A),
    r85D_sqrt_square_absR]

section R85Polynomial
open PolyId
private def r85D_polyX : PE := PE.var TreeN.zero
private def r85D_polyY : PE := PE.var (TreeN.succ TreeN.zero)
private theorem r85D_addSquare_check :
    polyCheck (((r85D_polyX * r85D_polyX) + (r85D_polyX * r85D_polyY)) +
      ((r85D_polyX * r85D_polyY) + (r85D_polyY * r85D_polyY)))
      ((r85D_polyX + r85D_polyY) * (r85D_polyX + r85D_polyY)) = true := by
  decide +kernel
/-- Das algebraische Quadrat ohne mathlib-Taktik. -/
theorem r85D_addSquare {K : Type} [CRing K] (a b : K) :
    ((a * a + a * b) + (a * b + b * b)) = (a + b) * (a + b) :=
  polyCheck_sound (lookup [a, b]) r85D_addSquare_check
end R85Polynomial

/-- Cauchy–Schwarz in Normform. -/
theorem r85D_pair_le_norm_mul (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A B ≤ r85D_energyNorm p A * r85D_energyNorm p B := by
  apply r67C_le_of_sq_le _ _
    (r84C_mul_nonneg (r85D_energyNorm_nonneg p A) (r85D_energyNorm_nonneg p B))
  rw [← r84C_idP, r85D_energyNorm_square p A, r85D_energyNorm_square p B,
    ← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
  exact r61C_haarPair_cauchySchwarz p A B

/-- Dreiecksungleichung für die bereits definierte Haar-Addition. -/
theorem r85D_energyNorm_triangle (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r85D_energyNorm p (omegaHaarCompletion_add p A B) ≤
      r85D_energyNorm p A + r85D_energyNorm p B := by
  let a := r85D_energyNorm p A
  let b := r85D_energyNorm p B
  have hCS := r85D_pair_le_norm_mul p A B
  have hSum :
      omegaHaarCompletion_pair p (omegaHaarCompletion_add p A B)
        (omegaHaarCompletion_add p A B) =
      (omegaHaarCompletion_pair p A A + omegaHaarCompletion_pair p A B) +
      (omegaHaarCompletion_pair p A B + omegaHaarCompletion_pair p B B) := by
    rw [omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_comm p B A]
  have hBound : omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B) ≤
      (a + b) * (a + b) := by
    calc
      omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B)
          = omegaHaarCompletion_pair p (omegaHaarCompletion_add p A B)
              (omegaHaarCompletion_add p A B) :=
                (omegaHaarCompletion_pair_self p _).symm
      _ = (omegaHaarCompletion_pair p A A + omegaHaarCompletion_pair p A B) +
          (omegaHaarCompletion_pair p A B + omegaHaarCompletion_pair p B B) := hSum
      _ ≤ (omegaHaarCompletion_pair p A A + a * b) +
          (a * b + omegaHaarCompletion_pair p B B) :=
            TreeR.add_le_add
              (TreeR.add_le_add_left (omegaHaarCompletion_pair p A A) hCS)
              (TreeR.add_le_add_right (omegaHaarCompletion_pair p B B) hCS)
      _ = (a + b) * (a + b) := by
        rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self,
          ← r85D_energyNorm_square p A, ← r85D_energyNorm_square p B]
        exact r85D_addSquare a b
  apply r67C_le_of_sq_le _ _
    (TreeR.add_le_add (r85D_energyNorm_nonneg p A) (r85D_energyNorm_nonneg p B))
  rw [r85D_energyNorm_square]
  exact hBound

#print axioms LocalStar.Rootless.r85D_sqrt_mono
#print axioms LocalStar.Rootless.r85D_sqrt_mul
#print axioms LocalStar.Rootless.r85D_absR_square
#print axioms LocalStar.Rootless.r85D_sqrt_square_absR
#print axioms LocalStar.Rootless.r85D_energyNorm_nonneg
#print axioms LocalStar.Rootless.r85D_energyNorm_square
#print axioms LocalStar.Rootless.r85D_energyNorm_zero_iff
#print axioms LocalStar.Rootless.r85D_energyNorm_scale
#print axioms LocalStar.Rootless.r85D_addSquare
#print axioms LocalStar.Rootless.r85D_pair_le_norm_mul
#print axioms LocalStar.Rootless.r85D_energyNorm_triangle

end Rootless
end LocalStar
