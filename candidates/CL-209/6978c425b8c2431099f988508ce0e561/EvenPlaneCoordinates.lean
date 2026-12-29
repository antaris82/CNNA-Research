import AdjacentEvenQuarter

open CSR CRing TField TOField
namespace LocalStar.Rootless.EvenPlaneCoordinates
open PolyId AdjacentEvenQuarter RationalQuarterCrossing
local notation "Q" => QStar
local notation "o" => TreeN.zero

def four (x : Q) : Q := twice (twice x)
def c (u : Q) : Q := twice u + -𝟙
def coeff (u : Q) : Q := four (c u)
def stepMode (u : Q) (z : Q × Q) : Q × Q :=
    ((four u + -𝟙)*z.1 + (twice u)*z.2,-(twice z.1) + -z.2)
def embed (u : Q) (z : Q × Q) : Q × Q :=
    (z.1 + u*(coeff u*z.2),-(coeff u*z.2))

theorem embed_initial (u : Q) : embed u (𝟙,𝟘) = (𝟙,𝟘) := by
    unfold embed
    rw [mul_zero,mul_zero,add_zero,neg_zero]

theorem double_mode (u : Q) (z : Q × Q) :
    stepMode u (stepMode u (embed u z)) = embed u (step (doubleCos u) z) := by
    let U := PE.var o
    let X := PE.var TreeN.one
    let Y := PE.var TreeN.two
    let T := U+U
    let K := T+T
    let E := K+K
    let C := T + -PE.one
    let G := (C+C)+(C+C)
    let A := PE.one + -(E*(PE.one + -U))
    let D := PE.one + -(A*A)
    let XX := X+U*(G*Y)
    let YY := -(G*Y)
    let L := (K + -PE.one)*XX+T*YY
    let M := -(XX+XX) + -YY
    let XL := (K + -PE.one)*L + T*M
    let YL := -(L+L) + -M
    let X1 := A*X + -(D*Y)
    let Y1 := X+A*Y
    apply Prod.ext
    · have h : polyCheck XL (X1+U*(G*Y1)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [u,z.1,z.2]) h
    · have h : polyCheck YL (-(G*Y1)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [u,z.1,z.2]) h

theorem defect_mode (u : Q) : (coeff u)*(coeff u)*(u*(𝟙+-u)) = defect (doubleCos u) := by
    let U := PE.var o
    let T := U+U
    let K := T+T
    let E := K+K
    let C := T + -PE.one
    let G := (C+C)+(C+C)
    let A := PE.one + -(E*(PE.one + -U))
    have h : polyCheck (G*G*(U*(PE.one+-U))) (PE.one+ -(A*A)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u]) h


theorem coeff_nonpos (u : Q) (hu : 𝟘 ≤ u) (ht : eight u ≤ 𝟙) : coeff u ≤ 𝟘 := by
    have twice_nonneg (x : Q) (h : 𝟘 ≤ x) : 𝟘 ≤ twice x := by
      have hh := TOField.add_le_add h h
      rw [zero_add] at hh
      exact hh
    have two := twice_nonneg u hu
    have fourp := twice_nonneg (twice u) two
    have h24 := TOField.add_le_add (TOField.le_refl (twice u)) two
    rw [add_zero] at h24
    have h48 := TOField.add_le_add (TOField.le_refl (twice (twice u))) fourp
    rw [add_zero] at h48
    have h : twice u ≤ 𝟙 := TOField.le_trans (TOField.le_trans h24 h48) ht
    have hc := TOField.add_le_add_right (-𝟙) h
    rw [add_neg_cancel] at hc
    change c u ≤ 𝟘 at hc
    have h2 := TOField.add_le_add hc hc
    rw [zero_add] at h2
    have h4 := TOField.add_le_add h2 h2
    rw [zero_add] at h4
    exact h4

end LocalStar.Rootless.EvenPlaneCoordinates
