module

public import LocalStar.CliffordShell
public import LocalStar.QuaternionLie

@[expose] public section

/-!
# Task 35, Phase C — the six-dimensional Clifford bivector Lie algebra of the shell model

**Carrier.**  `Biv K` — six coordinates `(b₁₂, b₁₃, b₂₃, b₁₄, b₂₄, b₃₄)` — embedded in the concrete
Clifford model (`bivC`) as `Σ bᵢⱼ gᵢ gⱼ` (`i < j`), i.e. exactly the grade-two coordinates
(positions `3, 5, 6, 9, 10, 12` of the sixteen coordinates).  The basis elements are products of the
four generators: `gᵢ gⱼ = bivC (unit)` (`gen_mul_gen_*`), and the embedding is injective
(`bivC_injective`).

**Bracket.**  For the diagonal form `(d₁, d₂, d₃, d₄)` (generic, then specialised to the shell model
`LS`, whose parameters are `(1/2, 1/2, 1/4, 5/4)`, the frame form of `gramQuad = I₄ + J₄`):
* the associative commutator of two bivectors is a bivector:
  `B C − C B = 2 · bivC (bbrG d B C)` (`biv_comm`), with the explicit structure constants `bbrG`;
* `bbrG` is bilinear, alternating, antisymmetric and satisfies Jacobi (`bbr_*`).

**Normalisation convention (chosen and proved).**  The infinitesimal action on vectors is
`A_B(v) = ½ (B v − v B)`; the commutator of a bivector with a vector is a vector:
`B v − v B = 2 · vec (actG d B v)` (`biv_vec_comm`), and `actG d B` is the matrix `B · diag(d)`.
The bracket transported from endomorphisms is `½ (B C − C B) = bbrG d B C`
(`actG_bbr`: `A_{bbr B C} = A_B A_C − A_C A_B`), **not** the unscaled commutator
(`test_unscaled_bracket` in `EvenCliffordClassification`: for the shell model the unscaled
commutator of `g₁g₂` and `g₁g₃` differs from `bivC (bbrS …)`).

**Orthogonal image.**  `A_B` is skew for the diagonal form (`actG_skew`), faithful when all `dᵢ ≠ 0`
(`actL_injective`), and every skew linear operator of the frame space is some `A_B`, with the explicit
six-coordinate inverse `bivOf` (`actG_bivOf`).  For the shell model the frame coordinates are an
isometry onto `(Child four → QStar, gramQuad)` (`shell_qd`), so `A_B` is the `gramQuad`-skew operator
`actS B` on the shell space (`actS_skew`), realised literally as `φ⁻¹(½ (B φ(a) − φ(a) B))`
(`phi_actS`).  The form is **positive definite**; no `so(1,3)` (whose `(1,3)` form `Quat.bqs` is a
different quadratic form) is involved.
-/

open CSR CRing TField TOField

namespace LocalStar
namespace Cliff

open Zorn PolyId Shell

/-! ## Generic carriers -/

/-- Bivector coordinates `(b₁₂, b₁₃, b₂₃, b₁₄, b₂₄, b₃₄)`. -/
structure Biv (K : Type) where
  b12 : K
  b13 : K
  b23 : K
  b14 : K
  b24 : K
  b34 : K

/-- Frame vectors `(y₁, y₂, y₃, y₄)`. -/
structure V4 (K : Type) where
  y1 : K
  y2 : K
  y3 : K
  y4 : K

section Gen
variable {S : Type} [Add S] [Mul S] [Neg S]

/-- The grade-two element `Σ bᵢⱼ gᵢ gⱼ` (positions `3, 5, 6, 9, 10, 12`). -/
def bivC (z : S) (B : Biv S) : C4 S :=
  ⟨⟨⟨⟨z, z⟩, ⟨z, B.b12⟩⟩, ⟨⟨z, B.b13⟩, ⟨B.b23, z⟩⟩⟩, ⟨⟨⟨z, B.b14⟩, ⟨B.b24, z⟩⟩, ⟨⟨B.b34, z⟩, ⟨z, z⟩⟩⟩⟩

def vecV (z : S) (v : V4 S) : C4 S := vecG z v.y1 v.y2 v.y3 v.y4

/-- **The (half) bivector bracket** `½ (B C − C B)` in coordinates. -/
def bbrG (d1 d2 d3 d4 : S) (B C : Biv S) : Biv S :=
  ⟨(B.b23 * C.b13 + -(B.b13 * C.b23)) * d3 + (B.b24 * C.b14 + -(B.b14 * C.b24)) * d4,
   (B.b12 * C.b23 + -(B.b23 * C.b12)) * d2 + (B.b34 * C.b14 + -(B.b14 * C.b34)) * d4,
   (B.b13 * C.b12 + -(B.b12 * C.b13)) * d1 + (B.b34 * C.b24 + -(B.b24 * C.b34)) * d4,
   (B.b12 * C.b24 + -(B.b24 * C.b12)) * d2 + (B.b13 * C.b34 + -(B.b34 * C.b13)) * d3,
   (B.b14 * C.b12 + -(B.b12 * C.b14)) * d1 + (B.b23 * C.b34 + -(B.b34 * C.b23)) * d3,
   (B.b14 * C.b13 + -(B.b13 * C.b14)) * d1 + (B.b24 * C.b23 + -(B.b23 * C.b24)) * d2⟩

/-- **The action** `A_B = ½ ad_B` on frame vectors: `(A_B y)ᵢ = Σⱼ bᵢⱼ dⱼ yⱼ` (`bⱼᵢ = −bᵢⱼ`). -/
def actG (d1 d2 d3 d4 : S) (B : Biv S) (v : V4 S) : V4 S :=
  ⟨B.b12 * d2 * v.y2 + B.b13 * d3 * v.y3 + B.b14 * d4 * v.y4,
   -(B.b12 * d1 * v.y1) + B.b23 * d3 * v.y3 + B.b24 * d4 * v.y4,
   -(B.b13 * d1 * v.y1) + -(B.b23 * d2 * v.y2) + B.b34 * d4 * v.y4,
   -(B.b14 * d1 * v.y1) + -(B.b24 * d2 * v.y2) + -(B.b34 * d3 * v.y3)⟩

def addB (B C : Biv S) : Biv S := ⟨B.b12 + C.b12, B.b13 + C.b13, B.b23 + C.b23, B.b14 + C.b14, B.b24 + C.b24, B.b34 + C.b34⟩
def negB (B : Biv S) : Biv S := ⟨-B.b12, -B.b13, -B.b23, -B.b14, -B.b24, -B.b34⟩
def smulB (c : S) (B : Biv S) : Biv S := ⟨c * B.b12, c * B.b13, c * B.b23, c * B.b14, c * B.b24, c * B.b34⟩
def addV4 (v w : V4 S) : V4 S := ⟨v.y1 + w.y1, v.y2 + w.y2, v.y3 + w.y3, v.y4 + w.y4⟩
def negV4 (v : V4 S) : V4 S := ⟨-v.y1, -v.y2, -v.y3, -v.y4⟩
def smulV4 (c : S) (v : V4 S) : V4 S := ⟨c * v.y1, c * v.y2, c * v.y3, c * v.y4⟩

/-- The diagonal form on frame vectors. -/
def qdV (d1 d2 d3 d4 : S) (v w : V4 S) : S := qd d1 d2 d3 d4 v.y1 v.y2 v.y3 v.y4 w.y1 w.y2 w.y3 w.y4

def zeroB (z : S) : Biv S := ⟨z, z, z, z, z, z⟩

end Gen

/-! ## Certificates -/

def ix18 : TreeN := vs i17
def ix19 : TreeN := vs ix18
def ix20 : TreeN := vs ix19
def ix21 : TreeN := vs ix20
def ix22 : TreeN := vs ix21
def ix23 : TreeN := vs ix22
def ix24 : TreeN := vs ix23
def ix25 : TreeN := vs ix24
def ix26 : TreeN := vs ix25

def sB : Biv PE := ⟨vv i0, vv i1, vv i2, vv i3, vv i4, vv i5⟩
def sC6 : Biv PE := ⟨vv i6, vv i7, vv i8, vv i9, vv i10, vv i11⟩
def sE6 : Biv PE := ⟨vv ix21, vv ix22, vv ix23, vv ix24, vv ix25, vv ix26⟩
def sYv : V4 PE := ⟨vv i12, vv i13, vv i14, vv i15⟩
def sZv : V4 PE := ⟨vv i6, vv i7, vv i8, vv i9⟩
def pd1 : PE := vv i16
def pd2 : PE := vv i17
def pd3 : PE := vv ix18
def pd4 : PE := vv ix19
def pcs : PE := vv ix20

/-- The symbolic Clifford model with parameters `pd1..pd4`. -/
abbrev LB : Lv PE (C4 PE) := LPd pd1 pd2 pd3 pd4

def checkB (B C : Biv PE) : Bool :=
  polyCheck B.b12 C.b12 && polyCheck B.b13 C.b13 && polyCheck B.b23 C.b23 && polyCheck B.b14 C.b14 &&
  polyCheck B.b24 C.b24 && polyCheck B.b34 C.b34

def checkV (v w : V4 PE) : Bool :=
  polyCheck v.y1 w.y1 && polyCheck v.y2 w.y2 && polyCheck v.y3 w.y3 && polyCheck v.y4 w.y4

theorem c_biv_comm : checkC (LB.add (LB.mul (bivC PE.zero sB) (bivC PE.zero sC6))
      (LB.neg (LB.mul (bivC PE.zero sC6) (bivC PE.zero sB))))
    (LB.add (bivC PE.zero (bbrG pd1 pd2 pd3 pd4 sB sC6)) (bivC PE.zero (bbrG pd1 pd2 pd3 pd4 sB sC6))) = true := by
  decide +kernel

theorem c_biv_vec : checkC (LB.add (LB.mul (bivC PE.zero sB) (vecV PE.zero sYv))
      (LB.neg (LB.mul (vecV PE.zero sYv) (bivC PE.zero sB))))
    (LB.add (vecV PE.zero (actG pd1 pd2 pd3 pd4 sB sYv)) (vecV PE.zero (actG pd1 pd2 pd3 pd4 sB sYv))) = true := by
  decide +kernel

/-- Generators multiply to the bivector basis. -/
theorem c_g12 : checkC (LB.mul (gen1 PE.zero PE.one) (gen2 PE.zero PE.one))
    (bivC PE.zero ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩) = true := by decide +kernel
theorem c_g13 : checkC (LB.mul (gen1 PE.zero PE.one) (gen3 PE.zero PE.one))
    (bivC PE.zero ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero⟩) = true := by decide +kernel
theorem c_g23 : checkC (LB.mul (gen2 PE.zero PE.one) (gen3 PE.zero PE.one))
    (bivC PE.zero ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero⟩) = true := by decide +kernel
theorem c_g14 : checkC (LB.mul (gen1 PE.zero PE.one) (gen4 PE.zero PE.one))
    (bivC PE.zero ⟨PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero⟩) = true := by decide +kernel
theorem c_g24 : checkC (LB.mul (gen2 PE.zero PE.one) (gen4 PE.zero PE.one))
    (bivC PE.zero ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero⟩) = true := by decide +kernel
theorem c_g34 : checkC (LB.mul (gen3 PE.zero PE.one) (gen4 PE.zero PE.one))
    (bivC PE.zero ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩) = true := by decide +kernel

theorem c_bbr_anti : checkB (bbrG pd1 pd2 pd3 pd4 sC6 sB) (negB (bbrG pd1 pd2 pd3 pd4 sB sC6)) = true := by
  decide +kernel
theorem c_bbr_self : checkB (bbrG pd1 pd2 pd3 pd4 sB sB) (zeroB PE.zero) = true := by decide +kernel
theorem c_bbr_addL : checkB (bbrG pd1 pd2 pd3 pd4 (addB sB sE6) sC6)
    (addB (bbrG pd1 pd2 pd3 pd4 sB sC6) (bbrG pd1 pd2 pd3 pd4 sE6 sC6)) = true := by decide +kernel
theorem c_bbr_smulL : checkB (bbrG pd1 pd2 pd3 pd4 (smulB pcs sB) sC6)
    (smulB pcs (bbrG pd1 pd2 pd3 pd4 sB sC6)) = true := by decide +kernel
theorem c_bbr_addR : checkB (bbrG pd1 pd2 pd3 pd4 sB (addB sC6 sE6))
    (addB (bbrG pd1 pd2 pd3 pd4 sB sC6) (bbrG pd1 pd2 pd3 pd4 sB sE6)) = true := by decide +kernel
theorem c_bbr_smulR : checkB (bbrG pd1 pd2 pd3 pd4 sB (smulB pcs sC6))
    (smulB pcs (bbrG pd1 pd2 pd3 pd4 sB sC6)) = true := by decide +kernel
theorem c_bbr_jacobi : checkB
    (addB (addB (bbrG pd1 pd2 pd3 pd4 (bbrG pd1 pd2 pd3 pd4 sB sC6) sE6)
      (bbrG pd1 pd2 pd3 pd4 (bbrG pd1 pd2 pd3 pd4 sC6 sE6) sB)) (bbrG pd1 pd2 pd3 pd4 (bbrG pd1 pd2 pd3 pd4 sE6 sB) sC6))
    (zeroB PE.zero) = true := by decide +kernel
theorem c_act_hom : checkV (actG pd1 pd2 pd3 pd4 (bbrG pd1 pd2 pd3 pd4 sB sC6) sYv)
    (addV4 (actG pd1 pd2 pd3 pd4 sB (actG pd1 pd2 pd3 pd4 sC6 sYv))
      (negV4 (actG pd1 pd2 pd3 pd4 sC6 (actG pd1 pd2 pd3 pd4 sB sYv)))) = true := by decide +kernel
theorem c_act_skew : polyCheck (qdV pd1 pd2 pd3 pd4 (actG pd1 pd2 pd3 pd4 sB sYv) sZv)
    (-qdV pd1 pd2 pd3 pd4 sYv (actG pd1 pd2 pd3 pd4 sB sZv)) = true := by decide +kernel

/-! ## Transfer to an arbitrary commutative ring -/

section Transfer
variable {K : Type} [CRing K]

def bToL (B : Biv K) : List K := [B.b12, B.b13, B.b23, B.b14, B.b24, B.b34]
def vToL (v : V4 K) : List K := [v.y1, v.y2, v.y3, v.y4]

/-- Valuation: `B` (0..5), `C` (6..11), `y` (12..15), `d` (16..19), `c` (20), `E` (21..26). -/
def valBv (B C : Biv K) (y : V4 K) (d1 d2 d3 d4 c : K) (E : Biv K) : TreeN → K :=
  lookup (bToL B ++ (bToL C ++ (vToL y ++ ([d1, d2, d3, d4, c] ++ bToL E))))

omit [CRing K] in
theorem biv_ext {B C : Biv K} (h1 : B.b12 = C.b12) (h2 : B.b13 = C.b13) (h3 : B.b23 = C.b23)
    (h4 : B.b14 = C.b14) (h5 : B.b24 = C.b24) (h6 : B.b34 = C.b34) : B = C := by
  cases B
  cases C
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6
  rfl

omit [CRing K] in
theorem v4_ext {v w : V4 K} (h1 : v.y1 = w.y1) (h2 : v.y2 = w.y2) (h3 : v.y3 = w.y3) (h4 : v.y4 = w.y4) :
    v = w := by
  cases v
  cases w
  cases h1; cases h2; cases h3; cases h4
  rfl

def evB (ρ : TreeN → K) (B : Biv PE) : Biv K :=
  ⟨B.b12.eval ρ, B.b13.eval ρ, B.b23.eval ρ, B.b14.eval ρ, B.b24.eval ρ, B.b34.eval ρ⟩
def evV (ρ : TreeN → K) (v : V4 PE) : V4 K := ⟨v.y1.eval ρ, v.y2.eval ρ, v.y3.eval ρ, v.y4.eval ρ⟩

theorem eqB_of_check (ρ : TreeN → K) {B C : Biv PE} (h : checkB B C = true) : evB ρ B = evB ρ C := by
  unfold checkB at h
  have e5 := Bool.and_eq_true_iff.mp h
  have e4 := Bool.and_eq_true_iff.mp e5.1
  have e3 := Bool.and_eq_true_iff.mp e4.1
  have e2 := Bool.and_eq_true_iff.mp e3.1
  have e1 := Bool.and_eq_true_iff.mp e2.1
  exact biv_ext (polyCheck_sound ρ e1.1) (polyCheck_sound ρ e1.2) (polyCheck_sound ρ e2.2)
    (polyCheck_sound ρ e3.2) (polyCheck_sound ρ e4.2) (polyCheck_sound ρ e5.2)

theorem eqV_of_check (ρ : TreeN → K) {v w : V4 PE} (h : checkV v w = true) : evV ρ v = evV ρ w := by
  unfold checkV at h
  have e3 := Bool.and_eq_true_iff.mp h
  have e2 := Bool.and_eq_true_iff.mp e3.1
  have e1 := Bool.and_eq_true_iff.mp e2.1
  exact v4_ext (polyCheck_sound ρ e1.1) (polyCheck_sound ρ e1.2) (polyCheck_sound ρ e2.2)
    (polyCheck_sound ρ e3.2)

variable (d1 d2 d3 d4 : K)

/-- **Closure**: the associative commutator of two bivectors is `2 ·` a bivector. -/
theorem evC_bivC (ρ : TreeN → K) (B : Biv PE) : evC ρ (bivC PE.zero B) = bivC 𝟘 (evB ρ B) := rfl
theorem evC_vecV (ρ : TreeN → K) (v : V4 PE) : evC ρ (vecV PE.zero v) = vecV 𝟘 (evV ρ v) := rfl
theorem evB_bbr (ρ : TreeN → K) (a b c e : PE) (B C : Biv PE) :
    evB ρ (bbrG a b c e B C) = bbrG (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ) (evB ρ B) (evB ρ C) := rfl
theorem evV_act (ρ : TreeN → K) (a b c e : PE) (B : Biv PE) (v : V4 PE) :
    evV ρ (actG a b c e B v) = actG (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ) (evB ρ B) (evV ρ v) := rfl

theorem evB_sB (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : evB (valBv B C y d1 d2 d3 d4 c E) sB = B := rfl
theorem evB_sC6 (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : evB (valBv B C y d1 d2 d3 d4 c E) sC6 = C := rfl
theorem evV_sYv (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : evV (valBv B C y d1 d2 d3 d4 c E) sYv = y := rfl
theorem ev_pd1 (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : pd1.eval (valBv B C y d1 d2 d3 d4 c E) = d1 := rfl
theorem ev_pd2 (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : pd2.eval (valBv B C y d1 d2 d3 d4 c E) = d2 := rfl
theorem ev_pd3 (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : pd3.eval (valBv B C y d1 d2 d3 d4 c E) = d3 := rfl
theorem ev_pd4 (B C : Biv K) (y : V4 K) (c : K) (E : Biv K) : pd4.eval (valBv B C y d1 d2 d3 d4 c E) = d4 := rfl

/-- **Closure**: the associative commutator of two bivectors is `2 ·` a bivector. -/
theorem biv_comm (B C : Biv K) :
    (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).mul (bivC 𝟘 B) (bivC 𝟘 C))
        ((clK d1 d2 d3 d4).neg ((clK d1 d2 d3 d4).mul (bivC 𝟘 C) (bivC 𝟘 B))) =
      (clK d1 d2 d3 d4).add (bivC 𝟘 (bbrG d1 d2 d3 d4 B C)) (bivC 𝟘 (bbrG d1 d2 d3 d4 B C)) := by
  have h := eqC_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_biv_comm
  rw [evC_addD, evC_mulD, evC_negD, evC_mulD, evC_addD, evC_bivC, evC_bivC, evC_bivC, evB_bbr, evB_sB,
    evB_sC6, ev_pd1, ev_pd2, ev_pd3, ev_pd4] at h
  exact h

/-- **Bivector–vector commutator is a vector**: `B v − v B = 2 · vec (A_B v)`. -/
theorem biv_vec_comm (B : Biv K) (y : V4 K) :
    (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).mul (bivC 𝟘 B) (vecV 𝟘 y))
        ((clK d1 d2 d3 d4).neg ((clK d1 d2 d3 d4).mul (vecV 𝟘 y) (bivC 𝟘 B))) =
      (clK d1 d2 d3 d4).add (vecV 𝟘 (actG d1 d2 d3 d4 B y)) (vecV 𝟘 (actG d1 d2 d3 d4 B y)) := by
  have h := eqC_of_check (valBv B B y d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_biv_vec
  rw [evC_addD, evC_mulD, evC_negD, evC_mulD, evC_addD, evC_bivC, evC_vecV, evC_vecV, evV_act, evB_sB,
    evV_sYv, ev_pd1, ev_pd2, ev_pd3, ev_pd4] at h
  exact h

theorem gen_mul_gen_12 : (clK d1 d2 d3 d4).mul (gen1 𝟘 𝟙) (gen2 𝟘 𝟙) = bivC 𝟘 ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g12
  rw [evC_mulD] at h
  exact h
theorem gen_mul_gen_13 : (clK d1 d2 d3 d4).mul (gen1 𝟘 𝟙) (gen3 𝟘 𝟙) = bivC 𝟘 ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g13
  rw [evC_mulD] at h
  exact h
theorem gen_mul_gen_23 : (clK d1 d2 d3 d4).mul (gen2 𝟘 𝟙) (gen3 𝟘 𝟙) = bivC 𝟘 ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g23
  rw [evC_mulD] at h
  exact h
theorem gen_mul_gen_14 : (clK d1 d2 d3 d4).mul (gen1 𝟘 𝟙) (gen4 𝟘 𝟙) = bivC 𝟘 ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g14
  rw [evC_mulD] at h
  exact h
theorem gen_mul_gen_24 : (clK d1 d2 d3 d4).mul (gen2 𝟘 𝟙) (gen4 𝟘 𝟙) = bivC 𝟘 ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g24
  rw [evC_mulD] at h
  exact h
theorem gen_mul_gen_34 : (clK d1 d2 d3 d4).mul (gen3 𝟘 𝟙) (gen4 𝟘 𝟙) = bivC 𝟘 ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩ := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_g34
  rw [evC_mulD] at h
  exact h

omit [CRing K] in
/-- Coordinate uniqueness: `bivC` is injective. -/
theorem bivC_injective {B C : Biv K} (z : K) (h : bivC z B = bivC z C) : B = C := by
  unfold bivC at h
  injection h with h1 h2
  injection h1 with h11 h12
  injection h2 with h21 h22
  injection h11 with _ h112
  injection h12 with h121 h122
  injection h21 with h211 h212
  injection h22 with h221 _
  injection h112 with _ e12
  injection h121 with _ e13
  injection h122 with e23 _
  injection h211 with _ e14
  injection h212 with e24 _
  injection h221 with e34 _
  exact biv_ext e12 e13 e23 e14 e24 e34

theorem bbr_antisymm (B C : Biv K) : bbrG d1 d2 d3 d4 C B = negB (bbrG d1 d2 d3 d4 B C) :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_bbr_anti

theorem bbr_self (B : Biv K) : bbrG d1 d2 d3 d4 B B = zeroB 𝟘 :=
  eqB_of_check (valBv B B ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_bbr_self

theorem bbr_add_left (B E C : Biv K) :
    bbrG d1 d2 d3 d4 (addB B E) C = addB (bbrG d1 d2 d3 d4 B C) (bbrG d1 d2 d3 d4 E C) :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 E) c_bbr_addL

theorem bbr_smul_left (c : K) (B C : Biv K) :
    bbrG d1 d2 d3 d4 (smulB c B) C = smulB c (bbrG d1 d2 d3 d4 B C) :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 c (zeroB 𝟘)) c_bbr_smulL

theorem bbr_add_right (B C E : Biv K) :
    bbrG d1 d2 d3 d4 B (addB C E) = addB (bbrG d1 d2 d3 d4 B C) (bbrG d1 d2 d3 d4 B E) :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 E) c_bbr_addR

theorem bbr_smul_right (c : K) (B C : Biv K) :
    bbrG d1 d2 d3 d4 B (smulB c C) = smulB c (bbrG d1 d2 d3 d4 B C) :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 c (zeroB 𝟘)) c_bbr_smulR

/-- **Jacobi identity** of the bivector bracket. -/
theorem bbr_jacobi (B C E : Biv K) :
    addB (addB (bbrG d1 d2 d3 d4 (bbrG d1 d2 d3 d4 B C) E) (bbrG d1 d2 d3 d4 (bbrG d1 d2 d3 d4 C E) B))
      (bbrG d1 d2 d3 d4 (bbrG d1 d2 d3 d4 E B) C) = zeroB 𝟘 :=
  eqB_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 E) c_bbr_jacobi

/-- **Lie homomorphism** with the `½ ad` convention: `A_{bbr B C} = A_B A_C − A_C A_B`. -/
theorem actG_bbr (B C : Biv K) (y : V4 K) :
    actG d1 d2 d3 d4 (bbrG d1 d2 d3 d4 B C) y =
      addV4 (actG d1 d2 d3 d4 B (actG d1 d2 d3 d4 C y)) (negV4 (actG d1 d2 d3 d4 C (actG d1 d2 d3 d4 B y))) :=
  eqV_of_check (valBv B C y d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_act_hom

/-- **Skewness** of `A_B` for the diagonal form. -/
theorem actG_skew (B : Biv K) (y z : V4 K) :
    qdV d1 d2 d3 d4 (actG d1 d2 d3 d4 B y) z = -qdV d1 d2 d3 d4 y (actG d1 d2 d3 d4 B z) :=
  polyCheck_sound (valBv B ⟨z.y1, z.y2, z.y3, z.y4, 𝟘, 𝟘⟩ y d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_act_skew

end Transfer


/-! ## Linearity, faithfulness and the explicit inverse (over `QStar`) -/

theorem c_act_add : checkV (actG pd1 pd2 pd3 pd4 sB (addV4 sYv sZv))
    (addV4 (actG pd1 pd2 pd3 pd4 sB sYv) (actG pd1 pd2 pd3 pd4 sB sZv)) = true := by decide +kernel
theorem c_act_smul : checkV (actG pd1 pd2 pd3 pd4 sB (smulV4 pcs sYv))
    (smulV4 pcs (actG pd1 pd2 pd3 pd4 sB sYv)) = true := by decide +kernel

section Field

/-- Basis frame vectors. -/
def fe1 : V4 QStar := ⟨𝟙, 𝟘, 𝟘, 𝟘⟩
def fe2 : V4 QStar := ⟨𝟘, 𝟙, 𝟘, 𝟘⟩
def fe3 : V4 QStar := ⟨𝟘, 𝟘, 𝟙, 𝟘⟩
def fe4 : V4 QStar := ⟨𝟘, 𝟘, 𝟘, 𝟙⟩

/-- `QStar`-linear endomorphisms of the frame space. -/
structure LinV where
  fn : V4 QStar → V4 QStar
  map_add : ∀ v w, fn (addV4 v w) = addV4 (fn v) (fn w)
  map_smul : ∀ c v, fn (smulV4 c v) = smulV4 c (fn v)

theorem LinV_ext {N M : LinV} (h : ∀ v, N.fn v = M.fn v) : N = M := by
  cases N with
  | mk f fa fs =>
    cases M with
    | mk g ga gs =>
      have e : f = g := funext h
      cases e
      rfl

/-- Skewness for the diagonal form. -/
def SkewV (d1 d2 d3 d4 : QStar) (N : LinV) : Prop :=
  ∀ v w, qdV d1 d2 d3 d4 (N.fn v) w = -qdV d1 d2 d3 d4 v (N.fn w)

variable (d1 d2 d3 d4 : QStar)

/-- `A_B` as a linear endomorphism of the frame space. -/
def actL (B : Biv QStar) : LinV where
  fn := actG d1 d2 d3 d4 B
  map_add := fun v w => eqV_of_check (valBv B ⟨w.y1, w.y2, w.y3, w.y4, 𝟘, 𝟘⟩ v d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_act_add
  map_smul := fun c v => eqV_of_check (valBv B (zeroB 𝟘) v d1 d2 d3 d4 c (zeroB 𝟘)) c_act_smul

theorem actL_skew (B : Biv QStar) : SkewV d1 d2 d3 d4 (actL d1 d2 d3 d4 B) := actG_skew d1 d2 d3 d4 B

/-- **The explicit six-coordinate inverse** `bᵢⱼ = Nᵢⱼ / dⱼ` (`i < j`). -/
def bivOf (N : LinV) : Biv QStar :=
  ⟨(N.fn fe2).y1 * inv d2, (N.fn fe3).y1 * inv d3, (N.fn fe3).y2 * inv d3, (N.fn fe4).y1 * inv d4,
   (N.fn fe4).y2 * inv d4, (N.fn fe4).y3 * inv d4⟩

theorem c_fexp1 : polyCheck (vv i0) (((vv i0 * PE.one + vv i1 * PE.zero) + vv i2 * PE.zero) + vv i3 * PE.zero) = true := by
  decide +kernel
theorem c_fexp2 : polyCheck (vv i1) (((vv i0 * PE.zero + vv i1 * PE.one) + vv i2 * PE.zero) + vv i3 * PE.zero) = true := by
  decide +kernel
theorem c_fexp3 : polyCheck (vv i2) (((vv i0 * PE.zero + vv i1 * PE.zero) + vv i2 * PE.one) + vv i3 * PE.zero) = true := by
  decide +kernel
theorem c_fexp4 : polyCheck (vv i3) (((vv i0 * PE.zero + vv i1 * PE.zero) + vv i2 * PE.zero) + vv i3 * PE.one) = true := by
  decide +kernel

theorem frame_expand (y : V4 QStar) :
    y = addV4 (addV4 (addV4 (smulV4 y.y1 fe1) (smulV4 y.y2 fe2)) (smulV4 y.y3 fe3)) (smulV4 y.y4 fe4) :=
  v4_ext (polyCheck_sound (lookup [y.y1, y.y2, y.y3, y.y4]) c_fexp1)
    (polyCheck_sound (lookup [y.y1, y.y2, y.y3, y.y4]) c_fexp2)
    (polyCheck_sound (lookup [y.y1, y.y2, y.y3, y.y4]) c_fexp3)
    (polyCheck_sound (lookup [y.y1, y.y2, y.y3, y.y4]) c_fexp4)

theorem linV_frame (N : LinV) (y : V4 QStar) :
    N.fn y = addV4 (addV4 (addV4 (smulV4 y.y1 (N.fn fe1)) (smulV4 y.y2 (N.fn fe2))) (smulV4 y.y3 (N.fn fe3)))
      (smulV4 y.y4 (N.fn fe4)) := by
  have e := congrArg N.fn (frame_expand y)
  rw [N.map_add, N.map_add, N.map_add, N.map_smul, N.map_smul, N.map_smul, N.map_smul] at e
  exact e

theorem c_qr1 : polyCheck (qd pd1 pd2 pd3 pd4 (vv i0) (vv i1) (vv i2) (vv i3) PE.one PE.zero PE.zero PE.zero)
    (pd1 * vv i0) = true := by decide +kernel
theorem c_qr2 : polyCheck (qd pd1 pd2 pd3 pd4 (vv i0) (vv i1) (vv i2) (vv i3) PE.zero PE.one PE.zero PE.zero)
    (pd2 * vv i1) = true := by decide +kernel
theorem c_qr3 : polyCheck (qd pd1 pd2 pd3 pd4 (vv i0) (vv i1) (vv i2) (vv i3) PE.zero PE.zero PE.one PE.zero)
    (pd3 * vv i2) = true := by decide +kernel
theorem c_qr4 : polyCheck (qd pd1 pd2 pd3 pd4 (vv i0) (vv i1) (vv i2) (vv i3) PE.zero PE.zero PE.zero PE.one)
    (pd4 * vv i3) = true := by decide +kernel
theorem c_ql1 : polyCheck (qd pd1 pd2 pd3 pd4 PE.one PE.zero PE.zero PE.zero (vv i0) (vv i1) (vv i2) (vv i3))
    (pd1 * vv i0) = true := by decide +kernel
theorem c_ql2 : polyCheck (qd pd1 pd2 pd3 pd4 PE.zero PE.one PE.zero PE.zero (vv i0) (vv i1) (vv i2) (vv i3))
    (pd2 * vv i1) = true := by decide +kernel
theorem c_ql3 : polyCheck (qd pd1 pd2 pd3 pd4 PE.zero PE.zero PE.one PE.zero (vv i0) (vv i1) (vv i2) (vv i3))
    (pd3 * vv i2) = true := by decide +kernel
theorem c_ql4 : polyCheck (qd pd1 pd2 pd3 pd4 PE.zero PE.zero PE.zero PE.one (vv i0) (vv i1) (vv i2) (vv i3))
    (pd4 * vv i3) = true := by decide +kernel

/-- Valuation `v` (0..3) with the parameters at `16..19`. -/
def valQ4 (v : V4 QStar) : TreeN → QStar :=
  lookup [v.y1, v.y2, v.y3, v.y4, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, d1, d2, d3, d4]

theorem qdV_fe1_right (v : V4 QStar) : qdV d1 d2 d3 d4 v fe1 = d1 * v.y1 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_qr1
theorem qdV_fe2_right (v : V4 QStar) : qdV d1 d2 d3 d4 v fe2 = d2 * v.y2 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_qr2
theorem qdV_fe3_right (v : V4 QStar) : qdV d1 d2 d3 d4 v fe3 = d3 * v.y3 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_qr3
theorem qdV_fe4_right (v : V4 QStar) : qdV d1 d2 d3 d4 v fe4 = d4 * v.y4 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_qr4
theorem qdV_fe1_left (v : V4 QStar) : qdV d1 d2 d3 d4 fe1 v = d1 * v.y1 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_ql1
theorem qdV_fe2_left (v : V4 QStar) : qdV d1 d2 d3 d4 fe2 v = d2 * v.y2 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_ql2
theorem qdV_fe3_left (v : V4 QStar) : qdV d1 d2 d3 d4 fe3 v = d3 * v.y3 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_ql3
theorem qdV_fe4_left (v : V4 QStar) : qdV d1 d2 d3 d4 fe4 v = d4 * v.y4 := polyCheck_sound (valQ4 d1 d2 d3 d4 v) c_ql4

theorem solve_lin {d n c : QStar} (hd : d ≠ 𝟘) (h : d * n = c) : n = c * inv d := by
  rw [← h, mul_comm d n, mul_assoc, mul_inv_cancel' hd, mul_one]

theorem diag_zero {d n : QStar} (hd : d ≠ 𝟘) (h : d * n = -(d * n)) : n = 𝟘 := by
  have e := Quat.eq_zero_of_eq_neg h
  have e2 := solve_lin hd e
  rw [zero_mul] at e2
  exact e2

/-- Symbolic data for the inverse: `n₁₂..n₃₄` (0..5), `w₂..w₄` (6..8), `y` (9..12), `d` (13..16). -/
def vn12 : PE := vv i0
def vn13 : PE := vv i1
def vn14 : PE := vv i2
def vn23 : PE := vv i3
def vn24 : PE := vv i4
def vn34 : PE := vv i5
def vw2 : PE := vv i6
def vw3 : PE := vv i7
def vw4 : PE := vv i8
def vy1 : PE := vv i9
def vy2 : PE := vv i10
def vy3 : PE := vv i11
def vy4 : PE := vv i12
def vd1 : PE := vv i13
def vd2 : PE := vv i14
def vd3 : PE := vv i15
def vd4 : PE := vv i16

def bInv : Biv PE := ⟨vn12 * vw2, vn13 * vw3, vn23 * vw3, vn14 * vw4, vn24 * vw4, vn34 * vw4⟩
def yInv : V4 PE := ⟨vy1, vy2, vy3, vy4⟩

theorem c_surjB1 : polyCheck (actG vd1 vd2 vd3 vd4 bInv yInv).y1
    (((vy1 * PE.zero + vy2 * (vn12 * (vd2 * vw2))) + vy3 * (vn13 * (vd3 * vw3))) + vy4 * (vn14 * (vd4 * vw4))) = true := by
  decide +kernel
theorem c_surjB2 : polyCheck (actG vd1 vd2 vd3 vd4 bInv yInv).y2
    (((vy1 * (-(vd1 * vn12) * vw2) + vy2 * PE.zero) + vy3 * (vn23 * (vd3 * vw3))) + vy4 * (vn24 * (vd4 * vw4))) = true := by
  decide +kernel
theorem c_surjB3 : polyCheck (actG vd1 vd2 vd3 vd4 bInv yInv).y3
    (((vy1 * (-(vd1 * vn13) * vw3) + vy2 * (-(vd2 * vn23) * vw3)) + vy3 * PE.zero) + vy4 * (vn34 * (vd4 * vw4))) = true := by
  decide +kernel
theorem c_surjB4 : polyCheck (actG vd1 vd2 vd3 vd4 bInv yInv).y4
    (((vy1 * (-(vd1 * vn14) * vw4) + vy2 * (-(vd2 * vn24) * vw4)) + vy3 * (-(vd3 * vn34) * vw4)) + vy4 * PE.zero) = true := by
  decide +kernel

/-- **Every skew linear operator of the frame space is some `A_B`** (all `dᵢ ≠ 0`), with the explicit
inverse `bivOf`. -/
theorem actG_bivOf (h1 : d1 ≠ 𝟘) (h2 : d2 ≠ 𝟘) (h3 : d3 ≠ 𝟘) (h4 : d4 ≠ 𝟘) {N : LinV}
    (hN : SkewV d1 d2 d3 d4 N) : actL d1 d2 d3 d4 (bivOf d2 d3 d4 N) = N := by
  have sk : ∀ v w, qdV d1 d2 d3 d4 (N.fn v) w = -qdV d1 d2 d3 d4 v (N.fn w) := hN
  have n11 : (N.fn fe1).y1 = 𝟘 := diag_zero h1 (by
    have e := sk fe1 fe1
    rw [qdV_fe1_right, qdV_fe1_left] at e
    exact e)
  have n22 : (N.fn fe2).y2 = 𝟘 := diag_zero h2 (by
    have e := sk fe2 fe2
    rw [qdV_fe2_right, qdV_fe2_left] at e
    exact e)
  have n33 : (N.fn fe3).y3 = 𝟘 := diag_zero h3 (by
    have e := sk fe3 fe3
    rw [qdV_fe3_right, qdV_fe3_left] at e
    exact e)
  have n44 : (N.fn fe4).y4 = 𝟘 := diag_zero h4 (by
    have e := sk fe4 fe4
    rw [qdV_fe4_right, qdV_fe4_left] at e
    exact e)
  have n21 : (N.fn fe1).y2 = -(d1 * (N.fn fe2).y1) * inv d2 := solve_lin h2 (by
    have e := sk fe1 fe2
    rw [qdV_fe2_right, qdV_fe1_left] at e
    exact e)
  have n31 : (N.fn fe1).y3 = -(d1 * (N.fn fe3).y1) * inv d3 := solve_lin h3 (by
    have e := sk fe1 fe3
    rw [qdV_fe3_right, qdV_fe1_left] at e
    exact e)
  have n41 : (N.fn fe1).y4 = -(d1 * (N.fn fe4).y1) * inv d4 := solve_lin h4 (by
    have e := sk fe1 fe4
    rw [qdV_fe4_right, qdV_fe1_left] at e
    exact e)
  have n32 : (N.fn fe2).y3 = -(d2 * (N.fn fe3).y2) * inv d3 := solve_lin h3 (by
    have e := sk fe2 fe3
    rw [qdV_fe3_right, qdV_fe2_left] at e
    exact e)
  have n42 : (N.fn fe2).y4 = -(d2 * (N.fn fe4).y2) * inv d4 := solve_lin h4 (by
    have e := sk fe2 fe4
    rw [qdV_fe4_right, qdV_fe2_left] at e
    exact e)
  have n43 : (N.fn fe3).y4 = -(d3 * (N.fn fe4).y3) * inv d4 := solve_lin h4 (by
    have e := sk fe3 fe4
    rw [qdV_fe4_right, qdV_fe3_left] at e
    exact e)
  apply LinV_ext
  intro y
  show actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y = N.fn y
  rw [linV_frame N y]
  apply v4_ext
  · show (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y1 = ((y.y1 * (N.fn fe1).y1 + y.y2 * (N.fn fe2).y1) +
      y.y3 * (N.fn fe3).y1) + y.y4 * (N.fn fe4).y1
    rw [n11]
    have e : (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y1 = ((y.y1 * 𝟘 + y.y2 * ((N.fn fe2).y1 * (d2 * inv d2))) +
        y.y3 * ((N.fn fe3).y1 * (d3 * inv d3))) + y.y4 * ((N.fn fe4).y1 * (d4 * inv d4)) :=
      polyCheck_sound (lookup [(N.fn fe2).y1, (N.fn fe3).y1, (N.fn fe4).y1, (N.fn fe3).y2, (N.fn fe4).y2,
        (N.fn fe4).y3, inv d2, inv d3, inv d4, y.y1, y.y2, y.y3, y.y4, d1, d2, d3, d4]) c_surjB1
    rw [e, mul_inv_cancel' h2, mul_inv_cancel' h3, mul_inv_cancel' h4, mul_one, mul_one, mul_one]
  · show (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y2 = ((y.y1 * (N.fn fe1).y2 + y.y2 * (N.fn fe2).y2) +
      y.y3 * (N.fn fe3).y2) + y.y4 * (N.fn fe4).y2
    rw [n21, n22]
    have e : (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y2 = ((y.y1 * (-(d1 * (N.fn fe2).y1) * inv d2) + y.y2 * 𝟘) +
        y.y3 * ((N.fn fe3).y2 * (d3 * inv d3))) + y.y4 * ((N.fn fe4).y2 * (d4 * inv d4)) :=
      polyCheck_sound (lookup [(N.fn fe2).y1, (N.fn fe3).y1, (N.fn fe4).y1, (N.fn fe3).y2, (N.fn fe4).y2,
        (N.fn fe4).y3, inv d2, inv d3, inv d4, y.y1, y.y2, y.y3, y.y4, d1, d2, d3, d4]) c_surjB2
    rw [e, mul_inv_cancel' h3, mul_inv_cancel' h4, mul_one, mul_one]
  · show (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y3 = ((y.y1 * (N.fn fe1).y3 + y.y2 * (N.fn fe2).y3) +
      y.y3 * (N.fn fe3).y3) + y.y4 * (N.fn fe4).y3
    rw [n31, n32, n33]
    have e : (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y3 = ((y.y1 * (-(d1 * (N.fn fe3).y1) * inv d3) +
        y.y2 * (-(d2 * (N.fn fe3).y2) * inv d3)) + y.y3 * 𝟘) + y.y4 * ((N.fn fe4).y3 * (d4 * inv d4)) :=
      polyCheck_sound (lookup [(N.fn fe2).y1, (N.fn fe3).y1, (N.fn fe4).y1, (N.fn fe3).y2, (N.fn fe4).y2,
        (N.fn fe4).y3, inv d2, inv d3, inv d4, y.y1, y.y2, y.y3, y.y4, d1, d2, d3, d4]) c_surjB3
    rw [e, mul_inv_cancel' h4, mul_one]
  · show (actG d1 d2 d3 d4 (bivOf d2 d3 d4 N) y).y4 = ((y.y1 * (N.fn fe1).y4 + y.y2 * (N.fn fe2).y4) +
      y.y3 * (N.fn fe3).y4) + y.y4 * (N.fn fe4).y4
    rw [n41, n42, n43, n44]
    exact polyCheck_sound (lookup [(N.fn fe2).y1, (N.fn fe3).y1, (N.fn fe4).y1, (N.fn fe3).y2, (N.fn fe4).y2,
        (N.fn fe4).y3, inv d2, inv d3, inv d4, y.y1, y.y2, y.y3, y.y4, d1, d2, d3, d4]) c_surjB4

theorem c_read12 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.one, PE.zero, PE.zero⟩).y1 (vv i0 * pd2) = true := by
  decide +kernel
theorem c_read13 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.zero, PE.one, PE.zero⟩).y1 (vv i1 * pd3) = true := by
  decide +kernel
theorem c_read23 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.zero, PE.one, PE.zero⟩).y2 (vv i2 * pd3) = true := by
  decide +kernel
theorem c_read14 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.zero, PE.zero, PE.one⟩).y1 (vv i3 * pd4) = true := by
  decide +kernel
theorem c_read24 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.zero, PE.zero, PE.one⟩).y2 (vv i4 * pd4) = true := by
  decide +kernel
theorem c_read34 : polyCheck (actG pd1 pd2 pd3 pd4 sB ⟨PE.zero, PE.zero, PE.zero, PE.one⟩).y3 (vv i5 * pd4) = true := by
  decide +kernel

theorem cancel_inv {b d : QStar} (hd : d ≠ 𝟘) : b * d * inv d = b := by
  rw [mul_assoc, mul_inv_cancel' hd, mul_one]

/-- `bivOf (A_B) = B`: the inverse on the other side, hence **faithfulness**. -/
theorem bivOf_actL (h2 : d2 ≠ 𝟘) (h3 : d3 ≠ 𝟘) (h4 : d4 ≠ 𝟘) (B : Biv QStar) :
    bivOf d2 d3 d4 (actL d1 d2 d3 d4 B) = B := by
  apply biv_ext
  · have e : (actG d1 d2 d3 d4 B fe2).y1 = B.b12 * d2 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read12
    exact (congrArg (· * inv d2) e).trans (cancel_inv h2)
  · have e : (actG d1 d2 d3 d4 B fe3).y1 = B.b13 * d3 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read13
    exact (congrArg (· * inv d3) e).trans (cancel_inv h3)
  · have e : (actG d1 d2 d3 d4 B fe3).y2 = B.b23 * d3 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read23
    exact (congrArg (· * inv d3) e).trans (cancel_inv h3)
  · have e : (actG d1 d2 d3 d4 B fe4).y1 = B.b14 * d4 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read14
    exact (congrArg (· * inv d4) e).trans (cancel_inv h4)
  · have e : (actG d1 d2 d3 d4 B fe4).y2 = B.b24 * d4 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read24
    exact (congrArg (· * inv d4) e).trans (cancel_inv h4)
  · have e : (actG d1 d2 d3 d4 B fe4).y3 = B.b34 * d4 :=
      polyCheck_sound (valBv B (zeroB 𝟘) ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ d1 d2 d3 d4 𝟘 (zeroB 𝟘)) c_read34
    exact (congrArg (· * inv d4) e).trans (cancel_inv h4)

/-- **Faithfulness** of `B ↦ A_B` (nonzero parameters). -/
theorem actL_injective (h2 : d2 ≠ 𝟘) (h3 : d3 ≠ 𝟘) (h4 : d4 ≠ 𝟘) {B C : Biv QStar}
    (h : actL d1 d2 d3 d4 B = actL d1 d2 d3 d4 C) : B = C := by
  rw [← bivOf_actL d1 d2 d3 d4 h2 h3 h4 B, ← bivOf_actL d1 d2 d3 d4 h2 h3 h4 C, h]

/-- **`B ↦ A_B` is a bijection onto the skew operators of the frame space.** -/
theorem actL_bijective (h1 : d1 ≠ 𝟘) (h2 : d2 ≠ 𝟘) (h3 : d3 ≠ 𝟘) (h4 : d4 ≠ 𝟘) :
    (∀ B, SkewV d1 d2 d3 d4 (actL d1 d2 d3 d4 B)) ∧
    (∀ B C, actL d1 d2 d3 d4 B = actL d1 d2 d3 d4 C → B = C) ∧
    (∀ N : LinV, SkewV d1 d2 d3 d4 N → ∃ B, actL d1 d2 d3 d4 B = N) :=
  ⟨actL_skew d1 d2 d3 d4, fun _ _ h => actL_injective d1 d2 d3 d4 h2 h3 h4 h,
   fun N hN => ⟨bivOf d2 d3 d4 N, actG_bivOf d1 d2 d3 d4 h1 h2 h3 h4 hN⟩⟩

end Field


/-! ## The shell model: parameters `(1/2, 1/2, 1/4, 5/4)` and the shell space -/

section ShellModel

abbrev dS1 : QStar := dG1 𝟙 Quat.h2
abbrev dS3 : QStar := dG3 Quat.h2
abbrev dS4 : QStar := dG4 𝟙 Quat.h2

theorem pos_add' {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x + y := lt_trans hx (lt_add_of_pos_right hy)
theorem ne_of_pos' {x : QStar} (h : 𝟘 < x) : x ≠ 𝟘 := fun e => by
  rw [e] at h
  exact lt_irrefl _ h
theorem two_pos' : (𝟘 : QStar) < 𝟙 + 𝟙 := pos_add' zero_lt_one zero_lt_one
theorem h2_pos : 𝟘 < Quat.h2 := inv_pos two_pos'
theorem fiveG_pos : (𝟘 : QStar) < fiveG 𝟙 :=
  pos_add' (pos_add' (pos_add' two_pos' zero_lt_one) zero_lt_one) zero_lt_one
theorem dS1_ne : dS1 ≠ 𝟘 := ne_of_pos' (mul_pos (mul_pos h2_pos h2_pos) two_pos')
theorem dS3_ne : dS3 ≠ 𝟘 := ne_of_pos' (mul_pos h2_pos h2_pos)
theorem dS4_ne : dS4 ≠ 𝟘 := ne_of_pos' (mul_pos (mul_pos h2_pos h2_pos) fiveG_pos)

/-- The bivector Lie bracket of the shell model (structure constants from `I₄ + J₄` in the frame). -/
abbrev bbrS (B C : Biv QStar) : Biv QStar := bbrG dS1 dS1 dS3 dS4 B C
abbrev actSF (B : Biv QStar) (y : V4 QStar) : V4 QStar := actG dS1 dS1 dS3 dS4 B y

/-- Frame coordinates of a shell vector: `φ(a) = vec (frameOf a)`. -/
def frameOf (a : Child four → QStar) : V4 QStar :=
  ⟨a q1 + -a q2, a q3 + -a q4, a q1 + a q2 + -a q3 + -a q4, a q1 + a q2 + a q3 + a q4⟩

theorem phi_eq (a : Child four → QStar) : phi a = vecV 𝟘 (frameOf a) := rfl

/-- The inverse of the frame map. -/
def frameInv (y : V4 QStar) : Child four → QStar := fun d =>
  if d = q1 then y.y1 * Quat.h2 + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)
  else if d = q2 then -(y.y1 * Quat.h2) + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)
  else if d = q3 then y.y2 * Quat.h2 + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)
  else -(y.y2 * Quat.h2) + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)

theorem frameInv_q1 (y : V4 QStar) : frameInv y q1 = y.y1 * Quat.h2 + (y.y3 + y.y4) * (Quat.h2 * Quat.h2) := by
  unfold frameInv
  rw [ite_eq_left rfl]
theorem frameInv_q2 (y : V4 QStar) : frameInv y q2 = -(y.y1 * Quat.h2) + (y.y3 + y.y4) * (Quat.h2 * Quat.h2) := by
  unfold frameInv
  rw [ite_eq_right (by decide), ite_eq_left rfl]
theorem frameInv_q3 (y : V4 QStar) : frameInv y q3 = y.y2 * Quat.h2 + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2) := by
  unfold frameInv
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
theorem frameInv_q4 (y : V4 QStar) : frameInv y q4 = -(y.y2 * Quat.h2) + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2) := by
  unfold frameInv
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- Symbolic: `y` (0..3), `h` (4); `a` (0..3). -/
def vh : PE := vv i4
def fI1 : PE := vv i0 * vh + (vv i2 + vv i3) * (vh * vh)
def fI2 : PE := -(vv i0 * vh) + (vv i2 + vv i3) * (vh * vh)
def fI3 : PE := vv i1 * vh + (-vv i2 + vv i3) * (vh * vh)
def fI4 : PE := -(vv i1 * vh) + (-vv i2 + vv i3) * (vh * vh)

theorem c_ff1 : polyCheck (fI1 + -fI2) (vv i0 * (vh + vh)) = true := by decide +kernel
theorem c_ff2 : polyCheck (fI3 + -fI4) (vv i1 * (vh + vh)) = true := by decide +kernel
theorem c_ff3 : polyCheck (fI1 + fI2 + -fI3 + -fI4) (vv i2 * ((vh + vh) * (vh + vh))) = true := by decide +kernel
theorem c_ff4 : polyCheck (fI1 + fI2 + fI3 + fI4) (vv i3 * ((vh + vh) * (vh + vh))) = true := by decide +kernel

def valFI (y : V4 QStar) : TreeN → QStar := lookup [y.y1, y.y2, y.y3, y.y4, Quat.h2]

/-- `frameOf ∘ frameInv = id`. -/
theorem frameOf_frameInv (y : V4 QStar) : frameOf (frameInv y) = y := by
  apply v4_ext
  · show frameInv y q1 + -frameInv y q2 = y.y1
    rw [frameInv_q1, frameInv_q2]
    have e : (y.y1 * Quat.h2 + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        -(-(y.y1 * Quat.h2) + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) = y.y1 * (Quat.h2 + Quat.h2) :=
      polyCheck_sound (valFI y) c_ff1
    rw [e, Quat.h2_add, mul_one]
  · show frameInv y q3 + -frameInv y q4 = y.y2
    rw [frameInv_q3, frameInv_q4]
    have e : (y.y2 * Quat.h2 + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        -(-(y.y2 * Quat.h2) + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) = y.y2 * (Quat.h2 + Quat.h2) :=
      polyCheck_sound (valFI y) c_ff2
    rw [e, Quat.h2_add, mul_one]
  · show frameInv y q1 + frameInv y q2 + -frameInv y q3 + -frameInv y q4 = y.y3
    rw [frameInv_q1, frameInv_q2, frameInv_q3, frameInv_q4]
    have e : (y.y1 * Quat.h2 + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        (-(y.y1 * Quat.h2) + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        -(y.y2 * Quat.h2 + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        -(-(y.y2 * Quat.h2) + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) =
        y.y3 * ((Quat.h2 + Quat.h2) * (Quat.h2 + Quat.h2)) :=
      polyCheck_sound (valFI y) c_ff3
    rw [e, Quat.h2_add, mul_one, mul_one]
  · show frameInv y q1 + frameInv y q2 + frameInv y q3 + frameInv y q4 = y.y4
    rw [frameInv_q1, frameInv_q2, frameInv_q3, frameInv_q4]
    have e : (y.y1 * Quat.h2 + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        (-(y.y1 * Quat.h2) + (y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        (y.y2 * Quat.h2 + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) +
        (-(y.y2 * Quat.h2) + (-y.y3 + y.y4) * (Quat.h2 * Quat.h2)) =
        y.y4 * ((Quat.h2 + Quat.h2) * (Quat.h2 + Quat.h2)) :=
      polyCheck_sound (valFI y) c_ff4
    rw [e, Quat.h2_add, mul_one, mul_one]

def pa (k : TreeN) : PE := vv k
def gS1 : PE := pa i0 + -pa i1
def gS2 : PE := pa i2 + -pa i3
def gS3 : PE := pa i0 + pa i1 + -pa i2 + -pa i3
def gS4 : PE := pa i0 + pa i1 + pa i2 + pa i3

theorem c_fi1 : polyCheck (gS1 * vh + (gS3 + gS4) * (vh * vh))
    (pa i0 * (vh + (vh + vh) * vh) + pa i1 * (-vh + (vh + vh) * vh)) = true := by decide +kernel
theorem c_fi2 : polyCheck (-(gS1 * vh) + (gS3 + gS4) * (vh * vh))
    (pa i1 * (vh + (vh + vh) * vh) + pa i0 * (-vh + (vh + vh) * vh)) = true := by decide +kernel
theorem c_fi3 : polyCheck (gS2 * vh + (-gS3 + gS4) * (vh * vh))
    (pa i2 * (vh + (vh + vh) * vh) + pa i3 * (-vh + (vh + vh) * vh)) = true := by decide +kernel
theorem c_fi4 : polyCheck (-(gS2 * vh) + (-gS3 + gS4) * (vh * vh))
    (pa i3 * (vh + (vh + vh) * vh) + pa i2 * (-vh + (vh + vh) * vh)) = true := by decide +kernel

theorem half_coeff (u w : QStar) :
    u * (Quat.h2 + (Quat.h2 + Quat.h2) * Quat.h2) + w * (-Quat.h2 + (Quat.h2 + Quat.h2) * Quat.h2) = u := by
  rw [Quat.h2_add, one_mul, Quat.h2_add, neg_add_cancel, mul_one, mul_zero, add_zero]

def valFA (a : Child four → QStar) : TreeN → QStar := lookup [a q1, a q2, a q3, a q4, Quat.h2]

/-- `frameInv ∘ frameOf = id`. -/
theorem frameInv_frameOf (a : Child four → QStar) : frameInv (frameOf a) = a := by
  funext d
  rcases four_cases d with h | h | h | h <;> rw [h]
  · rw [frameInv_q1]
    exact (polyCheck_sound (valFA a) c_fi1).trans (half_coeff _ _)
  · rw [frameInv_q2]
    exact (polyCheck_sound (valFA a) c_fi2).trans (half_coeff _ _)
  · rw [frameInv_q3]
    exact (polyCheck_sound (valFA a) c_fi3).trans (half_coeff _ _)
  · rw [frameInv_q4]
    exact (polyCheck_sound (valFA a) c_fi4).trans (half_coeff _ _)

theorem vecV_injective {v w : V4 QStar} (h : vecV 𝟘 v = vecV 𝟘 w) : v = w := by
  unfold vecV vecG at h
  injection h with h1 h2
  injection h1 with h11 h12
  injection h2 with h21 _
  injection h11 with h111 h112
  injection h12 with h121 _
  injection h21 with h211 _
  injection h111 with _ e1
  injection h112 with e2 _
  injection h121 with e3 _
  injection h211 with e4 _
  exact v4_ext e1 e2 e3 e4

/-- **The vector embedding `φ` is injective.** -/
theorem phi_injective {a b : Child four → QStar} (h : phi a = phi b) : a = b := by
  rw [phi_eq, phi_eq] at h
  have e := vecV_injective h
  rw [← frameInv_frameOf a, ← frameInv_frameOf b, e]

/-- **The infinitesimal action on shell vectors** `actS B = φ⁻¹ ∘ ½ ad_B ∘ φ`. -/
def actS (B : Biv QStar) (a : Child four → QStar) : Child four → QStar := frameInv (actSF B (frameOf a))

theorem c_half_vec : checkC (LB.mul (LB.scal pcs) (LB.add (vecV PE.zero sYv) (vecV PE.zero sYv)))
    (vecV PE.zero ⟨pcs * (vv i12 + vv i12), pcs * (vv i13 + vv i13), pcs * (vv i14 + vv i14),
      pcs * (vv i15 + vv i15)⟩) = true := by decide +kernel

theorem half_vec (y : V4 QStar) : LS.mul (LS.scal Quat.h2) (LS.add (vecV 𝟘 y) (vecV 𝟘 y)) = vecV 𝟘 y := by
  have h := eqC_of_check (valBv (zeroB 𝟘) (zeroB 𝟘) y dS1 dS1 dS3 dS4 Quat.h2 (zeroB 𝟘)) c_half_vec
  rw [evC_mulD, evC_scalD, evC_addD, evC_vecV, evC_vecV, ev_pd1, ev_pd2, ev_pd3, ev_pd4] at h
  have hp : pcs.eval (valBv (zeroB 𝟘) (zeroB 𝟘) y dS1 dS1 dS3 dS4 Quat.h2 (zeroB 𝟘)) = Quat.h2 := rfl
  rw [hp, evV_sYv] at h
  refine h.trans (congrArg (vecV 𝟘) ?_)
  exact v4_ext (Quat.h2_double y.y1) (Quat.h2_double y.y2) (Quat.h2_double y.y3) (Quat.h2_double y.y4)

/-- **The commutator `½ (B φ(a) − φ(a) B)` lies in the embedded vector space**, namely it is
`φ (actS B a)`. -/
theorem phi_actS (B : Biv QStar) (a : Child four → QStar) :
    phi (actS B a) = LS.mul (LS.scal Quat.h2) (LS.add (LS.mul (bivC 𝟘 B) (phi a)) (LS.neg (LS.mul (phi a) (bivC 𝟘 B)))) := by
  rw [phi_eq, phi_eq, biv_vec_comm, half_vec]
  unfold actS
  rw [frameOf_frameInv]

/-- Uniqueness: the vector-valued map is well defined. -/
theorem actS_unique (B : Biv QStar) (a a' : Child four → QStar)
    (h : phi a' = LS.mul (LS.scal Quat.h2) (LS.add (LS.mul (bivC 𝟘 B) (phi a)) (LS.neg (LS.mul (phi a) (bivC 𝟘 B))))) :
    a' = actS B a := phi_injective (h.trans (phi_actS B a).symm)

/-- **`gramQuad`-skewness** of `actS B` on the shell space. -/
theorem actS_skew (B : Biv QStar) (a b : Child four → QStar) :
    gramQuad (actS B a) b = -gramQuad a (actS B b) := by
  rw [← shell_qd, ← shell_qd]
  show qdV dS1 dS1 dS3 dS4 (frameOf (actS B a)) (frameOf b) = -qdV dS1 dS1 dS3 dS4 (frameOf a) (frameOf (actS B b))
  unfold actS
  rw [frameOf_frameInv, frameOf_frameInv]
  exact actG_skew dS1 dS1 dS3 dS4 B (frameOf a) (frameOf b)

/-- Pointwise difference of shell vectors. -/
def subS (f g : Child four → QStar) : Child four → QStar := fun d => f d + -g d

/-- Pointwise sum and scaling of shell vectors. -/
def addS (f g : Child four → QStar) : Child four → QStar := fun d => f d + g d
def smulS (c : QStar) (f : Child four → QStar) : Child four → QStar := fun d => c * f d

theorem frameOf_injective {f g : Child four → QStar} (h : frameOf f = frameOf g) : f = g := by
  rw [← frameInv_frameOf f, ← frameInv_frameOf g, h]

def valFG (f g : Child four → QStar) (c : QStar) : TreeN → QStar :=
  lookup [f q1, f q2, f q3, f q4, g q1, g q2, g q3, g q4, c]

theorem c_fsub1 : polyCheck ((vv i0 + -vv i4) + -(vv i1 + -vv i5)) ((vv i0 + -vv i1) + -(vv i4 + -vv i5)) = true := by
  decide +kernel
theorem c_fsub2 : polyCheck ((vv i2 + -vv i6) + -(vv i3 + -vv i7)) ((vv i2 + -vv i3) + -(vv i6 + -vv i7)) = true := by
  decide +kernel
theorem c_fsub3 : polyCheck ((vv i0 + -vv i4) + (vv i1 + -vv i5) + -(vv i2 + -vv i6) + -(vv i3 + -vv i7))
    ((vv i0 + vv i1 + -vv i2 + -vv i3) + -(vv i4 + vv i5 + -vv i6 + -vv i7)) = true := by decide +kernel
theorem c_fsub4 : polyCheck ((vv i0 + -vv i4) + (vv i1 + -vv i5) + (vv i2 + -vv i6) + (vv i3 + -vv i7))
    ((vv i0 + vv i1 + vv i2 + vv i3) + -(vv i4 + vv i5 + vv i6 + vv i7)) = true := by decide +kernel

theorem frameOf_subS (f g : Child four → QStar) :
    frameOf (subS f g) = addV4 (frameOf f) (negV4 (frameOf g)) :=
  v4_ext (polyCheck_sound (valFG f g 𝟘) c_fsub1) (polyCheck_sound (valFG f g 𝟘) c_fsub2)
    (polyCheck_sound (valFG f g 𝟘) c_fsub3) (polyCheck_sound (valFG f g 𝟘) c_fsub4)

theorem c_fadd1 : polyCheck ((vv i0 + vv i4) + -(vv i1 + vv i5)) ((vv i0 + -vv i1) + (vv i4 + -vv i5)) = true := by
  decide +kernel
theorem c_fadd2 : polyCheck ((vv i2 + vv i6) + -(vv i3 + vv i7)) ((vv i2 + -vv i3) + (vv i6 + -vv i7)) = true := by
  decide +kernel
theorem c_fadd3 : polyCheck ((vv i0 + vv i4) + (vv i1 + vv i5) + -(vv i2 + vv i6) + -(vv i3 + vv i7))
    ((vv i0 + vv i1 + -vv i2 + -vv i3) + (vv i4 + vv i5 + -vv i6 + -vv i7)) = true := by decide +kernel
theorem c_fadd4 : polyCheck ((vv i0 + vv i4) + (vv i1 + vv i5) + (vv i2 + vv i6) + (vv i3 + vv i7))
    ((vv i0 + vv i1 + vv i2 + vv i3) + (vv i4 + vv i5 + vv i6 + vv i7)) = true := by decide +kernel

theorem frameOf_addS (f g : Child four → QStar) :
    frameOf (addS f g) = addV4 (frameOf f) (frameOf g) :=
  v4_ext (polyCheck_sound (valFG f g 𝟘) c_fadd1) (polyCheck_sound (valFG f g 𝟘) c_fadd2)
    (polyCheck_sound (valFG f g 𝟘) c_fadd3) (polyCheck_sound (valFG f g 𝟘) c_fadd4)

theorem c_fsm1 : polyCheck (vv i8 * vv i0 + -(vv i8 * vv i1)) (vv i8 * (vv i0 + -vv i1)) = true := by decide +kernel
theorem c_fsm2 : polyCheck (vv i8 * vv i2 + -(vv i8 * vv i3)) (vv i8 * (vv i2 + -vv i3)) = true := by decide +kernel
theorem c_fsm3 : polyCheck (vv i8 * vv i0 + vv i8 * vv i1 + -(vv i8 * vv i2) + -(vv i8 * vv i3))
    (vv i8 * (vv i0 + vv i1 + -vv i2 + -vv i3)) = true := by decide +kernel
theorem c_fsm4 : polyCheck (vv i8 * vv i0 + vv i8 * vv i1 + vv i8 * vv i2 + vv i8 * vv i3)
    (vv i8 * (vv i0 + vv i1 + vv i2 + vv i3)) = true := by decide +kernel

theorem frameOf_smulS (c : QStar) (f : Child four → QStar) :
    frameOf (smulS c f) = smulV4 c (frameOf f) :=
  v4_ext (polyCheck_sound (valFG f f c) c_fsm1) (polyCheck_sound (valFG f f c) c_fsm2)
    (polyCheck_sound (valFG f f c) c_fsm3) (polyCheck_sound (valFG f f c) c_fsm4)

theorem frameInv_addV4 (y z : V4 QStar) : frameInv (addV4 y z) = addS (frameInv y) (frameInv z) := by
  apply frameOf_injective
  rw [frameOf_addS, frameOf_frameInv, frameOf_frameInv, frameOf_frameInv]

theorem frameInv_smulV4 (c : QStar) (y : V4 QStar) : frameInv (smulV4 c y) = smulS c (frameInv y) := by
  apply frameOf_injective
  rw [frameOf_smulS, frameOf_frameInv, frameOf_frameInv]

/-- **Shell Lie homomorphism** (`½ ad` convention): `A_{[B,C]_½} = A_B A_C − A_C A_B` on shell vectors. -/
theorem actS_bbr (B C : Biv QStar) (a : Child four → QStar) :
    actS (bbrS B C) a = subS (actS B (actS C a)) (actS C (actS B a)) := by
  apply frameOf_injective
  rw [frameOf_subS]
  unfold actS
  rw [frameOf_frameInv, frameOf_frameInv, frameOf_frameInv, frameOf_frameInv, frameOf_frameInv]
  exact actG_bbr dS1 dS1 dS3 dS4 B C (frameOf a)

theorem frameOf_actS (B : Biv QStar) (y : V4 QStar) : frameOf (actS B (frameInv y)) = actSF B y := by
  unfold actS
  rw [frameOf_frameInv, frameOf_frameInv]

/-- **Faithfulness** of the shell action `B ↦ actS B`. -/
theorem actS_injective {B C : Biv QStar} (h : ∀ a, actS B a = actS C a) : B = C := by
  apply actL_injective dS1 dS1 dS3 dS4 dS1_ne dS3_ne dS4_ne
  apply LinV_ext
  intro y
  show actSF B y = actSF C y
  rw [← frameOf_actS, ← frameOf_actS, h]

/-- A `QStar`-linear endomorphism of the shell space `Child four → QStar`. -/
structure LinS where
  fn : (Child four → QStar) → (Child four → QStar)
  map_add : ∀ f g, fn (addS f g) = addS (fn f) (fn g)
  map_smul : ∀ c f, fn (smulS c f) = smulS c (fn f)

/-- `gramQuad`-skewness. -/
def SkewS (N : LinS) : Prop := ∀ a b, gramQuad (N.fn a) b = -gramQuad a (N.fn b)

/-- Transport of a shell endomorphism to the frame space. -/
def toFrame (N : LinS) : LinV where
  fn := fun y => frameOf (N.fn (frameInv y))
  map_add := fun v w => by
    rw [frameInv_addV4, N.map_add, frameOf_addS]
  map_smul := fun c v => by
    rw [frameInv_smulV4, N.map_smul, frameOf_smulS]

theorem qdV_frameOf (a b : Child four → QStar) : qdV dS1 dS1 dS3 dS4 (frameOf a) (frameOf b) = gramQuad a b :=
  shell_qd a b

theorem toFrame_skew {N : LinS} (hN : SkewS N) : SkewV dS1 dS1 dS3 dS4 (toFrame N) := by
  intro v w
  have h := hN (frameInv v) (frameInv w)
  rw [← qdV_frameOf, ← qdV_frameOf, frameOf_frameInv, frameOf_frameInv] at h
  exact h

/-- **Surjectivity onto `so(gramQuad)`**: every `gramQuad`-skew linear endomorphism of the shell space
is `actS B` for the explicit bivector `B = bivOf (toFrame N)`. -/
theorem actS_surjective {N : LinS} (hN : SkewS N) :
    ∀ a, actS (bivOf dS1 dS3 dS4 (toFrame N)) a = N.fn a := by
  intro a
  have h := actG_bivOf dS1 dS1 dS3 dS4 dS1_ne dS1_ne dS3_ne dS4_ne (toFrame_skew hN)
  unfold actS
  have e := congrArg (fun M : LinV => M.fn (frameOf a)) h
  show frameInv (actG dS1 dS1 dS3 dS4 _ (frameOf a)) = N.fn a
  refine (congrArg frameInv e).trans ?_
  show frameInv (frameOf (N.fn (frameInv (frameOf a)))) = N.fn a
  rw [frameInv_frameOf, frameInv_frameOf]

end ShellModel

end Cliff
end LocalStar
end
