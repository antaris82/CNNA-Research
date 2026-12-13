-- R61C (Claude): finite Lagrange identity for `SComplex.sumRL` and the
-- unconditional Cauchy–Schwarz inequality for the named Haar pairing.
-- Section 2 is the R60 transfer candidate verbatim; section 3 discharges its
-- explicit finite hypothesis.  No division, no square root, no choice.
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G0j33LimitGradientEnergyBound
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

/-! ### 1. Finite Lagrange identity on lists -/

section Lagrange

open PolyId

def r61C_Y0 : PE := PE.var TreeN.zero
def r61C_Y1 : PE := PE.var (TreeN.succ TreeN.zero)
def r61C_Y2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
def r61C_Y3 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
def r61C_Y4 : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
def r61C_Y5 : PE :=
  PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))

/-- Certificate: expansion of one Lagrange square
`(a·g + -(f·b))² = a²g² + (b²f² + (-(ab·fg) + -(ab·fg)))`. -/
theorem r61C_c_term :
    polyCheck
      ((r61C_Y0 * r61C_Y3 + -(r61C_Y2 * r61C_Y1)) * (r61C_Y0 * r61C_Y3 + -(r61C_Y2 * r61C_Y1)))
      ((r61C_Y0 * r61C_Y0) * (r61C_Y3 * r61C_Y3) +
        ((r61C_Y1 * r61C_Y1) * (r61C_Y2 * r61C_Y2) +
          (-((r61C_Y0 * r61C_Y1) * (r61C_Y2 * r61C_Y3)) +
            -((r61C_Y0 * r61C_Y1) * (r61C_Y2 * r61C_Y3))))) = true := by
  decide +kernel

/-- Certificate: the Lagrange step identity in the six atoms `a b A B C L`. -/
theorem r61C_c_step :
    polyCheck
      ((r61C_Y0 * r61C_Y1 + r61C_Y4) * (r61C_Y0 * r61C_Y1 + r61C_Y4) +
        (r61C_Y5 + ((r61C_Y0 * r61C_Y0) * r61C_Y3 +
          ((r61C_Y1 * r61C_Y1) * r61C_Y2 +
            (-((r61C_Y0 * r61C_Y1) * r61C_Y4) + -((r61C_Y0 * r61C_Y1) * r61C_Y4))))))
      ((r61C_Y0 * r61C_Y0 + r61C_Y2) * (r61C_Y1 * r61C_Y1 + r61C_Y3) +
        ((r61C_Y4 * r61C_Y4 + r61C_Y5) + -(r61C_Y2 * r61C_Y3))) = true := by
  decide +kernel

theorem r61C_id_term {K : Type} [CRing K] (a b x y : K) :
    (a * y + -(x * b)) * (a * y + -(x * b)) =
      (a * a) * (y * y) + ((b * b) * (x * x) + (-((a * b) * (x * y)) + -((a * b) * (x * y)))) :=
  polyCheck_sound (lookup [a, b, x, y]) r61C_c_term

theorem r61C_id_step {K : Type} [CRing K] (a b A B C L : K) :
    (a * b + C) * (a * b + C) +
        (L + ((a * a) * B + ((b * b) * A + (-((a * b) * C) + -((a * b) * C))))) =
      (a * a + A) * (b * b + B) + ((C * C + L) + -(A * B)) :=
  polyCheck_sound (lookup [a, b, A, B, C, L]) r61C_c_step

end Lagrange

/-- The Lagrange remainder `Σ_{i<j} (f_i g_j - f_j g_i)²`, defined by recursion on the list. -/
def r61C_lagR {α : Type} (f g : α → TreeR QStar) : List α → TreeR QStar
  | [] => 𝟘
  | x :: l => r61C_lagR f g l +
      SComplex.sumRL l (fun y => (f x * g y + -(f y * g x)) * (f x * g y + -(f y * g x)))

theorem r61C_lagR_nonneg {α : Type} (f g : α → TreeR QStar) :
    (l : List α) → (𝟘 : TreeR QStar) ≤ r61C_lagR f g l
  | [] => TreeR.le_refl _
  | x :: l => by
      have h1 := r61C_lagR_nonneg f g l
      have h2 : (𝟘 : TreeR QStar) ≤
          SComplex.sumRL l (fun y => (f x * g y + -(f y * g x)) * (f x * g y + -(f y * g x))) :=
        SComplex.sumRL_nonneg l (fun y _ => omegaReal_square_nonneg _)
      have h := TreeR.add_le_add h1 h2
      rw [zero_add] at h
      exact h

theorem r61C_lagrange_sum {α : Type} (f g : α → TreeR QStar) (x : α) (l : List α) :
    SComplex.sumRL l (fun y => (f x * g y + -(f y * g x)) * (f x * g y + -(f y * g x))) =
      (f x * f x) * SComplex.sumRL l (fun y => g y * g y) +
        ((g x * g x) * SComplex.sumRL l (fun y => f y * f y) +
          (-((f x * g x) * SComplex.sumRL l (fun y => f y * g y)) +
            -((f x * g x) * SComplex.sumRL l (fun y => f y * g y)))) := by
  rw [SComplex.sumRL_congr l (fun y _ => r61C_id_term (f x) (g x) (f y) (g y))]
  rw [SComplex.sumRL_add, SComplex.sumRL_add, SComplex.sumRL_add,
    SComplex.sumRL_neg, SComplex.sumRL_mul_left, SComplex.sumRL_mul_left,
    SComplex.sumRL_mul_left]

/-- **Finite Lagrange identity** for arbitrary lists (repetitions allowed):
`(Σ fg)² + Σ_{i<j}(f_i g_j - f_j g_i)² = (Σ f²)(Σ g²)`. -/
theorem r61C_lagrange {α : Type} (f g : α → TreeR QStar) :
    (l : List α) →
      SComplex.sumRL l (fun y => f y * g y) * SComplex.sumRL l (fun y => f y * g y) +
          r61C_lagR f g l =
        SComplex.sumRL l (fun y => f y * f y) * SComplex.sumRL l (fun y => g y * g y)
  | [] => by
      change (𝟘 : TreeR QStar) * 𝟘 + 𝟘 = 𝟘 * 𝟘
      rw [add_zero]
  | x :: l => by
      have ih := r61C_lagrange f g l
      change (f x * g x + SComplex.sumRL l (fun y => f y * g y)) *
            (f x * g x + SComplex.sumRL l (fun y => f y * g y)) +
          (r61C_lagR f g l +
            SComplex.sumRL l (fun y => (f x * g y + -(f y * g x)) * (f x * g y + -(f y * g x)))) =
        (f x * f x + SComplex.sumRL l (fun y => f y * f y)) *
          (g x * g x + SComplex.sumRL l (fun y => g y * g y))
      rw [r61C_lagrange_sum, r61C_id_step, ih, add_neg_cancel, add_zero]

/-- **Finite Cauchy–Schwarz** for `SComplex.sumRL`, without inverses or roots. -/
theorem r61C_sumRL_cauchySchwarz {α : Type} (f g : α → TreeR QStar) (l : List α) :
    SComplex.sumRL l (fun y => f y * g y) * SComplex.sumRL l (fun y => f y * g y) ≤
      SComplex.sumRL l (fun y => f y * f y) * SComplex.sumRL l (fun y => g y * g y) := by
  rw [← r61C_lagrange f g l]
  have h := TreeR.add_le_add_left
    (SComplex.sumRL l (fun y => f y * g y) * SComplex.sumRL l (fun y => f y * g y))
    (r61C_lagR_nonneg f g l)
  rw [add_zero] at h
  exact h

/-! ### 2. R60 transfer candidate (verbatim) -/

theorem r60_haarPair_square_le_energyProduct_of_finite
    (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (hF : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      omegaRealPrimitiveCross F
        (omegaHaarNamedEnergyCompletion_pinned p A).potential
        (omegaHaarNamedEnergyCompletion_pinned p B).potential *
      omegaRealPrimitiveCross F
        (omegaHaarNamedEnergyCompletion_pinned p A).potential
        (omegaHaarNamedEnergyCompletion_pinned p B).potential ≤
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p A).potential F *
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p B).potential F) :
    omegaHaarCompletion_pair p A B * omegaHaarCompletion_pair p A B ≤
      omegaHaarCompletion_energy p A * omegaHaarCompletion_energy p B := by
  apply omegaConverges_le_of_pointwise
    (fun n =>
      omegaRealPrimitiveCross (omegaEdgeExhaustion n)
        (omegaHaarNamedEnergyCompletion_pinned p A).potential
        (omegaHaarNamedEnergyCompletion_pinned p B).potential *
      omegaRealPrimitiveCross (omegaEdgeExhaustion n)
        (omegaHaarNamedEnergyCompletion_pinned p A).potential
        (omegaHaarNamedEnergyCompletion_pinned p B).potential)
    (fun n =>
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p A).potential
        (omegaEdgeExhaustion n) *
      omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p B).potential
        (omegaEdgeExhaustion n))
  · exact TreeR.converges_mul
      (omegaHaarCompletion_pair_converges p A B)
      (omegaHaarCompletion_pair_converges p A B)
  · exact TreeR.converges_mul
      (omegaHaarCompletion_exhaustion_converges p A)
      (omegaHaarCompletion_exhaustion_converges p B)
  · intro n
    exact hF (omegaEdgeExhaustion n)

/-! ### 3. Discharge: unconditional Cauchy–Schwarz for the named Haar pairing -/

/-- Finite Cauchy–Schwarz for the primitive cross energy on every edge list. -/
theorem r61C_primitiveCross_cauchySchwarz
    (F : List (OmegaOrientedEdge TreeN.zero)) (U V : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealPrimitiveCross F U V * omegaRealPrimitiveCross F U V ≤
      omegaRealEnergyOn U F * omegaRealEnergyOn V F :=
  r61C_sumRL_cauchySchwarz (omegaRealEdgeDrop U) (omegaRealEdgeDrop V) F

/-- **Cauchy–Schwarz on the named Haar completion**:
`⟨A,B⟩² ≤ ⟨A,A⟩⟨B,B⟩`, with no extra hypothesis. -/
theorem r61C_haarPair_cauchySchwarz
    (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A B * omegaHaarCompletion_pair p A B ≤
      omegaHaarCompletion_pair p A A * omegaHaarCompletion_pair p B B := by
  rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self]
  exact r60_haarPair_square_le_energyProduct_of_finite p A B
    (fun F => r61C_primitiveCross_cauchySchwarz F _ _)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r61C_lagR_nonneg
#print axioms LocalStar.Rootless.r61C_lagrange
#print axioms LocalStar.Rootless.r61C_sumRL_cauchySchwarz
#print axioms LocalStar.Rootless.r60_haarPair_square_le_energyProduct_of_finite
#print axioms LocalStar.Rootless.r61C_primitiveCross_cauchySchwarz
#print axioms LocalStar.Rootless.r61C_haarPair_cauchySchwarz
