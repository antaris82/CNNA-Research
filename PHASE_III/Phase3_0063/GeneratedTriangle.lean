import Phase3_0062.LineHolonomyWitness
import Phase3_0011.GlobalMatrixUnits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "M" => p3kGlobalMatrixExpr o b x ρ
local notation "n0" => TreeN.zero
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ n2)
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "B₃" => p3blBargmann o b x ρ

def p3bmTriangleExpr (j : TreeN) (a : TreeR QStar) : R181ResponseExpr :=
  .scale a (.sum (M n0 n0) (M j n0))

theorem p3bm_triangle_expr_eval (j : TreeN) (a : TreeR QStar) :
    r181ResponseEval o (p3bmTriangleExpr o b x ρ j a) (R (u n0)) = R (Aₛ a (A₊ (u n0) (u j))) := by
  change omegaHaarCompletion_scale o a (omegaHaarCompletion_add o
    (r181ResponseEval o (M n0 n0) (R (u n0))) (r181ResponseEval o (M j n0) (R (u n0)))) = _
  rw [p3k_global_matrix_realized,p3k_global_matrix_realized,p3k_matrix_unit_on_unit,p3k_matrix_unit_on_unit,
    p3h_pair_realize_scale,p3h_pair_realize_add]

theorem p3bm_response_triangle (a : TreeR QStar) :
    ∃ B F : V,
      r181ResponseEval o (p3bmTriangleExpr o b x ρ n2 a) (R (u n0)) = R B ∧
      r181ResponseEval o (p3bmTriangleExpr o b x ρ n3 a) (R (u n0)) = R F ∧
      B₃ (u n0) B F = (a*((a*a)*a),a*((a*a)*a)) := by
  exact ⟨Aₛ a (A₊ (u n0) (u n2)),Aₛ a (A₊ (u n0) (u n3)),
    p3bm_triangle_expr_eval o b x ρ n2 a,p3bm_triangle_expr_eval o b x ρ n3 a,p3bl_frame_triangle o b x ρ a⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bmTriangleExpr
#print axioms LocalStar.Rootless.p3bm_triangle_expr_eval
#print axioms LocalStar.Rootless.p3bm_response_triangle

-- CL-38 (claim e12027a8f03348beba356e5d86b662b3): accepted candidate UnitTrianglePhase.lean, body verbatim (import line omitted).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ n0)
local notation "n2" => (TreeN.succ n1)
local notation "n3" => (TreeN.succ n2)
local notation "half" => (TreeR.ofQ (eps (K := QStar) n1))
local notation "quarter" => (TreeR.ofQ (eps (K := QStar) n2))
local notation "eighth" => (TreeR.ofQ (eps (K := QStar) n3))
local notation "r" => (r84C_sqrtR half)

private theorem half_pos : (𝟘 : F) < half := by
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (eps_pos _)

private theorem root_square : r * r = half :=
  r84C_sqrtR_square _ (TreeR.le_of_lt half_pos)

private theorem half_square : half * half = quarter := by
  rw [← TreeR.ofQ_mul, ← eps_add, show n1 + n1 = n2 by decide]

private theorem loop_energy_value : quarter * quarter + quarter * quarter = eighth := by
  have hh : quarter * quarter = TreeR.ofQ (eps (K := QStar) (TreeN.succ n3)) := by
    rw [← TreeR.ofQ_mul, ← eps_add, show n2 + n2 = TreeN.succ n3 by decide]
  rw [hh, ← TreeR.ofQ_add, eps_succ_add]

private theorem root_pos : (𝟘 : F) < r := by
  cases lt_cotrans r half_pos with
  | inl hp => exact hp
  | inr h =>
    have h1 := TreeR.mul_le_mul_of_nonneg_left (r84C_sqrtR_nonneg half) (TreeR.le_of_lt h)
    have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt half_pos) (TreeR.le_of_lt h)
    rw [mul_comm half r] at h2
    have hh := TreeR.le_trans h1 h2
    rw [root_square, half_square] at hh
    exact False.elim (TreeR.not_lt_of_le hh (TreeR.ofQ_lt_ofQ (eps_succ_lt n1)))

def cl38TrianglePhase : r173RotationCoord := (r, r)
def cl38TriangleAttenuation : F := half * r

theorem cl38_triangle_phase_unit : r173RotationUnit cl38TrianglePhase := by
  change r*r + r*r = 𝟙
  rw [root_square, ← TreeR.ofQ_add, eps_succ_add, eps_zero, TreeR.ofQ_one]

theorem cl38_triangle_attenuation_pos : (𝟘 : F) < cl38TriangleAttenuation :=
  TreeR.mul_pos half_pos root_pos

theorem cl38_triangle_attenuation_square :
    cl38TriangleAttenuation * cl38TriangleAttenuation = eighth := by
  have h : cl38TriangleAttenuation * cl38TriangleAttenuation = half * (half * (r*r)) := by
    unfold cl38TriangleAttenuation
    rw [mul_mul_mul_comm, mul_assoc]
  rw [h, root_square, ← mul_assoc, half_square, ← TreeR.ofQ_mul, ← eps_add, show n2 + n1 = n3 by decide]

theorem cl38_triangle_attenuation_eq_sqrt :
    cl38TriangleAttenuation = r84C_sqrtR eighth := by
  apply r84C_sqrtR_unique
  · rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (eps_nonneg _)
  · exact TreeR.le_of_lt cl38_triangle_attenuation_pos
  · exact cl38_triangle_attenuation_square

private theorem triangle_factor :
    r173RotationMul (cl38TriangleAttenuation, 𝟘) cl38TrianglePhase = (quarter, quarter) := by
  have h : cl38TriangleAttenuation * r = quarter := by
    unfold cl38TriangleAttenuation
    rw [mul_assoc, root_square, half_square]
  apply Prod.ext
  · change cl38TriangleAttenuation * r + -(𝟘*r) = quarter
    rw [zero_mul, neg_zero, add_zero, h]
  · change 𝟘*r + cl38TriangleAttenuation * r = quarter
    rw [zero_mul, zero_add, h]

theorem cl38_triangle_phase_unique (z : r173RotationCoord)
    (hz : r173RotationMul (cl38TriangleAttenuation, 𝟘) z = (quarter, quarter)) :
    z = cl38TrianglePhase := by
  have he := hz.trans triangle_factor.symm
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [r173RotationMul, zero_mul, neg_zero, add_zero, zero_add] at h1 h2
  have ha : RApart cl38TriangleAttenuation 𝟘 := Or.inr cl38_triangle_attenuation_pos
  exact Prod.ext (mul_left_cancel_of_apart ha h1) (mul_left_cancel_of_apart ha h2)

section

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "B" => p3blBargmann o b x ρ
local notation "P" => p3arLineProject o b x ρ

def cl38TriangleLeg (j : TreeN) : V :=
  p3hPairScale o b x ρ r (p3hPairAdd o b x ρ (u n0) (u j))

local notation "L" => cl38TriangleLeg o b x ρ

private theorem leg_unit (j : TreeN) (hn : n0 ≠ j) : E (L j) (L j) = 𝟙 := by
  unfold cl38TriangleLeg
  rw [p3m_pair_scale_left, p3h_pair_E_scale_right, ← mul_assoc,
    p3ak_orthogonal_energy_add o b x ρ _ _ (p3au_unit_cross o b x ρ _ _ hn),
    p3i_pair_unit_energy, p3i_pair_unit_energy]
  change (r*r)*(𝟙+𝟙) = 𝟙
  rw [root_square, left_distrib, mul_one, ← TreeR.ofQ_add, eps_succ_add, eps_zero, TreeR.ofQ_one]

theorem cl38_generated_triangle_units :
    E (u n0) (u n0) = 𝟙 ∧ E (L n2) (L n2) = 𝟙 ∧ E (L n3) (L n3) = 𝟙 :=
  ⟨p3i_pair_unit_energy o b x ρ n0, leg_unit o b x ρ _ (by decide), leg_unit o b x ρ _ (by decide)⟩

theorem cl38_generated_triangle_eval (j : TreeN) :
    r181ResponseEval o (p3bmTriangleExpr o b x ρ j r) (R (u n0)) = R (L j) :=
  p3bm_triangle_expr_eval o b x ρ j r

theorem cl38_generated_triangle_bargmann :
    B (u n0) (L n2) (L n3) = (quarter, quarter) := by
  unfold cl38TriangleLeg
  rw [p3bl_frame_triangle, mul_left_comm r (r*r) r, root_square, half_square]

theorem cl38_generated_triangle_phase :
    B (u n0) (L n2) (L n3) =
      r173RotationMul (cl38TriangleAttenuation, 𝟘) cl38TrianglePhase :=
  (cl38_generated_triangle_bargmann o b x ρ).trans triangle_factor.symm

theorem cl38_generated_triangle_loop_read :
    p3hHermitian o b x ρ (u n0) (P (u n0) (P (L n2) (P (L n3) (u n0)))) =
      (quarter, quarter) := by
  rw [p3bl_line_loop_read _ _ _ _ _ _ _ (p3i_pair_unit_energy o b x ρ n0),
    cl38_generated_triangle_bargmann]

theorem cl38_generated_triangle_energy :
    E (P (u n0) (P (L n2) (P (L n3) (u n0))))
      (P (u n0) (P (L n2) (P (L n3) (u n0)))) = eighth := by
  rw [p3bl_line_loop_energy _ _ _ _ _ _ _ (p3i_pair_unit_energy o b x ρ n0),
    cl38_generated_triangle_bargmann]
  exact loop_energy_value

end
end LocalStar.Rootless
