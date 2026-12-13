import Phase3_0020.EnergyRigidity
import Phase3_0047.ResponseGeometryBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o p : OmegaNode TreeN.zero) (b d : TreeN) (x : Child (r248Arity b)) (y : Child (r248Arity d))
  (ρ : R248Word b) (τ : R248Word d)
local notation "V" => P3hPairSpace o b x ρ
local notation "W" => P3hPairSpace p d y τ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "c'" => p3iPairCoefficient p d y τ
local notation "R" => p3hPairRealize o b x ρ
local notation "R'" => p3hPairRealize p d y τ
local notation "E" => p3hPairE o b x ρ
local notation "E'" => p3hPairE p d y τ

def p3bkChartTransport : V → W :=
  Quotient.lift (fun A => p3hPairClass p d y τ A) (by
    intro A B he
    apply Quotient.sound
    exact p3g_block_limit_congr p d y τ A B (p3g_block_limit_injective_classes o b x ρ A B he))

local notation "F" => p3bkChartTransport o p b d x y ρ τ

theorem p3bk_chart_coeff (A : V) (i : TreeN) : c' (F A) i = c A i := by
  induction A using Quotient.ind with
  | _ a =>
    change omegaHaarCompletion_pair p (p3fUnitIncrement p d (y::τ) i) (p3gBlockLimit p d y τ a) =
      omegaHaarCompletion_pair o (p3fUnitIncrement o b (x::ρ) i) (p3gBlockLimit o b x ρ a)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient]

theorem p3bk_chart_add (A B : V) : F (p3hPairAdd o b x ρ A B) = p3hPairAdd p d y τ (F A) (F B) := by
  apply p3h_pair_coefficient_ext p d y τ
  intro i
  change c' (F (p3hPairAdd o b x ρ A B)) i = c' (p3hPairAdd p d y τ (F A) (F B)) i
  rw [p3bk_chart_coeff o p b d x y ρ τ (p3hPairAdd o b x ρ A B) i,
    p3i_coeff_add,p3i_coeff_add,p3bk_chart_coeff o p b d x y ρ τ A i,p3bk_chart_coeff o p b d x y ρ τ B i]

theorem p3bk_chart_J (A : V) : F (p3hPairJ o b x ρ A) = p3hPairJ p d y τ (F A) := by
  induction A using Quotient.ind with
  | _ a => rfl

theorem p3bk_chart_energy (A : V) : E' (F A) (F A) = E A A := by
  have ha := p3t_even_square_limit o b x ρ A
  have hb := p3t_even_square_limit p d y τ (F A)
  have he : c' (F A) = c A := funext (p3bk_chart_coeff o p b d x y ρ τ A)
  rw [he] at hb
  exact TreeR.limit_unique hb ha

theorem p3bk_chart_pair (A B : V) : E' (F A) (F B) = E A B := by
  have en (U : V) : omegaHaarCompletion_energy p (R' (F U)) = omegaHaarCompletion_energy o (R U) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact p3bk_chart_energy o p b d x y ρ τ U
  unfold p3hPairE omegaHaarCompletion_pair
  rw [← p3h_pair_realize_add,← p3bk_chart_add,en,en,en,p3h_pair_realize_add]

theorem p3bk_chart_inverse (A : V) : p3bkChartTransport p o d b y x τ ρ (F A) = A := by
  induction A using Quotient.ind with
  | _ a => rfl

theorem p3bk_chart_comp (z : OmegaNode TreeN.zero) (e : TreeN) (w : Child (r248Arity e)) (π : R248Word e) (A : V) :
    p3bkChartTransport p z d e y w τ π (F A) = p3bkChartTransport o z b e x w ρ π A := by
  induction A using Quotient.ind with
  | _ a => rfl

theorem p3bk_chart_distance (A B : V) (hu : E A A = 𝟙) :
    p3atLineDistance p d y τ (F A) (F B) = p3atLineDistance o b x ρ A B := by
  have he := p3at_line_distance_square p d y τ (F A) (F B) ((p3bk_chart_energy o p b d x y ρ τ A).trans hu)
  change (E' (F A) (F B)*E' (F A) (F B) + E' (p3hPairJ p d y τ (F A)) (F B)*E' (p3hPairJ p d y τ (F A)) (F B)) +
    p3atLineDistance p d y τ (F A) (F B)*p3atLineDistance p d y τ (F A) (F B) = E' (F B) (F B) at he
  rw [← p3bk_chart_J o p b d x y ρ τ A,p3bk_chart_pair o p b d x y ρ τ A B,p3bk_chart_pair o p b d x y ρ τ (p3hPairJ o b x ρ A) B,p3bk_chart_energy] at he
  have hf := p3at_line_distance_square o b x ρ A B hu
  change (E A B*E A B + E (p3hPairJ o b x ρ A) B*E (p3hPairJ o b x ρ A) B) +
    p3atLineDistance o b x ρ A B*p3atLineDistance o b x ρ A B = E B B at hf
  exact r83C_nonneg_square_root_unique _ _ (p3at_line_distance_nonneg p d y τ _ _) (p3at_line_distance_nonneg o b x ρ _ _)
    (CRing.add_left_cancel (he.trans hf.symm))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bkChartTransport
#print axioms LocalStar.Rootless.p3bk_chart_coeff
#print axioms LocalStar.Rootless.p3bk_chart_add
#print axioms LocalStar.Rootless.p3bk_chart_J
#print axioms LocalStar.Rootless.p3bk_chart_energy
#print axioms LocalStar.Rootless.p3bk_chart_pair
#print axioms LocalStar.Rootless.p3bk_chart_inverse
#print axioms LocalStar.Rootless.p3bk_chart_comp
#print axioms LocalStar.Rootless.p3bk_chart_distance
