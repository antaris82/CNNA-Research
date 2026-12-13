import Phase3_0061.PairChartTransport
import Phase3_0054.GlobalProjectorMap

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b d : TreeN) (x : Child (r248Arity b)) (y : Child (r248Arity d)) (ρ : R248Word b) (τ : R248Word d)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "R'" => p3hPairRealize o d y τ
local notation "C" => p3bdComponentMap o b x ρ
local notation "C'" => p3bdComponentMap o d y τ
local notation "P" => p3bdProjector o b x ρ
local notation "P'" => p3bdProjector o d y τ
local notation "F" => p3bkChartTransport o o b d x y ρ τ
local notation "G" => p3bkChartTransport o o d b y x τ ρ

def p3bkAmbientChart : H → H := fun X => R' (F (C X))

local notation "T" => p3bkAmbientChart o b d x y ρ τ
local notation "S" => p3bkAmbientChart o d b y x τ ρ

theorem p3bk_ambient_chart_adjoint (X Y : H) : E (T X) Y = E X (S Y) := by
  change E (R' (F (C X))) Y = E X (R (G (C' Y)))
  rw [omegaHaarCompletion_pair_comm o (R' (F (C X))) Y,
    p3l_component_pair_left o d y τ Y (C' Y) (F (C X)) (p3bd_component_map_spec o d y τ Y),
    omegaHaarCompletion_pair_comm o (R' (C' Y)) (R' (F (C X))),
    p3l_component_pair_left o b x ρ X (C X) (G (C' Y)) (p3bd_component_map_spec o b x ρ X)]
  have he := p3bk_chart_pair o o b d x y ρ τ (C X) (G (C' Y))
  rw [p3bk_chart_inverse o o d b y x τ ρ] at he
  exact he

theorem p3bk_ambient_chart_return (X : H) : S (T X) = P X := by
  change R (G (C' (R' (F (C X))))) = R (C X)
  rw [p3bd_component_retract,p3bk_chart_inverse]

theorem p3bk_ambient_chart_image (X : H) : T (S X) = P' X := by
  exact p3bk_ambient_chart_return o d b y x τ ρ X

theorem p3bk_ambient_chart_pair (X Y : H) : E (T X) (T Y) = E (P X) (P Y) :=
  p3bk_chart_pair o o b d x y ρ τ (C X) (C Y)

theorem p3bk_ambient_chart_comp (e : TreeN) (w : Child (r248Arity e)) (π : R248Word e) (X : H) :
    p3bkAmbientChart o d e y w τ π (T X) = p3bkAmbientChart o b e x w ρ π X := by
  change p3hPairRealize o e w π (p3bkChartTransport o o d e y w τ π (C' (R' (F (C X))))) = _
  rw [p3bd_component_retract,p3bk_chart_comp] <;> rfl

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bkAmbientChart
#print axioms LocalStar.Rootless.p3bk_ambient_chart_adjoint
#print axioms LocalStar.Rootless.p3bk_ambient_chart_return
#print axioms LocalStar.Rootless.p3bk_ambient_chart_image
#print axioms LocalStar.Rootless.p3bk_ambient_chart_pair
#print axioms LocalStar.Rootless.p3bk_ambient_chart_comp
