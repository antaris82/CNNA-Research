import OmegaPairDefect

namespace CNNAComparison.OmegaPair

open LocalStar LocalStar.Rootless

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)

example : Module.finrank ℝ (finiteDefectMap (shift o b x ρ) (back o b x ρ) 0).range = 0 :=
  ambient_defect_rank o b x ρ 0

example : Module.finrank ℝ (finiteDefectMap (shift o b x ρ) (back o b x ρ) 1).range = 2 :=
  ambient_defect_rank o b x ρ 1

example : Module.finrank ℝ (finiteDefectMap (shift o b x ρ) (back o b x ρ) 2).range = 4 :=
  ambient_defect_rank o b x ρ 2

end CNNAComparison.OmegaPair
