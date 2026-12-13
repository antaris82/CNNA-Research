import Phase3_0028.StageTail
import Phase3_0028.CircleParameter

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "B" => p3abStageSegment o b x ρ

def p3abRealSegment (σ τ : TreeN → Bool) (n : TreeN) (s : TreeR QStar) (A : V) : V :=
  B σ τ n (p3abCircleA s) (p3abCircleD s) A

local notation "F" => p3abRealSegment o b x ρ

theorem p3ab_real_segment_start (σ τ : TreeN → Bool) (n : TreeN) (A : V) : F σ τ n (-𝟙) A = Jσ (p3aaStage σ τ n) A := by
  unfold p3abRealSegment
  rw [p3ab_circle_start.1,p3ab_circle_start.2,p3ab_segment_start]

theorem p3ab_real_segment_end (σ τ : TreeN → Bool) (n : TreeN) (A : V) : F σ τ n 𝟙 A = Jσ (p3aaStage σ τ (TreeN.succ n)) A := by
  unfold p3abRealSegment
  rw [p3ab_circle_end.1,p3ab_circle_end.2,p3ab_segment_end]

theorem p3ab_real_segment_glue (σ τ : TreeN → Bool) (n : TreeN) (A : V) : F σ τ n 𝟙 A = F σ τ (TreeN.succ n) (-𝟙) A := by
  rw [p3ab_real_segment_end,p3ab_real_segment_start]

theorem p3ab_real_segment_origin (σ τ : TreeN → Bool) (A : V) : F σ τ TreeN.zero (-𝟙) A = Jσ σ A := by
  rw [p3ab_real_segment_start,funext (p3aa_stage_zero σ τ)]

theorem p3ab_real_segment_pair (σ τ : TreeN → Bool) (n : TreeN) (s : TreeR QStar) (A C : V) : E (F σ τ n s A) (F σ τ n s C) = E A C :=
  p3ab_segment_pair o b x ρ σ τ n _ _ (p3ab_circle_unit s) A C

theorem p3ab_real_segment_square (σ τ : TreeN → Bool) (n : TreeN) (s : TreeR QStar) (A : V) : F σ τ n s (F σ τ n s A) = p3hPairNeg o b x ρ A :=
  p3ab_segment_square o b x ρ σ τ n _ _ (p3ab_circle_unit s) A

theorem p3ab_real_segment_strong (σ τ : TreeN → Bool) (s : TreeN → TreeR QStar) (A : V) :
    OmegaHaarCompletionConverges o (fun n => R (F σ τ n (s n) A)) (R (Jσ τ A)) :=
  p3ab_segment_strong o b x ρ σ τ (fun n => p3abCircleA (s n)) (fun n => p3abCircleD (s n)) (fun n => p3ab_circle_unit (s n)) A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3abRealSegment
#print axioms LocalStar.Rootless.p3ab_real_segment_start
#print axioms LocalStar.Rootless.p3ab_real_segment_end
#print axioms LocalStar.Rootless.p3ab_real_segment_glue
#print axioms LocalStar.Rootless.p3ab_real_segment_origin
#print axioms LocalStar.Rootless.p3ab_real_segment_pair
#print axioms LocalStar.Rootless.p3ab_real_segment_square
#print axioms LocalStar.Rootless.p3ab_real_segment_strong
