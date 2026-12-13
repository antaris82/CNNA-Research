import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b d : TreeN)
variable (x : Child (r248Arity b)) (w : R248Word b)
local notation "H" => R174Vector o
local notation "S" => omegaHaarCompletion_scale o
local notation "η" => r249Eta o b (x::w)
local notation "L" => r249CL b d (x::w)
local notation "F" => omegaHaarAngle o (r249Base o b) (r249Deep o b d (x::w))

theorem p3dl_middle_line (hlt : TreeN.PathLT b d) (U : H) (h : F U = S L U) :
    ∃ k : TreeR QStar, U = S k η := by
  have he := (r249C_path_eigen_iff o b d hlt x w U).2.1.mp h
  rw [r249C_path_rank_one o b d hlt x w] at he
  exact ⟨_,he.symm⟩

theorem p3dl_middle_line_iff (hlt : TreeN.PathLT b d) (U : H) : F U = S L U ↔ ∃ k : TreeR QStar, U = S k η := by
  constructor
  · exact p3dl_middle_line o b d x w hlt U
  · rintro ⟨k,rfl⟩
    rw [r227_angle_scale,r249_eta_eigen o b d (TreeN.le_of_lt hlt) (x::w),
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm k L]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dl_middle_line
#print axioms LocalStar.Rootless.p3dl_middle_line_iff
