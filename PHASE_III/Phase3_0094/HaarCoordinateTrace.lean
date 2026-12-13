import Phase3_0093.TraceTransport
import Phase3_0092.HaarBasisBridge

open CSR CRing TField FinSum ListOps
namespace LocalStar.Rootless
open Energy FullLie

def p3crHaarBlockInverseMatrix (b : TreeN) (u : Word (Child (TreeN.succ b))) : COp b :=
  fun i j => (p3coInverseSpectralPot (p3coContrastMode b u j)).fn (Child.shift UnitChild.only i :: u)

theorem p3cr_haar_block_inverse_entry (b : TreeN) (u : Word (Child (TreeN.succ b))) (i j : Child b) :
    p3crHaarBlockInverseMatrix b u i j = inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * FinSum.delta i 𝟙 j := by
  change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
    (p3coContrastMode b u j).fn (Child.shift UnitChild.only i :: u) = _
  rw [p3cp_contrast_value b u j,omegaHaarBlockValue_child u _ (Child.shift UnitChild.only i),
    p3co_contrast_at b j (Child.shift UnitChild.only i),ChildModule.tv_at_shift]

theorem p3cr_haar_block_inverse_trace (b : TreeN) (u : Word (Child (TreeN.succ b))) :
    p3cqChildTrace (p3crHaarBlockInverseMatrix b u) = natCast b * inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) := by
  unfold p3cqChildTrace
  rw [FinSum.sumC_congr (g := fun _ => inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))) (fun i => by
    rw [p3cr_haar_block_inverse_entry,FinSum.delta_self,mul_one]),LocalStar.sumC_const]

theorem p3cr_haar_level_coordinate_trace (b n : TreeN) (U V : Word (Child (TreeN.succ b)) → COp b)
    (h : ∀ u, mulC (V u) (U u) = idC) :
    omegaWordLevelSum (TreeN.succ b) n (fun u => p3cqChildTrace (mulC (mulC (U u) (p3crHaarBlockInverseMatrix b u)) (V u))) =
      p3coTraceOneLevel b n := by
  unfold p3coTraceOneLevel
  apply omegaWordLevelSum_congr
  intro u
  exact p3cq_trace_similarity (p3crHaarBlockInverseMatrix b u) (U u) (V u) (h u)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3crHaarBlockInverseMatrix
#print axioms LocalStar.Rootless.p3cr_haar_block_inverse_entry
#print axioms LocalStar.Rootless.p3cr_haar_block_inverse_trace
#print axioms LocalStar.Rootless.p3cr_haar_level_coordinate_trace
