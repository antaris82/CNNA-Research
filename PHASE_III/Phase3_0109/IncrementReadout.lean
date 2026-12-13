import Phase3_0109.NestedIncrement
import Phase3_0108.SecondOrderReadout

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o

theorem p3dg_increment_compression_pair (a d f : OmegaHaarAnchorIndex) (X Y : H) :
    B X (P a (D (P f (P a Y)) (P d (P a Y)))) =
      B X (omegaHaarAngle o a f Y) + - B X (omegaHaarAngle o a d Y) := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_pair_difference_right]

theorem p3dg_increment_block_entry (b d f : TreeN) (hd : TreeN.PathLE b d) (hf : TreeN.PathLE b f)
    (s t : R248Word b) (c j : Child (r248Arity b)) (u v : R248Word b) (A L : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun k => A k.idx) = 𝟘)
    (hL : FinSum.sumC (r248Arity b) (fun k => L k.idx) = 𝟘)
    (he : appL (appL s [c]) u = appL (appL t [j]) v) :
    B (r249Block o b u A)
      (D (omegaHaarAngle o (r249Base o b) (r249Deep o b f (appL (appL s [c]) u)) (r249Block o b v L))
         (omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) u)) (r249Block o b v L))) =
      TreeR.ofQ (r249Coeff b A c s) * (TreeR.ofQ (r249Coeff b L j t) * TreeR.ofQ (r248CEnergy b f)) +
        - (TreeR.ofQ (r249Coeff b A c s) * (TreeR.ofQ (r249Coeff b L j t) * TreeR.ofQ (r248CEnergy b d))) := by
  rw [omegaHaarCompletion_pair_difference_right,
    r249_ancestor_matrix_entry o b f hf s t c j u v A L hA hL he,
    r249_ancestor_matrix_entry o b d hd s t c j u v A L hA hL he]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dg_increment_compression_pair
#print axioms LocalStar.Rootless.p3dg_increment_block_entry
