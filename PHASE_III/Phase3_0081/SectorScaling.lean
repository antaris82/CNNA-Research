import Phase3_0080.SectorBestApproximation
import LocalStar.GreenIdentify

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "S" => omegaHaarCompletion_scale p

private def scaleMoves (a : QStar) (ms : List OmegaCoMovingMove) : List OmegaCoMovingMove :=
  mapL (fun m => {m with amount := a*m.amount}) ms

private theorem scaledMoves (a : QStar) (ms : List OmegaCoMovingMove) :
    p3cbMovesVector p (scaleMoves a ms) = S (TreeR.ofQ a) (p3cbMovesVector p ms) := by
  unfold p3cbMovesVector
  rw [← p3h_sum_scale]
  apply omegaHaarCompletion_pair_ext p
  intro Z
  unfold scaleMoves
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,SComplex.sumRL_mapL]
  apply SComplex.sumRL_congr
  intro m _
  change TreeR.ofQ (a*m.amount)*E Z (p3boMarkedNormal p m.vertex m.children) =
    (TreeR.ofQ a*TreeR.ofQ m.amount)*E Z (p3boMarkedNormal p m.vertex m.children)
  rw [TreeR.ofQ_mul]

theorem p3ce_sector_rational_scale (root : OmegaNode TreeN.zero) (cs : List TreeN) (Y : H) (a : QStar)
    (hY : P3ccSectorClosure p root cs Y) : P3ccSectorClosure p root cs (S (TreeR.ofQ a) Y) := by
  obtain ⟨ms,hm,hl⟩ := hY
  refine ⟨fun n => scaleMoves a (ms n),?_,?_⟩
  · intro n m h
    unfold scaleMoves at h
    obtain ⟨v,hv,he⟩ := inL_mapL_inv h
    rw [he]
    exact hm n v hv
  · apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hl (archBound (a*a)+k)
    refine ⟨N,fun n hn => ?_⟩
    rw [scaledMoves,p3h_sqdist_scale,← TreeR.ofQ_mul]
    have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (mul_self_nonneg (a : QStar))) (hN n hn)
    rw [← TreeR.ofQ_mul,mul_comm (a*a)] at he
    exact TreeR.le_trans he (TreeR.ofQ_le_ofQ (LocalStar.Green.eps_rate_le (K := a*a) k))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ce_sector_rational_scale
