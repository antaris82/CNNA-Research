import Phase3_0164.GenesisCrossCutCoupling

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem ff_cross_transverse_orthogonal_fixed (o : N) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U x : H o) (h : OmegaHaarAngleMode o a d l U)
    (hx : P o a x = x) :
    B o x (omegaHaarAngleTransverse o d l U) = 𝟘 := by
  calc
    _ = B o (P o a x) (omegaHaarAngleTransverse o d l U) := congrArg (fun y => B o y (omegaHaarAngleTransverse o d l U)) hx.symm
    _ = B o x (P o a (omegaHaarAngleTransverse o d l U)) := omegaHaarCompletion_reminimize_selfAdjoint o a x _
    _ = B o x (Z o) := congrArg (B o x) (omegaHaarAngleTransverse_projector_zero o a d l U h)
    _ = 𝟘 := omegaHaarCompletion_pair_zero_right o x

theorem ff_cross_sibling_transverse_orthogonal (o : N) (p q : TreeN) (h : TreeN.PathLE p q)
    (c d : Child (r248Arity p)) :
    B o (r249Eta o p [c])
      (omegaHaarAngleTransverse o (r249Deep o p q [d])
        (TreeR.ofQ (r249Lambda p q TreeN.one)) (r249Eta o p [d])) = 𝟘 := by
  exact ff_cross_transverse_orthogonal_fixed o (r249Base o p) (r249Deep o p q [d]) _ _ _
    (r249_eta_angleMode o p q h [d]) (r249_eta_fixed o p [c])

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_transverse_orthogonal_fixed
#print axioms LocalStar.Rootless.ff_cross_sibling_transverse_orthogonal
