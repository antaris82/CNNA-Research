import StrongMarker
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Rootless_Global.G697HaarResponseCovariantAlgebra

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RebasedMarker

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_rebase
local notation "U" => r163EdgeUnit
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "run" => PrimitiveConjugateMark.run
local notation "flip" => FiniteMarkerPackets.edgeFlip

theorem rebase_flip (p t : N) (e : Edge) (x : H p) :
    R p t (flip p e x) = flip t e (R p t x) := by
    unfold FiniteMarkerPackets.edgeFlip
    rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_rebase_scale,
      RootLayer.rebase_unit,← RootLayer.rebase_unit p t e, r252_rebase_pair]

theorem rebase_run (p t : N) (w : List Cut) (x : H p) :
    R p t (run p w x) = run t w (R p t x) :=
    r182ResponseEval_rebase p t (p3dkPrimitiveWordExpr w) x

theorem rebase_dist (p t : N) (x y : H p) :
    d t (R p t x) (R p t y) = d p x y := by
    unfold r86C_haarDist r85D_energyNorm
    rw [← omegaHaarCompletion_rebase_difference,omegaHaarCompletion_energy_rebase]

theorem arbitrary_edge (p : N) (e : Edge) (L : List (H p)) (k : TreeN) :
    ∃ w : List Cut, ∀ x, InL x L → d p (run p w x) (flip p e x) ≤ cap k := by
    rcases e with ⟨v,c⟩
    obtain ⟨w,hw⟩ := StrongMarker.finite_compiler_norm v c (mapL (R p v) L) k
    refine ⟨w,fun x hx => ?_⟩
    rw [← rebase_dist p v, rebase_run, rebase_flip]
    exact hw (R p v x) (inL_mapL (R p v) hx)

end LocalStar.Rootless.RebasedMarker
