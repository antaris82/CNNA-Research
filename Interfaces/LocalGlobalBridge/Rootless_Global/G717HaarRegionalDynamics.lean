import Rootless_Global.G716HaarResponseHistories
import Rootless_Global.G714HaarVectorStatesOrbit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r186HistoryAlgebra (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)) : R181ResponseAlgebra p :=
  r181AlgebraClass p (r186HistoryExpr L)

theorem r186HistoryAlgebra_local (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) : r185RegionAlgebra p R (r186HistoryAlgebra p L) :=
  ⟨r186HistoryExpr L,r186HistoryExpr_local R L h,rfl⟩

theorem r186History_commutes (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (A : R181ResponseAlgebra p) (ha : r186RelativeCommutant p R A)
    (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p A (r181ResponseEval p (r186HistoryExpr L) U) = r181ResponseEval p (r186HistoryExpr L) (r181AlgebraRep p A U) := by
  have he := congrFun (congrArg (r181AlgebraRep p) (ha (r186HistoryAlgebra p L) (r186HistoryAlgebra_local p R L h))) U
  rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at he
  exact he

theorem r186History_state_conserved (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (A : R181ResponseAlgebra p) (ha : r186RelativeCommutant p R A) (U : OmegaHaarNamedEnergyCompletion p) :
    r185VectorState p (r181ResponseEval p (r186HistoryExpr L) U) A = r185VectorState p U A := by
  unfold r185VectorState
  rw [r186History_commutes p R L h A ha U,r186History_pair]

theorem r186History_disjoint_state (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (A : R181ResponseAlgebra p) (ha : r185RegionAlgebra p (r186RegionComplement R) A) (U : OmegaHaarNamedEnergyCompletion p) :
    r185VectorState p (r181ResponseEval p (r186HistoryExpr L) U) A = r185VectorState p U A :=
  r186History_state_conserved p R L h A (r186Complement_commutant p R A ha) U

theorem r186History_cone_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed (r185ConeRegion a) L) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a (r181ResponseEval p (r186HistoryExpr L) U)) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a U) := by
  have he := r186History_commutes p (r185ConeRegion a) L h (r181AlgebraClass p (.sector a)) (r186Cone_parent_dual p a) U
  change omegaHaarCompletion_reminimize p a (r181ResponseEval p (r186HistoryExpr L) U) =
    r181ResponseEval p (r186HistoryExpr L) (omegaHaarCompletion_reminimize p a U) at he
  rw [he,r186History_energy]

theorem r186History_omitted_fixed (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (e : OmegaOrientedEdge TreeN.zero) (he : ∀ a, R a → r185OmitRegion e a) :
    r181ResponseEval p (r186HistoryExpr L) (r163EdgeUnit p e) = r163EdgeUnit p e :=
  r186History_commonKernel_fixed p R L h _ (fun a ha => r185Omitted_unit_zero p a e (he a ha))

theorem r186History_omitted_coordinate (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (e : OmegaOrientedEdge TreeN.zero) (he : ∀ a, R a → r185OmitRegion e a)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (r181ResponseEval p (r186HistoryExpr L) U) = omegaHaarCompletion_pair p (r163EdgeUnit p e) U := by
  calc
    _ = omegaHaarCompletion_pair p (r181ResponseEval p (r186HistoryExpr L) (r163EdgeUnit p e)) (r181ResponseEval p (r186HistoryExpr L) U) := by rw [r186History_omitted_fixed p R L h e he]
    _ = _ := r186History_pair p L _ U

theorem r186History_cone_incoming_coordinate (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed (r185ConeRegion a) L) (U : OmegaHaarNamedEnergyCompletion p) :
    let e := (omegaParent TreeN.zero a.root,omegaIncoming TreeN.zero a.root)
    omegaHaarCompletion_pair p (r163EdgeUnit p e) (r181ResponseEval p (r186HistoryExpr L) U) = omegaHaarCompletion_pair p (r163EdgeUnit p e) U :=
  r186History_omitted_coordinate p _ L h _ (fun d hd => r185OmitRegion_down _ d a hd (r185OmitRegion_incoming a)) U

def r186HistoryHeisenberg (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (A : R181ResponseAlgebra p) : R181ResponseAlgebra p :=
  r181AlgebraMul p (r181AlgebraStar p (r186HistoryAlgebra p L)) (r181AlgebraMul p A (r186HistoryAlgebra p L))

theorem r186History_state_covariance (p : OmegaNode TreeN.zero) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (A : R181ResponseAlgebra p) (U : OmegaHaarNamedEnergyCompletion p) :
    r185VectorState p (r181ResponseEval p (r186HistoryExpr L) U) A = r185VectorState p U (r186HistoryHeisenberg p L A) := by
  unfold r185VectorState r186HistoryHeisenberg
  rw [r181AlgebraMul_rep,r181AlgebraMul_rep,← r181AlgebraStar_adjoint] <;> rfl

theorem r186HistoryHeisenberg_local (p : OmegaNode TreeN.zero) (R : R185Region) (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (h : r186HistoryAllowed R L) (A : R181ResponseAlgebra p) (ha : r185RegionAlgebra p R A) :
    r185RegionAlgebra p R (r186HistoryHeisenberg p L A) :=
  r185RegionAlgebra_mul p R _ _ (r185RegionAlgebra_star p R _ (r186HistoryAlgebra_local p R L h))
    (r185RegionAlgebra_mul p R _ _ ha (r186HistoryAlgebra_local p R L h))

end Rootless
end LocalStar
