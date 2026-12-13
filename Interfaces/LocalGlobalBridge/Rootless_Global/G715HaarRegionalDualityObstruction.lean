import Rootless_Global.G712HaarChildRegionNonadditivity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r186RegionComplement (R : R185Region) : R185Region :=
  fun d => ∀ a, R a → r185AnchorDisjoint a d

def r186RelativeCommutant (p : OmegaNode TreeN.zero) (R : R185Region) (B : R181ResponseAlgebra p) : Prop :=
  ∀ A, r185RegionAlgebra p R A → r181AlgebraMul p B A = r181AlgebraMul p A B

theorem r186Complement_commutant (p : OmegaNode TreeN.zero) (R : R185Region) (B : R181ResponseAlgebra p)
    (h : r185RegionAlgebra p (r186RegionComplement R) B) : r186RelativeCommutant p R B := by
  intro A hA
  exact (r185Regional_locality p R (r186RegionComplement R) (fun a d ha hd => hd a ha) A B hA h).symm

theorem r186RootEdge_mem (a : OmegaHaarAnchorIndex) (i : Child (TreeN.succ (TreeN.succ a.b))) :
    InL (a.root,i.idx) (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) TreeN.one) := by
  change InL (a.root,i.idx) (appL (omegaSectorLevelEdges TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) TreeN.zero) [])
  apply inL_appL_left
  unfold omegaSectorLevelEdges
  apply (inL_bindL_iff _ _ _).mpr
  refine ⟨[],Or.inl rfl,?_⟩
  exact inL_mapL (omegaSelectedPrimitiveEdge TreeN.zero a.root []) (Child.mem_enum _ i)

theorem r186Complement_omits_rootEdge (a : OmegaHaarAnchorIndex) (i : Child (TreeN.succ (TreeN.succ a.b)))
    (d : OmegaHaarAnchorIndex) (hd : r186RegionComplement (r185ConeRegion a) d) : r185OmitRegion (a.root,i.idx) d := by
  cases hd a (omegaHaarAnchorLE_refl a) (a.root,i.idx) with
  | inl h => exact False.elim (h TreeN.one (r186RootEdge_mem a i))
  | inr h => exact h

theorem r186Cone_parent_dual (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    r186RelativeCommutant p (r185ConeRegion a) (r181AlgebraClass p (.sector a)) :=
  r185Cone_parent_central p a

theorem r186Ternary_duality_strict (p o : OmegaNode TreeN.zero) :
    ∃ B : R181ResponseAlgebra p, r186RelativeCommutant p (r185ConeRegion ⟨o,TreeN.one⟩) B ∧
      ¬ r185RegionAlgebra p (r186RegionComplement (r185ConeRegion ⟨o,TreeN.one⟩)) B := by
  let a : OmegaHaarAnchorIndex := ⟨o,TreeN.one⟩
  let q := TreeN.succ (TreeN.succ TreeN.one)
  let i : Child q := Child.first (TreeN.zero_lt_succ _)
  let j : Child q := ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩
  have hne : i.idx ≠ j.idx := fun he => TreeN.succ_ne_zero _ he.symm
  have he : (o,j.idx) ≠ (o,i.idx) := fun h => hne (congrArg Prod.snd h).symm
  refine ⟨r181AlgebraClass p (.sector a),r186Cone_parent_dual p a,?_⟩
  apply r185RegionAlgebra_parent_obstruction p a (o,j.idx) (o,i.idx) he _
    (fun d hd => r186Complement_omits_rootEdge a j d hd)
  have h := r183RootProjectorEntry p o TreeN.one i j
  rw [pt_ne hne] at h
  change omegaHaarCompletion_pair p (r163EdgeUnit p (o,i.idx)) (omegaHaarCompletion_reminimize p ⟨o,TreeN.one⟩ (r163EdgeUnit p (o,j.idx))) ≠ 𝟘
  rw [h]
  intro hz
  exact r183TernaryOffdiagonal_scalar (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))

end Rootless
end LocalStar
