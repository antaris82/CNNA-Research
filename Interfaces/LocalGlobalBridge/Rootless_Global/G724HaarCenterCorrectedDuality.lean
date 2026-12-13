import Rootless_Global.G715HaarRegionalDualityObstruction
import Rootless_Global.G708HaarAlgebraComplexClassification

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r187CrossKernel (p : OmegaNode TreeN.zero) (R : R185Region)
    (u x : OmegaHaarNamedEnergyCompletion p) : Prop :=
  (∀ a, R a → omegaHaarCompletion_reminimize p a x = omegaHaarCompletion_zero p) ∧
  omegaHaarCompletion_pair p u x = 𝟘

theorem r187CrossKernel_invariant (p : OmegaNode TreeN.zero) (R : R185Region)
    (u : OmegaHaarNamedEnergyCompletion p)
    (hu : ∀ d, r186RegionComplement R d → omegaHaarCompletion_reminimize p d u = omegaHaarCompletion_zero p)
    (X : R181ResponseExpr) (hX : r185RegionExpr (fun a => R a ∨ r186RegionComplement R a) X) :
    ∀ x, r187CrossKernel p R u x → r187CrossKernel p R u (r181ResponseEval p X x) := by
  induction X with
  | unit => exact fun _ hx => hx
  | sector d =>
    intro x hx
    change R d ∨ r186RegionComplement R d at hX
    change r187CrossKernel p R u (omegaHaarCompletion_reminimize p d x)
    cases hX with
    | inl hd =>
      rw [hx.1 d hd]
      exact ⟨fun a _ => omegaHaarCompletion_reminimize_zero p a,omegaHaarCompletion_pair_zero_right p u⟩
    | inr hd =>
      refine ⟨fun a ha => omegaHaarCompletion_reminimize_disjoint_zero p a d x (hd a ha),?_⟩
      rw [← omegaHaarCompletion_reminimize_selfAdjoint p d u x,hu d hd,omegaHaarCompletion_pair_zero_left]
  | sum X Y ihX ihY =>
    intro x hx
    have h1 := ihX hX.1 x hx
    have h2 := ihY hX.2 x hx
    change r187CrossKernel p R u (omegaHaarCompletion_add p (r181ResponseEval p X x) (r181ResponseEval p Y x))
    constructor
    · intro a ha
      rw [omegaHaarCompletion_reminimize_add,h1.1 a ha,h2.1 a ha,omegaHaarCompletion_add_zero]
    · rw [omegaHaarCompletion_pair_add_right,h1.2,h2.2,add_zero]
  | scale s X ih =>
    intro x hx
    have h := ih hX x hx
    change r187CrossKernel p R u (omegaHaarCompletion_scale p s (r181ResponseEval p X x))
    constructor
    · intro a ha
      rw [omegaHaarCompletion_reminimize_scale,h.1 a ha,omegaHaarCompletion_scale_zeroVector]
    · rw [omegaHaarCompletion_pair_scale_right,h.2,mul_zero]
  | product X Y ihX ihY =>
    intro x hx
    exact ihX hX.1 _ (ihY hX.2 x hx)

theorem r187UnionAlgebra_cross_zero (p : OmegaNode TreeN.zero) (R : R185Region)
    (e f : OmegaOrientedEdge TreeN.zero) (hne : e ≠ f)
    (he : ∀ d, R d → r185OmitRegion e d)
    (hf : ∀ d, r186RegionComplement R d → r185OmitRegion f d)
    (A : R181ResponseAlgebra p)
    (hA : r185RegionAlgebra p (fun d => R d ∨ r186RegionComplement R d) A) :
    omegaHaarCompletion_pair p (r163EdgeUnit p f) (r181AlgebraRep p A (r163EdgeUnit p e)) = 𝟘 := by
  obtain ⟨X,hX,rfl⟩ := hA
  have hx : r187CrossKernel p R (r163EdgeUnit p f) (r163EdgeUnit p e) :=
    ⟨fun a ha => r185Omitted_unit_zero p a e (he a ha),r163EdgeUnit_pair_distinct p f e hne⟩
  exact (r187CrossKernel_invariant p R _ (fun d hd => r185Omitted_unit_zero p d f (hf d hd)) X hX _ hx).2

theorem r187Supersector_commutes (p : OmegaNode TreeN.zero) (a b : OmegaHaarAnchorIndex)
    (hab : OmegaHaarAnchorLE a b) :
    r186RelativeCommutant p (r185ConeRegion a) (r181AlgebraClass p (.sector b)) := by
  intro A hA
  obtain ⟨X,hX,rfl⟩ := hA
  apply r181AlgebraRep_injective p
  funext U
  change omegaHaarCompletion_reminimize p b (r181ResponseEval p X U) = r181ResponseEval p X (omegaHaarCompletion_reminimize p b U)
  apply r185RegionExpr_commute p (r185ConeRegion a) _ (omegaHaarCompletion_reminimize_add p b)
    (fun s W => omegaHaarCompletion_reminimize_scale p b W s) _ X hX U
  intro d hd V
  have h := omegaHaarAnchorLE_trans d a b hd hab
  rw [omegaHaarCompletion_reminimize_nested_up p d b h,omegaHaarCompletion_reminimize_nested_down p d b h]

theorem r187BinaryTernary_union_duality_strict (p o : OmegaNode TreeN.zero) :
    ∃ B : R181ResponseAlgebra p,
      r186RelativeCommutant p (r185ConeRegion ⟨o,TreeN.zero⟩) B ∧
      ¬ r185RegionAlgebra p (fun d => r185ConeRegion ⟨o,TreeN.zero⟩ d ∨
        r186RegionComplement (r185ConeRegion ⟨o,TreeN.zero⟩) d) B := by
  let a : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩
  let b : OmegaHaarAnchorIndex := ⟨o,TreeN.one⟩
  let i : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
  let j : Child (TreeN.succ (TreeN.succ TreeN.one)) := ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩
  let k : Child (TreeN.succ (TreeN.succ TreeN.one)) := Child.first (TreeN.zero_lt_succ _)
  have hne : k.idx ≠ j.idx := fun he => TreeN.succ_ne_zero _ he.symm
  have he : (o,j.idx) ≠ (o,i.idx) := fun h => hne (congrArg Prod.snd h).symm
  have hab : OmegaHaarAnchorLE a b := ⟨TreeN.zero_le _,OmegaSelectedWordReach.origin⟩
  refine ⟨r181AlgebraClass p (.sector b),r187Supersector_commutes p a b hab,?_⟩
  intro hB
  have hz := r187UnionAlgebra_cross_zero p (r185ConeRegion a) (o,j.idx) (o,i.idx) he
    (fun d hd => r185OmitRegion_down _ d a hd (r183RootEdge_omitted o TreeN.zero j.idx (TreeN.lt_irrefl _)))
    (fun d hd => r186Complement_omits_rootEdge a i d hd) _ hB
  change omegaHaarCompletion_pair p (r163EdgeUnit p (o,k.idx))
    (omegaHaarCompletion_reminimize p b (r163EdgeUnit p (o,j.idx))) = 𝟘 at hz
  have h := r183RootProjectorEntry p o TreeN.one k j
  rw [pt_ne hne] at h
  rw [h] at hz
  exact r183TernaryOffdiagonal_scalar (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))

end Rootless
end LocalStar
