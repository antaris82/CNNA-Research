import ConsolidatedR96.P55Closed
import Rootless_Global.G569HaarAngleCompression
import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

theorem r228_finite_pinned_at (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) (v : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned p (r228Finite p a f hf)).potential v =
      TreeR.ofQ (omegaHaarFiniteLift a.b a.root f v) + -TreeR.ofQ (omegaHaarFiniteLift a.b a.root f p) := by
  unfold r228Finite
  rw [omegaHaarCompletion_includeNamed_pinned]
  change omegaHaarStagePotential a.root a.b (omegaHaarFiniteNamedStage a f hf).stage v +
    -omegaHaarStagePotential a.root a.b (omegaHaarFiniteNamedStage a f hf).stage p = _
  rw [r228_finite_potential a f hf]

theorem r228_finite_congr (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f g : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) (hg : OmegaHaarFiniteBalanced g)
    (h : FinPot.Eqv f g) : r228Finite p a f hf = r228Finite p a g hg := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  rw [r228_finite_pinned_at, r228_finite_pinned_at, omegaHaarFiniteLift_congr a.b a.root h]

theorem r228_finite_add (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f g : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) (hg : OmegaHaarFiniteBalanced g) :
    r228Finite p a (f.add g) (omegaHaarFiniteBalanced_add f g hf hg) =
      omegaHaarCompletion_add p (r228Finite p a f hf) (r228Finite p a g hg) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned]
  apply omegaPinnedReal_ext
  intro v
  change (omegaHaarNamedEnergyCompletion_pinned p (r228Finite p a (f.add g) _)).potential v =
    (omegaHaarNamedEnergyCompletion_pinned p (r228Finite p a f hf)).potential v +
    (omegaHaarNamedEnergyCompletion_pinned p (r228Finite p a g hg)).potential v
  simp only [r228_finite_pinned_at, omegaHaarFiniteLift_add, TreeR.ofQ_add, neg_add]
  exact add_add_add_comm _ _ _ _

def r228BlockPot (b : TreeN) (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar) :
    FinPot (TreeN.succ (TreeN.succ b)) :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u A)

def r228Block (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (u : Word (Child (TreeN.succ (TreeN.succ a.b)))) (A : TreeN → QStar) : OmegaHaarNamedEnergyCompletion p :=
  r228Finite p a (r228BlockPot a.b u A) (omegaHaarWordPot_balanced _)

theorem r228_block_reanchor (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (u : Word (Child (TreeN.succ (TreeN.succ a.b)))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ a.b)) (fun c => A c.idx) = 𝟘) :
    r228Block p a u A = r228Block p ⟨omegaSelectedWordNode TreeN.zero a.root u, a.b⟩ [] A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  unfold r228Block
  refine (r228_finite_pinned_at p a _ _ v).trans ?_
  refine Eq.trans ?_ (r228_finite_pinned_at p ⟨omegaSelectedWordNode TreeN.zero a.root u, a.b⟩ _ _ v).symm
  dsimp only
  unfold r228BlockPot
  rw [r228_blockLift a.b a.root u A hA,
    r228_blockLift a.b (omegaSelectedWordNode TreeN.zero a.root u) [] A hA]
  rfl

theorem r228_block_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (u : Word (Child (TreeN.succ (TreeN.succ a.b)))) (A : TreeN → QStar) :
    omegaHaarCompletion_reminimize p a (r228Block p a u A) = r228Block p a u A :=
  r228_finite_fixed p a _ _

theorem r228_block_fixed_in_ancestor (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (u : Word (Child (TreeN.succ (TreeN.succ a.b)))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ a.b)) (fun c => A c.idx) = 𝟘)
    (h : OmegaHaarAnchorLE ⟨omegaSelectedWordNode TreeN.zero a.root u, a.b⟩ d) :
    omegaHaarCompletion_reminimize p d (r228Block p a u A) = r228Block p a u A := by
  rw [r228_block_reanchor p a u A hA]
  let x : OmegaHaarAnchorIndex := ⟨omegaSelectedWordNode TreeN.zero a.root u, a.b⟩
  let V := r228Block p x [] A
  change omegaHaarCompletion_reminimize p d V = V
  calc
    _ = omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p x V) := by
      rw [r228_block_fixed p x [] A]
    _ = omegaHaarCompletion_reminimize p x V := omegaHaarCompletion_reminimize_nested_up p x d h V
    _ = V := r228_block_fixed p x [] A

theorem r228_binary_block_child_fixed (o : OmegaNode TreeN.zero)
    (c : Child (TreeN.succ TreeN.one)) (w : Word (Child (TreeN.succ TreeN.one)))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun j => A j.idx) = 𝟘) :
    omegaHaarCompletion_reminimize o (r227BranchIndex o c.idx)
      (r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A) =
      r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A := by
  apply r228_block_fixed_in_ancestor o (omegaHaarWitnessBinaryIndex o) (r227BranchIndex o c.idx) _ A hA
  refine ⟨TreeN.le_refl _, ?_⟩
  change OmegaSelectedWordReach TreeN.zero (omegaStep TreeN.zero o c.idx) (TreeN.succ TreeN.one)
    (omegaSelectedWordNode TreeN.zero o (appL w [c]))
  rw [omegaSelectedWordNode_appL]
  exact (omegaSelectedWordReach_iff_image TreeN.zero (omegaStep TreeN.zero o c.idx) _ _).mpr ⟨w,rfl⟩

theorem r228_binary_block_one (o : OmegaNode TreeN.zero)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun j => A j.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) 𝟙
      (r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [Child.first (TreeN.zero_lt_succ TreeN.one)]) A) := by
  let c := Child.first (TreeN.zero_lt_succ TreeN.one)
  let V := r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A
  have hb : omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V = V :=
    r228_binary_block_child_fixed o c w A hA
  have hd : omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) V = V := by
    calc
      _ = omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o)
          (omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V) := by rw [hb]
      _ = omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V :=
        omegaHaarCompletion_reminimize_nested_up o _ _ (r227_common_branch_le_ternary o) V
      _ = V := hb
  have ha : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) V = V := r228_block_fixed o _ _ A
  change OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) _ V
  refine ⟨ha,?_⟩
  unfold omegaHaarAngle
  rw [ha,hd,ha,omegaHaarCompletion_scale_one]

theorem r228_binary_block_zero (o : OmegaNode TreeN.zero)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun j => A j.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) 𝟘
      (r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [Child.second (TreeN.lt_succ_self TreeN.one)]) A) := by
  let c := Child.second (TreeN.lt_succ_self TreeN.one)
  let V := r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A
  have hb : omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.one) V = V :=
    r228_binary_block_child_fixed o c w A hA
  have hd := omegaHaarCompletion_reminimize_disjoint_zero o (omegaHaarWitnessTernaryIndex o)
    (r227BranchIndex o TreeN.one) V (r227_other_branch_disjoint o)
  rw [hb] at hd
  have ha : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) V = V := r228_block_fixed o _ _ A
  change OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) _ V
  refine ⟨ha,?_⟩
  unfold omegaHaarAngle
  rw [ha,hd,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

end LocalStar.Rootless
