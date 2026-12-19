import SectorBoundaryCurrent
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G530HaarUnionSupportObstruction
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.SectorProjectedBoundary
open SectorBoundaryCurrent

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
local notation "I" => omegaRealIncomingDrop
local notation "C" => r164EdgeCoord

def width (a : OmegaHaarAnchorIndex) : TreeN := s (s a.b)

def node (a : OmegaHaarAnchorIndex) (w : Word (Child (width a))) : N :=
  omegaSelectedWordNode z a.root w

def inputPotential (p : N) (a : OmegaHaarAnchorIndex) (x : H p) : N → F :=
  (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p x) a.root).potential

def outputPotential (p : N) (a : OmegaHaarAnchorIndex) (x : H p) : N → F :=
  omegaHaarStagePotential a.root a.b (omegaHaarCompletion_sectorStage p a x)

def inputMean (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (w : Word (Child (width a))) : TreeN → F :=
  cylinderMean (width a) (node a w) (inputPotential p a x)

theorem output_kirchhoff (p : N) (a : OmegaHaarAnchorIndex) (x : H p) (v : N) :
    omegaRealSelectedNodeKirchhoff (outputPotential p a x) v (omegaSelectedChildIndices (s a.b)) :=
  omegaHaarRealLift_selectedKirchhoff a.b a.root v (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (s z) (TreeN.succ_ne_zero z)
    (omegaHaarCompletion_sectorStage p a x).val

theorem output_mean_same_limit (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (w : Word (Child (width a))) (L : F) (hL : TreeR.ConvergesTo (inputMean p a x w) L) :
    TreeR.ConvergesTo (cylinderMean (width a) (node a w) (outputPotential p a x)) L := by
  let U := inputPotential p a x
  let V := outputPotential p a x
  have hp : (𝟘 : QStar) < natCast (width a) := natCast_pos (TreeN.zero_lt_succ _)
  have ht := omegaHaarCompletion_sectorStage_trace p a x
  have hn : OmegaSelectedRealMeanSquareNull a.root (width a) (fun v => U v + -V v) :=
    omegaHaarStageTrace_residual_null a.root a.b U _ ht
  have hlocal := omegaSelectedRealMeanSquareNull_local a.root (width a) hp _ hn w
  have hz : TreeR.ConvergesTo (cylinderMean (width a) (node a w) (fun v => U v + -V v)) 𝟘 :=
    omegaSelectedRealNull_mean_converges (width a) hp (node a w) _ hlocal
  have hc := TreeR.converges_add hL (TreeR.converges_neg hz)
  rw [neg_zero,add_zero] at hc
  change TreeR.ConvergesTo (fun n => cylinderMean (width a) (node a w) U n +
    -cylinderMean (width a) (node a w) (fun v => U v + -V v) n) L at hc
  have hf : (fun n => cylinderMean (width a) (node a w) U n +
      -cylinderMean (width a) (node a w) (fun v => U v + -V v) n) =
      cylinderMean (width a) (node a w) V := by
    funext n
    rw [mean_add,mean_neg,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [hf] at hc
  exact hc

private theorem current_switch {K : Type} [CRing K] (m u v L M : K) :
    (m + -𝟙)*(u + -L) + (m + -𝟙)*(L + -M) =
      m*(u + -v) + -(u + -v) + (m + -𝟙)*(v + -M) := by
  let Q := PE.var TreeN.zero
  let U := PE.var TreeN.one
  let V := PE.var TreeN.two
  let X := PE.var (s TreeN.two)
  let Y := PE.var (s (s TreeN.two))
  let O := PE.one
  have hc : polyCheck ((Q+-O)*(U+-X)+(Q+-O)*(X+-Y)) (Q*(U+-V)+ -(U+-V)+(Q+-O)*(V+-Y)) = true := by
    decide +kernel
  exact polyCheck_sound (lookup [m,u,v,L,M]) hc

theorem actual_projected_edge (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (w : Word (Child (width a))) (c : Child (width a)) (L M : F)
    (hL : TreeR.ConvergesTo (inputMean p a x w) L)
    (hM : TreeR.ConvergesTo (inputMean p a x (c::w)) M) :
    ofQ (natCast (K := QStar) (width a)) *
        C p (omegaHaarCompletion_reminimize p a x) (node a w,c.idx) =
      I (outputPotential p a x) (node a w) +
        (ofQ (natCast (K := QStar) (width a)) + -𝟙)*(L + -M) := by
  let V := outputPotential p a x
  let u := node a w
  let v := node a (c::w)
  let m := ofQ (natCast (K := QStar) (width a))
  have hu : I V u = (m + -𝟙)*(V u + -L) := incoming_from_mean_limit a.b u V (output_kirchhoff p a x) L
    (output_mean_same_limit p a x w L hL)
  have hv : I V v = (m + -𝟙)*(V v + -M) := incoming_from_mean_limit a.b v V (output_kirchhoff p a x) M
    (output_mean_same_limit p a x (c::w) M hM)
  have he : C p (omegaHaarCompletion_reminimize p a x) (u,c.idx) = V u + -V v := by
    rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
    rfl
  change m * C p (omegaHaarCompletion_reminimize p a x) (u,c.idx) =
    I V u + (m + -𝟙)*(L + -M)
  rw [he,hu,current_switch,← hv]
  have hi : I V v = V u + -V v := omegaRealIncomingDrop_step V u c.idx
  rw [hi,add_assoc,neg_add_cancel,add_zero]

def rationalIncoming (a : OmegaHaarAnchorIndex) (means : Word (Child (width a)) → QStar) :
    Word (Child (width a)) → QStar
  | [] => 𝟘
  | c :: w => inv (natCast (width a)) *
      (rationalIncoming a means w + (natCast (width a) + -𝟙)*(means w + -means (c::w)))

theorem actual_rational_incoming (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (means : Word (Child (width a)) → QStar)
    (hm : ∀ w, TreeR.ConvergesTo (inputMean p a x w) (ofQ (means w))) (w : Word (Child (width a))) :
    I (outputPotential p a x) (node a w) = ofQ (rationalIncoming a means w) := by
  induction w with
  | nil =>
      change I (outputPotential p a x) a.root = ofQ (𝟘 : QStar)
      rw [ofQ_zero]
      exact omegaHaarStage_incoming_zero a.root a.b _
  | cons c w ih =>
      let q := natCast (K := QStar) (width a)
      have hq : q ≠ 𝟘 := natCast_succ_ne_zero _
      have hqF : ofQ q ≠ (𝟘 : F) := by
        intro h
        rw [← ofQ_zero] at h
        exact hq (ofQ_injective h)
      have he : I (outputPotential p a x) (node a (c::w)) =
          C p (omegaHaarCompletion_reminimize p a x) (node a w,c.idx) := by
        rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
        exact omegaRealIncomingDrop_step _ _ _
      apply TreeR.mul_left_cancel_of_ne hqF
      rw [he,actual_projected_edge p a x w c _ _ (hm w) (hm (c::w)),ih]
      change _ = ofQ q * ofQ (inv q * (rationalIncoming a means w +
        (q + -𝟙)*(means w + -means (c::w))))
      rw [← ofQ_mul,← mul_assoc,mul_inv_cancel' hq,one_mul]
      simp only [ofQ_add,ofQ_mul,ofQ_one,ofQ_neg]
      rfl

theorem actual_rational_edge (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (means : Word (Child (width a)) → QStar)
    (hm : ∀ w, TreeR.ConvergesTo (inputMean p a x w) (ofQ (means w)))
    (w : Word (Child (width a))) (c : Child (width a)) :
    C p (omegaHaarCompletion_reminimize p a x) (node a w,c.idx) =
      ofQ (rationalIncoming a means (c::w)) := by
  rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
  change omegaRealEdgeDrop (outputPotential p a x) (node a w,c.idx) = _
  rw [← omegaRealIncomingDrop_step]
  exact actual_rational_incoming p a x means hm (c::w)

end LocalStar.Rootless.SectorProjectedBoundary
