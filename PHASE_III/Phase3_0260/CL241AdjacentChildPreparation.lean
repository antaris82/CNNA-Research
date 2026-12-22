import Phase3_0260.CL241AdjacentPreparedState
import Phase3_0260.CL241AdjacentConeSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentChildPreparation
open Energy SComplex AdjacentPreparedState AdjacentConeSupport RootBlockFlowSpan

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "AddV" => omegaHaarCompletion_add
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "R" => omegaHaarCompletion_rebase
local notation "C" => r164EdgeCoord
local notation "branch" => omegaStep TreeN.zero

theorem rebasePreservesEdgeCoordinate (p v : N) (X : H p) (f : OmegaOrientedEdge TreeN.zero) :
    C v (R p v X) f = C p X f := by
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_edgeDrop]

theorem rebaseTail (p v r : N) (k : TreeN) : R p v (T p r k) = T v r k := by
  apply r164EdgeCoord_ext
  intro f
  rw [rebasePreservesEdgeCoordinate]
  let n := TreeN.succ (Word.depth (omegaModeRelativeWord r f.1))
  let L := omegaSectorEdgeCut TreeN.zero r (r248Arity k) n
  cases h : memB f L with
  | false =>
    have hn : ∀ m, ¬ InL f (omegaSectorEdgeCut TreeN.zero r (r248Arity k) m) := fun m hm =>
      (memB_false_iff f L).mp h (p3cf_cut_canonical_bound r k f m hm)
    rw [p3ck_tail_off_cut p r k f hn,p3ck_tail_off_cut v r k f hn]
  | true =>
    obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ ((memB_iff f L).mp h)
    subst f
    rw [p3ck_tail_selected,p3ck_tail_selected]

def preparedChild (u : N) (k m : TreeN) (i : J k) : H (branch u i.idx) :=
  R u (branch u i.idx) (StarCompression.turn u k m (U u (u,i.idx)))

def coneCoefficient (k : TreeN) (i : J k) : TreeR QStar :=
  omegaRealTwo * TreeR.ofQ (𝟙 + -inv (r249P k)) * TreeR.ofQ (initialWeight k i i)

def preparedConePart (u : N) (k : TreeN) (i : J k) : H (branch u i.idx) :=
  let v := branch u i.idx
  S v (coneCoefficient k i) (T v v k)

theorem preparedConePartSplits (u : N) (k : TreeN) (i : J k) :
    let v := branch u i.idx
    preparedConePart u k i =
      S v (coneCoefficient k i)
        (p3bFiniteLinearSum v (Child.enum (r248Arity k))
          (fun j => p3ckUnitFlow v (branch v j.idx) k)
          (fun _ => TreeR.ofQ (inv (omegaNoteArity (TreeN.succ k))))) := by
  dsimp only [preparedConePart]
  rw [radialTailSplitsAtChildren (branch u i.idx) k]

theorem preparedChildSplitFixedResidual (u : N) (k m d e : TreeN) (i : J k) :
    let v := branch u i.idx
    let x := preparedChild u k m i
    let y := preparedConePart u k i
    let z := D v x y
    x = AddV v y z ∧ StarCompression.turn v d e z = z := by
  let v := branch u i.idx
  let x := preparedChild u k m i
  let y := preparedConePart u k i
  let z := D v x y
  change x = AddV v y z ∧ StarCompression.turn v d e z = z
  constructor
  · apply omegaHaarCompletion_pair_ext v
    intro X
    unfold z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      add_comm (E v X y),LocalStar.sub_add_cancel']
  · apply turnFixesComplementOfCone
    intro f hf
    unfold z r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left]
    change C v x f + -C v y f = 𝟘
    unfold x preparedChild
    rw [rebasePreservesEdgeCoordinate,preparedStateChildConeCoordinate u k m i f hf]
    have ht : C u (T u v k) f = C v (T v v k) f := by
      rw [← rebasePreservesEdgeCoordinate u v,rebaseTail]
    change coneCoefficient k i * C u (T u v k) f + -C v y f = 𝟘
    rw [ht]
    unfold y preparedConePart r164EdgeCoord
    rw [omegaHaarCompletion_pair_scale_left,add_neg_cancel]

end LocalStar.Rootless.AdjacentChildPreparation
