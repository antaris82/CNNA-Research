import Rootless_Global.G668HaarSectorFiniteSupportObstruction
import Rootless_Global.G606HaarShellCrossCoordinates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r178QCutList (F : List (OmegaOrientedEdge TreeN.zero)) (a : OmegaOrientedEdge TreeN.zero → QStar) : List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun e => (e,-a e)) F

theorem r178QCutList_edges (F : List (OmegaOrientedEdge TreeN.zero)) (a : OmegaOrientedEdge TreeN.zero → QStar) :
    mapL Prod.fst (r178QCutList F a) = F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    change e :: mapL Prod.fst (r178QCutList F a) = e :: F
    rw [ih]

def r178QGradientPotential (F : List (OmegaOrientedEdge TreeN.zero)) (a : OmegaOrientedEdge TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 (r178QCutList F a)

theorem r178QGradient_out (F : List (OmegaOrientedEdge TreeN.zero)) (a : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero (r178QGradientPotential F a) e = 𝟘 := by
  unfold r178QGradientPotential
  apply omegaFiniteCutSum_noExterior
  rw [r178QCutList_edges]
  exact he

theorem r178QGradient_in (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (a : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaEdgeDrop TreeN.zero (r178QGradientPotential F a) e = a e := by
  have hnd : NodupL (mapL Prod.fst (r178QCutList F a)) := by rw [r178QCutList_edges]; exact hF
  have hm : InL (e,-a e) (r178QCutList F a) := inL_mapL (fun f => (f,-a f)) he
  unfold r178QGradientPotential
  rw [omegaFiniteCutSum_drop_unique 𝟘 (r178QCutList F a) hnd e (-a e) hm,neg_neg]

def r178SignQ (v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) : QStar :=
  if e = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) then -𝟙 else 𝟙

theorem r178SignQ_cast (v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ofQ (r178SignQ v e) = r164MarkedShellSign v e := by
  unfold r178SignQ r164MarkedShellSign
  by_cases h : e = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  · rw [ite_eq_left h,ite_eq_left h,TreeR.ofQ_neg,TreeR.ofQ_one]
  · rw [ite_eq_right h,ite_eq_right h,TreeR.ofQ_one]

def r178ShellModeQ (v : OmegaNode TreeN.zero) (cs : List TreeN) (e f : OmegaOrientedEdge TreeN.zero) : QStar :=
  (if f = e then 𝟙 else 𝟘) + -((inv (natCast (TreeN.succ (countL cs))) * r178SignQ v e) * r178SignQ v f)

theorem r178MarkedMode_coordQ (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (e f : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs)) (hf : InL f (r164MarkedShellEdges v cs)) :
    r164EdgeCoord p (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) f = TreeR.ofQ (r178ShellModeQ v cs e f) := by
  have hn : omegaHaarCompletion_pair p (r163EdgeUnit p e)
      (r164ShellNormal p (r164MarkedShellEdges v cs) (r164MarkedShellSign v)) = r164MarkedShellSign v e := by
    rw [omegaHaarCompletion_pair_comm]
    exact r164EdgeSum_coord_in p _ (r164MarkedShell_nodup v cs hc) _ e he
  unfold r164MarkedShellProjector
  rw [r164ShellProjection_coord_in p _ (r164MarkedShell_nodup v cs hc) _ _ _ f hf,hn]
  unfold r178ShellModeQ r164MarkedShellReciprocal
  rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,TreeR.ofQ_mul,r178SignQ_cast,r178SignQ_cast]
  by_cases h : f = e
  · subst f
    rw [ite_eq_left rfl,TreeR.ofQ_one]
    exact congrArg (fun x => x + -((TreeR.ofQ (inv (natCast (TreeN.succ (countL cs)))) * r164MarkedShellSign v e) * r164MarkedShellSign v e))
      (r163EdgeUnit_pair_self p e)
  · rw [ite_eq_right h,TreeR.ofQ_zero]
    exact congrArg (fun x => x + -((TreeR.ofQ (inv (natCast (TreeN.succ (countL cs)))) * r164MarkedShellSign v e) * r164MarkedShellSign v f))
      (r163EdgeUnit_pair_distinct p e f h)

def r178MarkedModePotential (v : OmegaNode TreeN.zero) (cs : List TreeN) (e : OmegaOrientedEdge TreeN.zero) : OmegaNode TreeN.zero → QStar :=
  r178QGradientPotential (r164MarkedShellEdges v cs) (r178ShellModeQ v cs e)

theorem r178MarkedMode_supportQ (v : OmegaNode TreeN.zero) (cs : List TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (h : ∀ f, InL f (r164MarkedShellEdges v cs) → InL f F) :
    ∀ f, ¬ InL f F → omegaEdgeDrop TreeN.zero (r178MarkedModePotential v cs e) f = 𝟘 := by
  intro f hf
  exact r178QGradient_out _ _ f (fun hm => hf (h f hm))

theorem r178MarkedMode_completion (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs))
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (h : ∀ f, InL f (r164MarkedShellEdges v cs) → InL f F) :
    r164MarkedShellProjector p v cs (r163EdgeUnit p e) =
      r163FiniteRationalCompletion p F hF (r178MarkedModePotential v cs e) (r178MarkedMode_supportQ v cs e F h) := by
  apply r164EdgeCoord_ext p
  intro f
  rw [r164EdgeCoord_drop p (r163FiniteRationalCompletion p F hF _ _) f,r163FiniteRationalCompletion_drop]
  cases hm : memB f (r164MarkedShellEdges v cs) with
  | true =>
    have hf := (memB_iff f _).mp hm
    rw [r178MarkedMode_coordQ p v cs hc e f he hf]
    change _ = TreeR.ofQ (omegaEdgeDrop TreeN.zero (r178QGradientPotential (r164MarkedShellEdges v cs) (r178ShellModeQ v cs e)) f)
    rw [r178QGradient_in _ (r164MarkedShell_nodup v cs hc) _ f hf]
  | false =>
    have hf := (memB_false_iff f _).mp hm
    unfold r178MarkedModePotential
    rw [r178QGradient_out _ _ f hf,TreeR.ofQ_zero]
    exact r164ShellProjection_coord_out p _ (r164MarkedShell_nodup v cs hc) _ _ _ f hf

theorem r178MarkedMode_twist_entry (p v w : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (e f : OmegaOrientedEdge TreeN.zero)
    (he : InL e (r164MarkedShellEdges v cs)) (hf : InL f (r164MarkedShellEdges w ds))
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (h1 : ∀ x, InL x (r164MarkedShellEdges v cs) → InL x F) (h2 : ∀ x, InL x (r164MarkedShellEdges w ds) → InL x F) :
    r161TwistedPair p a (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) (r164MarkedShellProjector p w ds (r163EdgeUnit p f)) =
      TreeR.ofQ (r178SectorPolarQ a F (r178MarkedModePotential v cs e) (r178MarkedModePotential w ds f)) +
      -omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) (r164MarkedShellProjector p w ds (r163EdgeUnit p f)) := by
  rw [r178MarkedMode_completion p v cs hc e he F hF h1,r178MarkedMode_completion p w ds hd f hf F hF h2]
  exact r178FiniteSector_twist p a F hF _ _ _ _

end Rootless
end LocalStar
