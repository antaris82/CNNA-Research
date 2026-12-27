import StrictHistory
import Phase3_0231.CL229OtherRoot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open CNNA.PreferenceMargin

namespace CNNA.CriticalHistory

local notation "o" => TreeN.zero
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i

def common (r : H) := U r = r ∧ V r = r

def exterior (c : TreeN) := r163EdgeUnit p (p,c)

theorem omitted (c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity o)) :
    common p i (exterior p c) := by
    refine ⟨RootLayer.omitted_fixed p o TreeN.one c hc,?_⟩
    unfold W1 exterior v
    rw [RootLayer.rebase_unit, OtherRoot.outside_fixed _ _ _ _ _ (omega_not_inCone_child_parent o p i.idx),
        RootLayer.rebase_unit]

theorem carried (r : H) (h : common p i r) (w : List Bool) : run r w = r := by
    induction w with
    | nil => rfl
    | cons b w ih =>
        cases b
        · change U (run r w) = r
          rw [ih,h.1]
        · change V (run r w) = r
          rw [ih,h.2]

theorem invariant (r : H) (h : common p i r) (x : H) (w : List Bool) :
    B r (run x w) = B r x := by
    have e := WordTransport.word_pair p i w r x
    rw [carried p i r h w] at e
    exact e

theorem cost_blind (r : H) (h : common p i r) (x : H) : J (A x r) = J x := by
    have hs : JoinedMean.Stable p i r := by
        unfold JoinedMean.Stable first second triple
        rw [h.1,h.1,h.1,h.2,h.2,h.2]
        exact ⟨rfl,rfl⟩
    unfold ConflictDynamics.cost
    rw [ContrastMemory.C_add,(ContrastMemory.C_kernel p i r).mpr hs,omegaHaarCompletion_add_zero]

theorem translate (r : H) (h : common p i r) (x : H) (w : List Bool) :
    run (A x r) w = A (run x w) r := by
    rw [EdgeLift.maps_add p (fun y => run y w) (WordTransport.word_pair p i w),
        carried p i r h w]

theorem history (r : H) (h : common p i r) (x : H) (w : List Bool) :
    valid p i (A x r) 𝟘 w ↔ valid p i x 𝟘 w := by
    have hu (v : List Bool) : J (U (run (A x r) v)) = J (U (run x v)) := by
        change J (run (A x r) (false :: v)) = J (run x (false :: v))
        rw [translate p i r h, cost_blind p i r h]
    have hv (v : List Bool) : J (V (run (A x r) v)) = J (V (run x v)) := by
        change J (run (A x r) (true :: v)) = J (run x (true :: v))
        rw [translate p i r h, cost_blind p i r h]
    induction w with
    | nil => exact Iff.rfl
    | cons b w ih =>
        cases b
        · rw [(rule p i _ w).1,(rule p i x w).1,hu,hv]
          exact and_congr ih Iff.rfl
        · rw [(rule p i _ w).2,(rule p i x w).2,hu,hv]
          exact and_congr ih Iff.rfl

theorem same_choices_distinct_reads (c d : TreeN)
    (hc : ¬ TreeN.PathLT c (r248Arity o)) (hd : ¬ TreeN.PathLT d (r248Arity o))
    (hne : d ≠ c) (x : H) (w : List Bool) :
    (valid p i (A x (exterior p c)) 𝟘 w ↔ valid p i (A x (exterior p d)) 𝟘 w) ∧
    B (exterior p c) (run (A x (exterior p c)) w) = B (exterior p c) x + 𝟙 ∧
    B (exterior p c) (run (A x (exterior p d)) w) = B (exterior p c) x := by
    have h := omitted p i c hc
    have k := omitted p i d hd
    refine ⟨(history p i _ h x w).trans (history p i _ k x w).symm,?_⟩
    rw [invariant p i _ h, invariant p i _ h, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right]
    unfold exterior
    rw [r163EdgeUnit_pair_self,r163EdgeUnit_pair_distinct p (p,c) (p,d)
        (fun e => hne (congrArg Prod.snd e)),add_zero]
    exact ⟨rfl,rfl⟩

end CNNA.CriticalHistory
