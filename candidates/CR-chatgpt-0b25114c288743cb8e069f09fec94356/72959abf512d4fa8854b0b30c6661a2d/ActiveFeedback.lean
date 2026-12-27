import ActiveLaw
import IndependentCuts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open CNNA.PreferenceMargin CNNA.UniformFoil ListOps

local notation "Edge" => OmegaOrientedEdge o
local notation "cut" => r164EdgeProjection p

def response (w : List Bool) (x : H) := M (run x w)

def withRest (w : List Bool) (x r : H) : F :=
    let a := response p i w x
    let b := response p i w r
    (E a + B a b) + (B a b + E b)

theorem superpose (w : List Bool) (x r : H) :
    E (response p i w (A x r)) = withRest p i w x r := by
    have e (a b : H) : E (A a b) = (E a + B a b) + (B a b + E b) := by
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_comm p b a,omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_self]
    have h := EdgeLift.maps_add p (fun y => run y w) (WordTransport.word_pair p i w) x r
    unfold response
    rw [h,M_add,e]
    rfl

theorem restore (x y : H) : A y (D x y) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_comm (B w x),← add_assoc,add_neg_cancel,zero_add]

theorem complete_read (x y : H) (w : List Bool) :
    E (response p i w x) = withRest p i w y (D x y) := by
    have e := superpose p i w y (D x y)
    rwa [restore] at e

theorem feedback (x : H) (l : List Edge) (w : List Bool) :
    let a := cut l x
    let r := D x a
    (valid p i x 𝟘 (false::w) ↔ valid p i x 𝟘 w ∧
        withRest p i (true::w) a r < withRest p i (false::w) a r) ∧
    (valid p i x 𝟘 (true::w) ↔ valid p i x 𝟘 w ∧
        withRest p i (false::w) a r < withRest p i (true::w) a r) ∧
    (critical p i (run x w) ↔ withRest p i (false::w) a r = withRest p i (true::w) a r) := by
    intro a r
    have hu : leftPower p i (run x w) = withRest p i (false::w) a r :=
        complete_read p i x a (false::w)
    have hv : rightPower p i (run x w) = withRest p i (true::w) a r :=
        complete_read p i x a (true::w)
    rw [← hu,← hv,critical,equal_half,← (winning p i _).1,← (winning p i _).2]
    constructor
    · exact ⟨fun h => ⟨h.1,True.intro,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    exact ⟨⟨fun h => ⟨h.1,True.intro,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩,Iff.rfl⟩

theorem finite_lock (x : H) (w : List Bool) (hw : valid p i x 𝟘 w) :
    ∃ l : List Edge, (∃ t, ∀ j, TreeN.PathLE t j → covers l (omegaEdgeExhaustion j)) ∧
        ∀ m : List Edge, NodupL m → covers l m →
            valid p i (cut m x) 𝟘 w ∧
            (∀ v, valid p i (cut m x) 𝟘 v → v.length = w.length → v = w) ∧
            (∀ b u, w = b::u → ¬ critical p i (run (cut m x) u)) := by
    obtain ⟨l,hl⟩ := independent_lock p i x w hw
    refine ⟨l,possible l,?_⟩
    intro m hm h
    obtain ⟨ha,hb⟩ := hl m hm h
    refine ⟨ha,hb,?_⟩
    intro b u e
    rw [e] at ha
    exact strict_avoids p i _ u b ha

end CNNA.ActiveResponse
