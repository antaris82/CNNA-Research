import TwoInternalTimes
import Phase3_0193.GenesisDRPRecordPullback
import Phase3_0267.HiddenFeed

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

local notation "X" => ffDRPSourceOnly p g u
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Z" => omegaHaarCompletion_zero p

def slice (x : H) (b : Bool) : H := P (ffDRPRegisterCut g b) x

theorem internal (x : H) (b : Bool) (j : TreeN) :
    mark p (slice p x b) b j ↔ mark p x b j := by
    rw [mark,mark,slice,ff_drp_record_coords_regional,ff_drp_record_coords_regional]

theorem internal_address (k n j : TreeN) (b : Bool) :
    mark p (slice p (world p k n) b) b j ↔ j = n :=
    (internal p _ b j).trans (locate p k n j b)

theorem split (k n : TreeN) :
    A (slice p (world p k n) false) (slice p (world p k n) true) = world p k n ∧
    B (slice p (world p k n) false) (slice p (world p k n) true) = 𝟘 := by
    let a := lobe k
    let b := otherLobe k
    obtain ⟨hl,hr⟩ := ff_drp_register_projection_calibrated_source p g rfl u (TreeN.zero_le u) a b n
    have e := ff_drp_pulled_axes_complete p g rfl u (TreeN.zero_le u) a b n n
    obtain ⟨l,r⟩ := ff_drp_pullback_recovers_source_axes p g rfl u (TreeN.zero_le u) a b n
    rw [l,r] at e
    constructor
    · change A (P _ (W (X a b) (four+n))) (P _ (W (X a b) (four+n))) = W (X a b) (four+n)
      rw [hl,hr,← ff_drp_protected_rounds_add,e]
    · exact CNNA.PaperEHidden.orthogonal p g u (X a b) (X a b) (four+n)

theorem moves (k n : TreeN) (b : Bool) :
    slice p (world p k (s n)) b = T (slice p (world p k n) b) := by
    have h (m : TreeN) := ff_drp_register_projection_calibrated_source p g rfl u
        (TreeN.zero_le u) (lobe k) (otherLobe k) m
    cases b
    · exact (h (s n)).1.trans (congrArg T (h n).1.symm)
    · exact (h (s n)).2.trans (congrArg T (h n).2.symm)

theorem nonzero_slice (k n : TreeN) (b : Bool) :
    slice p (world p k n) b ≠ Z := by
    have h := ((internal_address p k n n b).mpr rfl).1
    intro e
    rw [e,ffDRPRecordCoordinates,omegaHaarCompletion_pair_zero_right,mul_zero] at h
    exact h rfl

theorem continues (k n t : TreeN) : W (world p k n) t = world p k (t+n) := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        exact (congrArg T ih).trans (step_world p _ _)

theorem slice_continues (k n t : TreeN) (b : Bool) :
    W (slice p (world p k n) b) t = slice p (world p k (t+n)) b := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        exact (congrArg T ih).trans (moves p _ _ b).symm

theorem shared_transport (k n t i j : TreeN) (b d : Bool)
    (h : mark p (slice p (world p k n) b) b i)
    (r : mark p (slice p (W (world p k n) t) d) d j) :
    j = t+i ∧
    (∀ a, slice p (W (world p k n) t) a = W (slice p (world p k n) a) t) ∧
    readingsAt p (W (world p k n) t) j = readingsAt p (world p k n) i := by
    rw [continues] at r ⊢
    have hi := (internal_address p k n i b).mp h
    have hj := (internal_address p k (t+n) j d).mp r
    rw [hi,hj]
    refine ⟨rfl,fun a => (slice_continues p k n t a).symm,?_⟩
    rw [decoded _ _ _ _ d (two_hits p _ _ d),decoded _ _ _ _ b (two_hits p _ _ b)]

theorem no_global_intertwining (k : TreeN) (b : Bool) :
    ¬ ∀ x : H, slice p (T x) b = T (slice p x b) := by
    intro h
    have h0 : ∀ t, W Z t = Z := by
        intro t
        have e := ff_drp_protected_rounds_add p g u Z Z t
        rw [omegaHaarCompletion_add_zero] at e
        apply omegaHaarCompletion_pair_ext p
        intro a
        have q := congrArg (fun y => B a y) e
        rw [omegaHaarCompletion_pair_add_right] at q
        rw [omegaHaarCompletion_pair_zero_right]
        exact add_left_cancel (q.symm.trans (add_zero _).symm)
    have all (x : H) (t : TreeN) : slice p (W x t) b = W (slice p x b) t := by
        induction t with
        | nil => rfl
        | cons d t ih =>
            cases d
            exact (h (W x t)).trans (congrArg T ih)
    apply nonzero_slice p k o b
    unfold world PortBridge.run
    rw [all,slice,ff_drp_source_initial_register_dark p g rfl,h0]

end CNNA.JointTransport
