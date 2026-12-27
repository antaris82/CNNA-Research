import InternalObservers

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

theorem read_add (x y : H) (b : Bool) (j : TreeN) :
    D (A x y) b j = D x b j + D y b j := by
    rw [ffDRPRecordCoordinates,ffDRPRecordCoordinates,ffDRPRecordCoordinates,
        omegaHaarCompletion_pair_add_right,left_distrib]

def incoming (l : TreeN) := ffDRPSourceOnly p g u (lobe l) (otherLobe l)

def loaded (k n l : TreeN) := A (world p k n) (incoming p l)

theorem unseen (k n l : TreeN) (b : Bool) :
    slice p (loaded p k n l) b = slice p (world p k n) b := by
    rw [loaded,slice,slice,incoming,omegaHaarCompletion_reminimize_add,
        ff_drp_source_initial_register_dark p g rfl,omegaHaarCompletion_add_zero]

theorem same_start (k n l j : TreeN) (b : Bool) :
    mark p (loaded p k n l) b j ↔ j = n := by
    rw [← internal p _ b j,unseen,internal_address]

theorem later (k n l : TreeN) : W (loaded p k n l) four =
    A (world p k (four+n)) (world p l o) := by
    rw [loaded,ff_drp_protected_rounds_add,continues]
    rfl

theorem two_addresses (k n l : TreeN) (b : Bool) :
    let y := W (loaded p k n l) four
    mark p y b (four+n) ∧ mark p y b o ∧ four+n ≠ o := by
    refine ⟨(old_mark p _ b n four).mpr ((same_start p k n l n b).mpr rfl),?_,by intro a; cases a⟩
    change mark p (W (loaded p k n l) four) b o
    rw [later,mark,read_add,read_add,
        dark p k (four+n) o b (by intro a; cases a) (by intro a; cases a),
        dark p k (four+n) (s o) b (by intro a; cases a) (by intro a; cases a),
        zero_add,zero_add]
    exact two_hits p l o b

theorem new_strip (k n l : TreeN) :
    strip p (W (loaded p k n l) four) o = strip p (world p l o) o := by
    have e (b : Bool) (j : TreeN) (a : j ≠ four+n) (r : j ≠ s (four+n)) :
        D (W (loaded p k n l) four) b j = D (world p l o) b j := by
        rw [later,read_add,dark p _ _ _ _ a r,zero_add]
    rw [strip,strip,e false o (by intro a; cases a) (by intro a; cases a),
        e true o (by intro a; cases a) (by intro a; cases a),
        e false (s o) (by intro a; cases a) (by intro a; cases a),
        e true (s o) (by intro a; cases a) (by intro a; cases a)]

theorem old_strip (x : H) (j t : TreeN) : strip p (W x t) (t+j) = strip p x j := by
    induction t with
    | nil => rfl
    | cons a t ih =>
        cases a
        exact (shift_strip p (W x t) (t+j)).trans ih

theorem initial_strip (k n l : TreeN) :
    strip p (loaded p k n l) n = strip p (world p k n) n := by
    have e (b : Bool) (j : TreeN) : D (loaded p k n l) b j = D (world p k n) b j := by
        rw [← ff_drp_record_coords_regional p g,← ff_drp_record_coords_regional p g (world p k n)]
        exact congrArg (fun y => D y b j) (unseen p k n l b)
    rw [strip,strip,e,e,e,e]

theorem two_clocks (k n l : TreeN) :
    let y := W (loaded p k n l) four
    readingsAt p y (four+n) = readingsAt p y o ↔ k = l := by
    have e := (old_strip p (loaded p k n l) n four).trans (initial_strip p k n l)
    have h := identify_phase p k l n o n o false true (two_hits p _ _ _) (two_hits p _ _ _)
    dsimp only
    unfold readingsAt at h ⊢
    rw [e,new_strip]
    exact h

theorem no_local_forecast (b : Bool) :
    ¬ ∃ test : H → H → Prop, ∀ x : H, test (slice p x false) (slice p x true) ↔
        mark p (W x four) b o := by
    rintro ⟨test,h⟩
    have r := (h (loaded p o o o)).mpr (two_addresses p o o o b).2.1
    rw [unseen,unseen] at r
    have v := (h (world p o o)).mp r
    rw [continues] at v
    have q := (locate p o (four+o) o b).mp v
    cases q

end CNNA.JointTransport
