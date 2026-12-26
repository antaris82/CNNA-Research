import Phase3_0265.CycleMargins

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "W" => ffLateralIn p c.g.second
local notation "H" => next p c b
local notation "U" => run p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def sameReady (x z : V p) : Prop := Radiative.equalCore p c x z ∧ B p M x = B p M z

def samePrefix (x z : V p) (n : TreeN) : Prop :=
    sameReady p c x z ∧ u x = u z ∧ ∀ j, TreeN.PathLT j n → LoadedContact.feed p c x j = LoadedContact.feed p c z j

theorem same_ready_contact {x z : V p} (h : sameReady p c x z) (hp : u x = u z) (hi : i x = i z) :
    sameReady p c (H x) (H z) ∧ I (G x) = I (G z) := by
    obtain ⟨hc,hd⟩ := h
    obtain ⟨he,hf⟩ := Radiative.same_contact p c b hc hp hi
    obtain ⟨hl,hb,hy⟩ := hc
    have hu : LoadedContact.control p c x = LoadedContact.control p c z := by unfold LoadedContact.control;rw [hp,hi]
    have hh := Radiative.read p c x
    rw [hu,hl,hb,← Radiative.read p c z] at hh
    have hdon := congrArg Prod.fst hh
    dsimp only at hdon
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,hf⟩
    · rw [next_reserve,next_reserve,hd]
    · rw [next_bank,next_bank];exact he.2.1
    · rw [next_return,next_return];exact he.2.2
    · rw [next_donor,next_donor,hdon]

theorem run_pilot (x : V p) (n : TreeN) : u (U x n) = u x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change u (U x (s n)) = _
        rw [run_succ,next_pilot,ih]

theorem run_inlet (x : V p) (n j : TreeN) : B p (W j) (U x n) = B p (W (j+n)) x := by
    induction n generalizing j with
    | nil => change B p (W j) x = B p (W (j+o)) x; rw [TreeN.add_zero]
    | cons h n ih =>
        cases h
        change B p (W j) (U x (s n)) = B p (W (j+s n)) x
        rw [run_succ,next_inlet,ih,TreeN.succ_add,TreeN.add_succ]

theorem run_arrival (x : V p) (n : TreeN) : i (U x n) = LoadedContact.feed p c x n := by
    cases n with
    | nil => rfl
    | cons h n =>
        cases h
        change i (U x (s n)) = B p (W n) x
        rw [run_succ,next_slot,run_inlet,TreeN.zero_add]

theorem prefix_core (x z : V p) (n : TreeN) (he : samePrefix p c x z n) :
    sameReady p c (U x n) (U z n) := by
    induction n with
    | nil => exact he.1
    | cons h n ih =>
        cases h
        obtain ⟨hc,hp,hf⟩ := he
        have hn := TreeN.lt_succ_self n
        have hh := ih ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj hn)⟩
        have hPilot : u (U x n) = u (U z n) := by rw [run_pilot,run_pilot,hp]
        have hSlot : i (U x n) = i (U z n) := by rw [run_arrival,run_arrival,hf n hn]
        change sameReady p c (U x (s n)) (U z (s n))
        rw [run_succ,run_succ]
        exact (same_ready_contact p c b hh hPilot hSlot).1

theorem prefix_fresh (x z : V p) (h n : TreeN) (he : samePrefix p c x z h) (hn : TreeN.PathLT n h) :
    I (G (U x n)) = I (G (U z n)) := by
    obtain ⟨hc,hp,hf⟩ := he
    have hh := prefix_core p c b x z n ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj hn)⟩
    have hPilot : u (U x n) = u (U z n) := by rw [run_pilot,run_pilot,hp]
    have hSlot : i (U x n) = i (U z n) := by rw [run_arrival,run_arrival,hf n hn]
    exact (same_ready_contact p c b hh hPilot hSlot).2

theorem prefix_record (x z : V p) (h n j : TreeN) (he : samePrefix p c x z h) (hn : TreeN.PathLT n h) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U x (s n+j))) =
        B p (R (s j)) (P p (SiblingCapture.recordCut c) (U z (s n+j))) := by
    rw [permanent,permanent,prefix_fresh p c b x z h n he hn]

theorem prefix_debit (x z : V p) (n : TreeN) (he : samePrefix p c x z (s n)) :
    B p A (U x n)*B p A (U x n) + -(B p A (Radiative.contact p c (U x n))*B p A (Radiative.contact p c (U x n))) =
    B p A (U z n)*B p A (U z n) + -(B p A (Radiative.contact p c (U z n))*B p A (Radiative.contact p c (U z n))) := by
    obtain ⟨hc,hp,hf⟩ := he
    have hn := TreeN.lt_succ_self n
    have hh := prefix_core p c b x z n ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj hn)⟩
    have hPilot : u (U x n) = u (U z n) := by rw [run_pilot,run_pilot,hp]
    have hSlot : i (U x n) = i (U z n) := by rw [run_arrival,run_arrival,hf n hn]
    have hcontrol : LoadedContact.control p c (U x n) = LoadedContact.control p c (U z n) := by unfold LoadedContact.control;rw [hPilot,hSlot]
    have hread := Radiative.read p c (U x n)
    rw [hcontrol,hh.1.1,hh.1.2.1,← Radiative.read p c (U z n)] at hread
    have h := congrArg Prod.fst hread
    dsimp only at h
    rw [hh.1.1,h]

end CNNA.Radiative.DonorReload
