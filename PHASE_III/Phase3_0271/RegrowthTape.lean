import Phase3_0271.RegrowthEnd
import Phase3_0271.ActiveTape

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound

variable (p : N) (g : FFLateralSite)

def recoat (κ : F) (xs : List (H p)) := xs.map (renew p g κ)

def tape (κ P K : F) (Y : TreeN → F) : TreeN → List (H p)
  | [] => []
  | _::t =>
    let xs := tape κ P K Y t
    fresh p g P K (Y (s t)) xs :: recoat p g κ xs

def seed (κ P K : F) (Y : TreeN → F) (t : TreeN) :=
    fresh p g P K (Y (s t)) (tape p g κ P K Y t)

def slot : TreeN → List (H p) → H p
  | [], [] => Ready p g
  | [], v::_ => v
  | _::_, [] => Ready p g
  | _::n, _::xs => slot n xs

theorem seed_live (κ P K : F) (Y : TreeN → F) (t : TreeN) :
    Live p g (seed p g κ P K Y t) :=
    live_contact p g _ _ (ready_live p g)

theorem recoat_cost (κ : F) (xs : List (H p)) : cost p (recoat p g κ xs) = cost p xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
        change E p (renew p g κ v) + cost p (recoat p g κ xs) = E p v + cost p xs
        rw [ih,renew_cost]

theorem recoat_settled (κ : F) {xs : List (H p)} (h : settledTape p g xs) :
    recoat p g κ xs = shift p g xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
        change renew p g κ v :: recoat p g κ xs = Roll p g v :: shift p g xs
        rw [ih h.2]
        rcases h.1 with e|⟨a,e⟩
        · rw [e,renew_dark,ff_drp_phase_release_round_ready]
        · rw [e,renew_stored p g κ (.old a)]

theorem slot_recoat (κ : F) (n : TreeN) (xs : List (H p)) :
    slot p g n (recoat p g κ xs) = renew p g κ (slot p g n xs) := by
    induction n generalizing xs with
    | nil =>
        cases xs with
        | nil => exact (renew_dark p g κ).symm
        | cons => rfl
    | cons h n ih =>
        cases xs with
        | nil => exact (renew_dark p g κ).symm
        | cons _ xs => exact ih xs

theorem retained (κ P K : F) (Y : TreeN → F) (t n : TreeN) :
    slot p g n (tape p g κ P K Y (s t+n)) = orbit p g κ (seed p g κ P K Y t) n := by
    induction n with
    | nil =>
        change slot p g o (tape p g κ P K Y (s t+o)) = _
        rw [TreeN.add_zero]
        rfl
    | cons h n ih =>
        cases h
        change slot p g (s n) (tape p g κ P K Y (s t+s n)) = _
        rw [TreeN.add_succ]
        change slot p g n (recoat p g κ (tape p g κ P K Y (s t+n))) = _
        rw [slot_recoat,ih]
        rfl

theorem tape_finished {κ : F} (hk : 𝟙 < κ) (P K : F) (Y : TreeN → F) (t : TreeN)
    (hl : 𝟘 < lamp p g (seed p g κ P K Y t)) :
    ∃ n : TreeN, ∀ m : TreeN,
        Stored p g (slot p g (n+m) (tape p g κ P K Y (s t+(n+m)))) ∧
        lamp p g (slot p g (n+m) (tape p g κ P K Y (s t+(n+m)))) = 𝟙 := by
    obtain ⟨n,hs⟩ := finished p g hk (seed_live p g κ P K Y t) hl
    refine ⟨n,fun m => ?_⟩
    rw [retained]
    exact ⟨(hs m).1,(hs m).2.1⟩

def same (κ P K : F) (Y : TreeN → F) (t : TreeN) :=
    tape p g κ P K Y t = walk p g P K Y t ∧ settledTape p g (walk p g P K Y t)

variable {p g} {κ P K : F} {Y : TreeN → F} {t : TreeN}

theorem same_seed (h : same p g κ P K Y t) :
    seed p g κ P K Y t = output p g P K Y t := by
    rw [seed,h.1,output]

theorem same_next (h : same p g κ P K Y t)
    (hb : output p g P K Y t = Ready p g ∨ ∃ a, output p g P K Y t = Rec p g (s a)) :
    same p g κ P K Y (s t) := by
    constructor
    · change seed p g κ P K Y t :: recoat p g κ (tape p g κ P K Y t) =
        output p g P K Y t :: shift p g (walk p g P K Y t)
      rw [same_seed h,h.1,recoat_settled p g κ h.2]
    · exact ⟨hb,(advance p g h.2).1⟩

theorem same_symbol (h : same p g κ P K Y t) {b : TreeN}
    (hb : output p g P K Y t = symbol p g b) :
    same p g κ P K Y (s t) := by
    cases b with
    | nil => exact same_next h (Or.inl hb)
    | cons => exact same_next h (Or.inr ⟨o,hb⟩)

end CNNA.PaperERegeneration
