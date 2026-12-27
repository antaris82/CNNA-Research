import Phase3_0271.H12Latency
import Phase3_0271.RegrowthBench

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
namespace CNNA.PaperECompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "D" => (𝟙+𝟙:F)

variable (p : N) (g : FFLateralSite)

inductive FullSlots : List (H p) → TreeN → Prop where
  | none : FullSlots [] o
  | skip {v xs n} : FullSlots xs n → FullSlots (v::xs) n
  | keep {v xs n} : Stored p g v → lamp p g v = 𝟙 → FullSlots xs n → FullSlots (v::xs) (s n)

def linked : List (H p) → Prop
  | [] => True
  | v::xs => Live p g v ∧ linked xs

theorem recoat_live (κ : F) {xs : List (H p)} (h : linked p g xs) :
    linked p g (recoat p g κ xs) ∧ mass p g xs ≤ mass p g (recoat p g κ xs) := by
    induction xs with
    | nil => exact ⟨trivial,TreeR.le_refl _⟩
    | cons v xs ih =>
        obtain ⟨ht,hm⟩ := ih h.2
        exact ⟨⟨live_contact p g _ _ h.1,ht⟩,TreeR.add_le_add (renew_mono p g κ h.1) hm⟩

theorem tape_live (κ P K : F) (Y : TreeN → F) (t : TreeN) :
    linked p g (tape p g κ P K Y t) := by
    induction t with
    | nil => trivial
    | cons i t ih =>
        cases i
        exact ⟨seed_live p g κ P K Y t,(recoat_live p g κ ih).1⟩

def aged (κ : F) (d : TreeN) (xs : List (H p)) := xs.map (fun v => orbit p g κ v d)

theorem tail_slots (κ P K : F) (Y : TreeN → F) (t d : TreeN) :
    ∃ ys : List (H p), tape p g κ P K Y (t+d) =
        ys ++ aged p g κ d (tape p g κ P K Y t) := by
    induction d with
    | nil =>
        refine ⟨[],?_⟩
        change tape p g κ P K Y (t+o) = []
            ++ List.map (fun v : H p => orbit p g κ v o) (tape p g κ P K Y t)
        rw [TreeN.add_zero,List.nil_append]
        exact (List.map_id _).symm
    | cons i d ih =>
        cases i
        obtain ⟨ys,hy⟩ := ih
        refine ⟨seed p g κ P K Y (t+d) :: recoat p g κ ys,?_⟩
        change tape p g κ P K Y (t+s d) = _
        rw [TreeN.add_succ]
        change seed p g κ P K Y (t+d) :: recoat p g κ (tape p g κ P K Y (t+d)) = _
        rw [hy,recoat,List.map_append,aged,List.map_map]
        rfl

theorem keep_count {xs : List (H p)} {n : TreeN} (h : FullSlots p g xs n)
    (ys : List (H p)) : FullSlots p g (ys ++ xs) n := by
    induction ys with
    | nil => exact h
    | cons _ _ ih => exact .skip ih

theorem select_slots {κ : F} (hk : 𝟙 < κ) (d : TreeN) {xs : List (H p)} (hx : linked p g xs) :
    ∃ n : TreeN, FullSlots p g (aged p g κ (s d) xs) n ∧
        amplifier κ d * mass p g xs ≤ amplifier κ d * num n + D * num (depth p xs) := by
    induction xs with
    | nil =>
        refine ⟨o,.none,?_⟩
        change amplifier κ d * 𝟘 ≤ amplifier κ d * num o + D*num o
        rw [show num o = 𝟘 from rfl,mul_zero,mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons v xs ih =>
        obtain ⟨n,hs,hh⟩ := ih hx.2
        have h₀ : (𝟙:F) < D := by
            have u := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
            rwa [zero_add] at u
        have hn : num (depth p (v::xs)) = num (depth p xs) + 𝟙 := by
            change num (s (depth p xs)) = _
            rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]
        rcases TreeR.lt_cotrans (amplifier κ d * lamp p g v) h₀ with h|h
        · obtain ⟨hv,hl⟩ := completed p g hk hx.1 d (TreeR.le_of_lt h)
          refine ⟨s n,.keep hv hl hs,?_⟩
          have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (amplifier_pos hk d))
              (lamp_bounds p g hx.1).2
          rw [mul_one] at h₁
          have h₂ := TreeR.add_le_add_left (amplifier κ d) (TreeR.le_of_lt twice_pos)
          rw [add_zero] at h₂
          have u := TreeR.add_le_add hh (TreeR.le_trans h₁ h₂)
          rw [add_add_add_comm,← left_distrib,add_comm (mass p g xs)] at u
          rw [mass,hn,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,
              left_distrib _ (num n),left_distrib _ (num (depth p xs)),mul_one,mul_one]
          exact u
        · refine ⟨n,.skip hs,?_⟩
          have u := TreeR.add_le_add hh (TreeR.le_of_lt h)
          rw [← left_distrib,add_comm (mass p g xs),add_assoc] at u
          rw [mass,hn,left_distrib _ (num (depth p xs)),mul_one]
          exact u

theorem tape_slots {κ : F} (hk : 𝟙 < κ) (P K : F) (Y : TreeN → F) (t d : TreeN) :
    ∃ n : TreeN, FullSlots p g (tape p g κ P K Y (t+s d)) n ∧
        amplifier κ d * mass p g (tape p g κ P K Y t) ≤ amplifier κ d * num n + D*num t := by
    obtain ⟨ys,hy⟩ := tail_slots p g κ P K Y t (s d)
    obtain ⟨n,h,hm⟩ := select_slots p g hk d (tape_live p g κ P K Y t)
    rw [depth_tape] at hm
    rw [hy]
    exact ⟨n,keep_count p g h ys,hm⟩

end CNNA.PaperECompletion
