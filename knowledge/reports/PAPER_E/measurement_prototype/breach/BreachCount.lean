import BreachStages
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperERegeneration CNNA.PaperECompletion CNNA.PaperEExact.Four
namespace CNNA.PaperEBreach
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "D" => (𝟙+𝟙:F)
local notation "K" => (CNNA.PaperEExact.kappa CNNA.PaperEExact.two)
local notation "Ready" => ffDRPPhaseReady
variable (p : N) (g : FFLateralSite)
local notation "u" => TreeN.one

inductive Tally : List (H p) → TreeN → TreeN → Prop where
  | none : Tally [] o o
  | skip {v xs n m} : lamp p g v = 𝟘 → Tally xs n m → Tally (v::xs) n m
  | lit {v xs n m} : 𝟘 < lamp p g v → lamp p g v < 𝟙 → Tally xs n m → Tally (v::xs) (s n) m
  | full {v xs n m} : lamp p g v = 𝟙 → Tally xs n m → Tally (v::xs) (s n) (s m)

private theorem zero_high {v : H p} (h : lamp p g v = 𝟘) (hh : 𝟘 < lamp p g v) : False := by
    rw [h] at hh
    exact TreeR.lt_irrefl _ hh

private theorem one_low {v : H p} (h : lamp p g v = 𝟙) (hh : lamp p g v < 𝟙) : False := by
    rw [h] at hh
    exact TreeR.lt_irrefl _ hh

private theorem disjoint {v : H p} (h : lamp p g v = 𝟙) (hh : lamp p g v = 𝟘) : False :=
    zero_high p g hh (by rw [h]; exact TreeR.zero_lt_one)

theorem tally_unique {xs : List (H p)} {n m j f : TreeN} (h : Tally p g xs n m)
    (e : Tally p g xs j f) : n = j ∧ m = f := by
    induction h generalizing j f with
    | none => cases e; exact ⟨rfl,rfl⟩
    | skip hz _ ih =>
        cases e with
        | skip _ u₀ => exact ih u₀
        | lit hp _ _ => exact False.elim (zero_high p g hz hp)
        | full hu _ => exact False.elim (disjoint p g hu hz)
    | lit hp hl _ ih =>
        cases e with
        | skip hz _ => exact False.elim (zero_high p g hz hp)
        | lit _ _ u₀ => exact ⟨congrArg s (ih u₀).1,(ih u₀).2⟩
        | full hu _ => exact False.elim (one_low p g hu hl)
    | full hu _ ih =>
        cases e with
        | skip hz _ => exact False.elim (disjoint p g hu hz)
        | lit _ hl _ => exact False.elim (one_low p g hu hl)
        | full _ u₀ => exact ⟨congrArg s (ih u₀).1,congrArg s (ih u₀).2⟩

theorem tally_dark {xs : List (H p)} (h : Dark p g xs) : Tally p g xs o o := by
    induction xs with
    | nil => exact .none
    | cons v xs ih =>
        have h₀ : lamp p g v = 𝟘 := by rw [h.1,lamp_ready]
        exact .skip h₀ (ih h.2)

def Breach (early late rest : List (H p)) : Prop :=
    Tally p g early u o ∧ Tally p g late TreeN.two o ∧ Tally p g rest TreeN.two TreeN.two ∧
    𝟙 < eWeight ∧ eWeight < D ∧ 𝟙 < lWeight ∧ lWeight < D ∧
    mass p g early + 𝟙 < lWeight ∧ D + -lWeight < 𝟙 + -mass p g early ∧
    mass p g rest = D ∧ FullSlots p g rest TreeN.two

theorem count_stages {before early late rest : List (H p)} (h : Stages p g before early late rest) :
    Breach p g early late rest := by
    obtain ⟨v,w,hd,he,hv,hv₀,hv₁,e₀,e₁,l₀,l₁,hf,hl,_,hw₀,hw₁,hr₀,hr₁,hs,_,h₁,_,h₂,hm,hu⟩ := h
    have hc := tally_dark p g hd
    refine ⟨?_,?_,?_,e₀,e₁,l₀,l₁,?_,hf,hm,hu⟩
    · rw [he]
      exact .lit hv₀ hv₁ hc
    · rw [hl]
      exact .lit hw₀ hw₁ (.lit hr₀ hr₁ hc)
    · rw [hs]
      exact .skip (lamp_ready p g) (.full h₁ (.full h₂ hc))
    · rw [he,mass,hv,dark_mass p g hd,add_zero]
      exact crosses
end CNNA.PaperEBreach
