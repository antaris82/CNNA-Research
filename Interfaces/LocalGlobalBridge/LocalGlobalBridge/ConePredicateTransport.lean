import LocalGlobalBridge.ForwardConeImage
import Rootless_Global.G0qForwardConeClosure

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

def conePredicateImage (axis : Child b)
    (P : Word (Child b) → Prop) (v : OmegaNode axis.idx) : Prop :=
    ∃ w : Word (Child b), P w ∧ wordToOmega axis w = v

theorem conePredicateImage_at_word (axis : Child b)
    (P : Word (Child b) → Prop) (w : Word (Child b)) :
    conePredicateImage axis P (wordToOmega axis w) ↔ P w := by
    constructor
    · intro h
      obtain ⟨u, hu, he⟩ := h
      have huw : u = w := wordToOmega_injective axis he
      rw [huw] at hu
      exact hu
    · intro hw
      exact ⟨w, hw, rfl⟩

theorem conePredicateImage_in_forwardReach (axis : Child b)
    (P : Word (Child b) → Prop) (v : OmegaNode axis.idx)
    (h : conePredicateImage axis P v) : FiniteForwardReach axis v := by
    obtain ⟨w, _, hw⟩ := h
    exact (finiteForwardReach_iff_wordImage axis v).mpr ⟨w, hw⟩

theorem conePredicateImage_restrict (axis : Child b)
    (Q : OmegaNode axis.idx → Prop) (v : OmegaNode axis.idx) :
    conePredicateImage axis (fun w => Q (wordToOmega axis w)) v ↔
        FiniteForwardReach axis v ∧ Q v := by
    constructor
    · intro h
      obtain ⟨w, hw, he⟩ := h
      constructor
      · exact (finiteForwardReach_iff_wordImage axis v).mpr ⟨w, he⟩
      · rw [← he]
        exact hw
    · intro h
      obtain ⟨w, hw⟩ := (finiteForwardReach_iff_wordImage axis v).mp h.1
      refine ⟨w, ?_, hw⟩
      change Q (wordToOmega axis w)
      rw [hw]
      exact h.2

theorem conePredicateImage_subset_iff (axis : Child b)
    (P Q : Word (Child b) → Prop) :
    (∀ v : OmegaNode axis.idx,
      conePredicateImage axis P v → conePredicateImage axis Q v) ↔
    (∀ w : Word (Child b), P w → Q w) := by
    constructor
    · intro h w hw
      have hp : conePredicateImage axis P (wordToOmega axis w) :=
        (conePredicateImage_at_word axis P w).mpr hw
      exact (conePredicateImage_at_word axis Q w).mp
        (h (wordToOmega axis w) hp)
    · intro h v hp
      obtain ⟨w, hw, he⟩ := hp
      exact ⟨w, h w hw, he⟩

theorem conePredicateImage_inter_iff (axis : Child b)
    (P Q : Word (Child b) → Prop) (v : OmegaNode axis.idx) :
    conePredicateImage axis (fun w => P w ∧ Q w) v ↔
      conePredicateImage axis P v ∧ conePredicateImage axis Q v := by
    constructor
    · intro h
      obtain ⟨w, hw, he⟩ := h
      exact ⟨⟨w, hw.1, he⟩, ⟨w, hw.2, he⟩⟩
    · intro h
      obtain ⟨u, hu, heu⟩ := h.1
      obtain ⟨w, hw, hew⟩ := h.2
      have eqw : u = w := wordToOmega_injective axis (heu.trans hew.symm)
      rw [← eqw] at hw
      exact ⟨u, ⟨hu, hw⟩, heu⟩

theorem conePredicateImage_step_closed_iff (axis : Child b)
    (P : Word (Child b) → Prop) :
    (∀ w : Word (Child b), ∀ c : Child b,
       P w → P (c :: w)) ↔
    (∀ v : OmegaNode axis.idx, conePredicateImage axis P v →
      ∀ c : Child b,
        conePredicateImage axis P (omegaStep axis.idx v c.idx)) := by
    constructor
    · intro h w hw c
      obtain ⟨p, hp, he⟩ := hw
      refine ⟨c :: p, h p c hp, ?_⟩
      rw [wordToOmega_cons, he]
    · intro h w c hw
      have hp : conePredicateImage axis P (wordToOmega axis w) :=
        (conePredicateImage_at_word axis P w).mpr hw
      have hc := h (wordToOmega axis w) hp c
      rw [← wordToOmega_cons] at hc
      exact (conePredicateImage_at_word axis P (c :: w)).mp hc

end LocalGlobalBridge
