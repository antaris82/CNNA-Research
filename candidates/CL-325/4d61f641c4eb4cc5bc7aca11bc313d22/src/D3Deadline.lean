import D3Schedule

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.Schedule

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "N" => OmegaNode o

variable (p : N) (g : FFLateralSite)

theorem lamp_later {κ : F} {x : OmegaHaarNamedEnergyCompletion p} (hx : Live p g x)
    {d t : TreeN} (hd : L d t) :
    lamp p g (orbit p g κ x d) ≤ lamp p g (orbit p g κ x t) := by
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le hd
    clear hd
    induction j with
    | nil =>
        change _ ≤ lamp p g (orbit p g κ x (d+o))
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons i j ih =>
        cases i
        change _ ≤ lamp p g (orbit p g κ x (d+s j))
        rw [TreeN.add_succ]
        exact TreeR.le_trans ih (renew_mono p g κ (live_orbit p g κ hx (d+j)))

theorem partial_earlier {start : TreeN → F → Prop} {κ G : F} {H d t : TreeN}
    (ht : StillPartial p g start κ G H t) (hd : L d t) :
    StillPartial p g start κ G H d := by
    obtain ⟨k,hl,v,hs,h⟩ := ht
    have hu : Live p g (start_cell p g (G*v)) :=
        live_contact p g _ _ (ready_live p g)
    exact ⟨k,hl,v,hs,TreeR.lt_of_le_of_lt (lamp_later p g hu hd) h⟩

theorem completes_later {start : TreeN → F → Prop} {κ G : F} {H d t : TreeN}
    (hk : 𝟙 < κ) (ht : CompleteBy p g start κ G H d) (hd : L d t) :
    CompleteBy p g start κ G H t := by
    obtain ⟨j,rfl⟩ := TreeN.exists_of_le hd
    clear hd
    induction j with
    | nil =>
        change CompleteBy p g start κ G H (d+o)
        rwa [TreeN.add_zero]
    | cons i j ih =>
        cases i
        change CompleteBy p g start κ G H (d+s j)
        rw [TreeN.add_succ]
        intro k hl v hs
        have hu : Live p g (start_cell p g (G*v)) :=
            live_contact p g _ _ (ready_live p g)
        have hw := live_orbit p g κ hu (d+j)
        apply saturated p g hw
        rw [(ih k hl v hs).2,mul_one]
        exact TreeR.le_of_lt hk

theorem partial_precludes {start : TreeN → F → Prop} {κ G : F} {H t : TreeN}
    (ht : StillPartial p g start κ G H t) :
    ¬ CompleteBy p g start κ G H t := by
    intro h
    obtain ⟨k,hl,v,hs,hu⟩ := ht
    rw [(h k hl v hs).2] at hu
    exact TreeR.lt_irrefl _ hu

def Least (P : TreeN → Prop) (j : TreeN) : Prop :=
    P j ∧ ∀ t : TreeN, P t → L j t

theorem logarithmic_band (start : TreeN → F → Prop)
    (legal : ∀ k v, start k v → 𝟘 < v ∧ v ≤ 𝟙)
    {κ G A B : F} (hk : 𝟙 < κ) (hg : 𝟙 ≤ G) (ha : 𝟙 < A) (hb : 𝟙 < B)
    {m : TreeN} (sep : Separation start A m) (hits : Hits start B m) :
    ∃ b c : TreeN, T o b ∧ T o c ∧
        ∀ H : TreeN, L (dyadic (b*s m)) H →
        ∃ n : TreeN, T m n ∧ L (dyadic (b*n)) H ∧ T H (dyadic (b*s n)) ∧
            (∀ t, L t n → StillPartial p g start κ G H t) ∧
            (∀ t, L (s (c*s n)) t → CompleteBy p g start κ G H t) ∧
            ∀ j, Least (CompleteBy p g start κ G H) j → T n j ∧ L j (s (c*s n)) := by
    obtain ⟨b,c,hb',hc',h⟩ := logarithmic_schedule p g start legal hk hg ha hb sep hits
    refine ⟨b,c,hb',hc',?_⟩
    intro H hH
    obtain ⟨n,hn,lo,hi,h₁,h₂⟩ := h H hH
    refine ⟨n,hn,lo,hi,fun _ => partial_earlier p g h₁,
        fun _ => completes_later p g hk h₂,?_⟩
    intro j hj
    refine ⟨?_,hj.2 _ h₂⟩
    rcases TreeN.le_or_lt j n with h|h
    · exact False.elim (partial_precludes p g (partial_earlier p g h₁ h) hj.1)
    · exact h

end CNNA.PaperEWaiting.Schedule
