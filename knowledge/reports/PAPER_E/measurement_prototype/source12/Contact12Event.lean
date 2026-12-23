import Contact12Band
import Contact12Train

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEHerald CNNA.PaperEClock CNNA.PaperEPadding
open CNNA.PaperEWindow CNNA.PaperETemporal.GateLedger
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "M" => CNNA.PaperESource.Machine
local notation "A" => CNNA.PaperEActivation.Bench
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {p : N} {c : CNNA.SixArm.Site} (m : M p c) (g : FFLateralSite) (n : TreeN)
    (r : Setup p) (d : TreeN → TreeN) (j : FFLateralSite) (K : F) (y : A p → F)

def actual (t : TreeN) := travel (evolve r) (initial m g n r d) t

def joint (h : TreeN) := watch p j (evolve r) (fun x => passband (y x)) K (initial m g n r d) h

def savedCell (h t a : TreeN) :=
  atAge p j (joint m g n r d j K y h (s t+a)).past a

def errorBound (e : F) := ∀ t, L t (variableBudget r.a r.b n d) →
  Near (y (actual m g n r d t)) (level r (actual m g n r d t)) e

theorem untouched (h t : TreeN) :
    (joint m g n r d j K y h t).data = runAt r n d t := by
  rw [joint,unaltered,common_state]

theorem exactInput : errorBound m g n r d (level r) 𝟘 := by
  intro t _
  rw [Near,add_zero]
  exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩

variable {e : F}

theorem cell_truth (he : margin e) (hk : 𝟘 ≤ K) (hf : 𝟙 ≤ K*lower e)
    (hy : errorBound m g n r d y e) {h t a : TreeN} (ht : L (s t+a) h)
    (hb : L t (variableBudget r.a r.b n d)) :
    (savedCell m g n r d j K y h t a = R p j (s a) ∧ ∃ k, L (s k) n ∧ t = lead d k) ∨
    (savedCell m g n r d j K y h t a = V p j ∧ ¬ ∃ k, L (s k) n ∧ t = lead d k) := by
  have hh := hy t hb
  unfold actual at hh
  rw [common_state] at hh
  have blank (z : level r (runAt r n d t) = 𝟘 ∨ level r (runAt r n d t) = late) :
      savedCell m g n r d j K y h t a = V p j ∧ ¬ ∃ k, L (s k) n ∧ t = lead d k := by
    constructor
    · apply dark j (evolve r) (fun x => passband (y x)) K p (initial m g n r d) ht
      rw [common_state]
      have hv : Near (y (runAt r n d t)) 𝟘 e ∨ Near (y (runAt r n d t)) late e := by
        rcases z with z|z
        · rw [z] at hh; exact Or.inl hh
        rw [z] at hh; exact Or.inr hh
      have off := TreeR.mul_le_mul_of_nonneg_left hk (stop he hv)
      rwa [mul_zero] at off
    rintro ⟨k,hk',h'⟩
    rw [h',at_lead r n d hk'] at z
    rcases z with z|z
    · have hp := early_pos
      rw [z] at hp
      exact TreeR.lt_irrefl _ hp
    have hp := early_late
    rw [z] at hp
    exact TreeR.lt_irrefl _ hp
  rcases trace r n d hb with h0|⟨k,hk',hz,hv⟩|⟨_,_,_,hl⟩
  · exact Or.inr (blank (Or.inl h0))
  · left
    refine ⟨?_,k,hk',hz⟩
    apply bright j (evolve r) (fun x => passband (y x)) K p (initial m g n r d) ht
    rw [hv] at hh
    rw [common_state]
    exact TreeR.le_trans hf (TreeR.mul_le_mul_of_nonneg_left hk (pass he hh))
  exact Or.inr (blank (Or.inr hl))

def record (h t : TreeN) := L (s t) h ∧ lamp p j (savedCell m g n r d j K y h t o) = 𝟙

theorem alignment (he : margin e) (hk : 𝟘 ≤ K) (hf : 𝟙 ≤ K*lower e)
    (hy : errorBound m g n r d y e) :
    aligned n d (record m g n r d j K y (variableBudget r.a r.b n d)) := by
  intro t
  rcases TreeN.le_or_lt (variableBudget r.a r.b n d) t with hb|hb
  · constructor
    · intro hw
      exact False.elim (TreeN.not_lt_of_le hb (TreeN.lt_of_succ_le hw.1))
    · rintro ⟨k,hk',h'⟩
      have a : L (s t) (variableBudget r.a r.b n d) := by
        rw [h']
        exact TreeN.le_trans (lead_prior d (TreeN.lt_of_succ_le hk')) (TreeN.le_add_left _ _)
      exact False.elim (TreeN.not_lt_of_le hb (TreeN.lt_of_succ_le a))
  have hs := TreeN.succ_le_of_lt hb
  have h0 : L (s t+o) (variableBudget r.a r.b n d) := by rwa [TreeN.add_zero]
  rcases cell_truth m g n r d j K y he hk hf hy h0 (TreeN.le_of_lt hb) with ⟨on',ho⟩|⟨off,ho⟩
  · exact ⟨fun _ => ho,fun _ => ⟨hs,(congrArg (lamp p j) on').trans (lamp_record p j _)⟩⟩
  constructor
  · intro hm
    have hh := hm.2
    rw [off,lamp_ready] at hh
    exact False.elim (TreeR.lt_irrefl _ (hh ▸ (TreeR.zero_lt_one (K:=QStar))))
  exact fun hv => False.elim (ho hv)

end CNNA.PaperETrigger
