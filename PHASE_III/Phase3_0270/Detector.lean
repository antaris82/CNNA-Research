import Phase3_0270.Stability
import Phase3_0270.Band
import Phase3_0270.Latency

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

open CNNA.IntrinsicCounter LocalGate
local notation "U" => omegaHaarCompletion_responseStep

def Small (l h : TreeN) : Prop :=
  (l = u ∧ h = o) ∨ (l = o ∧ h = o) ∨ (l = o ∧ h = u)

def Signal (p : N) (i : Bool) (x y : V p) : Prop :=
  let T := capacity (recover p x)
  ∃ b l h l' h', Tick (SyncOmega.timing p x y) b ∧ Small l h ∧ Small l' h' ∧
    Fits T (visible p i x y) l h ∧ Fits T (visible p i x (U p A B y)) l' h' ∧
    b+h'+l=h+l'+u

def fires (p : N) (q : C) (i : Bool) (n : TreeN) : Prop :=
  Signal p i (journey p q o) (journey p q n)

theorem tick_unique {x : F} {a b : TreeN} (ha : Tick x a) (hb : Tick x b) : a = b := by
  have hn : (𝟘 : F) ≠ H := fun h => TreeR.not_lt_of_le (h ▸ TreeR.le_refl 𝟘) c109_half_pos
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact ha.2.trans hb.2.symm
  · exact False.elim (hn (ha.1.symm.trans hb.1))
  · exact False.elim (hn (hb.1.symm.trans ha.1))
  · exact ha.2.trans hb.2.symm

theorem small_cut (p : N) (i : Bool) (q : C) (n : TreeN) (hp : 𝟘 < capacity q)
    (ha : Stable q i n) : ∃ l h, Small l h ∧ Fits (capacity q) (offsetRead p q i n) l h := by
  obtain ⟨_,t,_,ht,_⟩ := parity_step n
  have hb := phase_band i q n hp
  rw [← offset_eq p] at hb
  rcases ternary hp ha (split_meter p i q n t ht) hb with hf|hf|hf
  · exact ⟨u,o,Or.inl ⟨rfl,rfl⟩,hf⟩
  · exact ⟨o,o,Or.inr (Or.inl ⟨rfl,rfl⟩),hf⟩
  · exact ⟨o,u,Or.inr (Or.inr ⟨rfl,rfl⟩),hf⟩

theorem signal_iff (p : N) (q : C) (i : Bool) (n : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i n) (hb : Stable q i (s n)) :
    fires p q i n ↔ pick i (s n) = pick i n + u := by
  have hv : U p A B (journey p q n) = journey p q (s n) :=
    (omegaHaarCompletion_responseIterate_succ p A B n _).symm
  obtain ⟨b,ht,_,_,_,he⟩ := read_event p i q n _ _ _ _ hp ha hb
  unfold fires Signal
  dsimp only
  rw [read_journey,turn_zero,hv]
  constructor
  · rintro ⟨a,l,h,l',h',ht',_,_,hl,hr,hd⟩
    rw [tick_unique ht' ht] at hd
    exact (he l h l' h' hl hr).2.mpr hd
  · intro hm
    obtain ⟨l,h,sl,hl⟩ := small_cut p i q n hp ha
    obtain ⟨l',h',sr,hr⟩ := small_cut p i q (s n) hp hb
    exact ⟨b,l,h,l',h',ht,sl,sr,hl,hr,(he l h l' h' hl hr).2.mp hm⟩

theorem pulse_iff (p : N) (q : C) (i : Bool) (n : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i (s n)) (hb : Stable q i (s (s n))) :
    fires p q i (s n) ↔ pulse (feed i) n = u := by
  have he : pick i (s (s n)) = pick i (s n) + pulse (feed i) n := by
    rw [pick_run,pick_run]
    rfl
  rw [signal_iff p q i _ hp ha hb,he]
  exact ⟨TreeN.add_left_cancel,congrArg (fun x => pick i (s n)+x)⟩

theorem initial_silence (p : N) (q : C) (i : Bool)
    (hp : 𝟘 < capacity q) (hb : Stable q i u) : ¬fires p q i o := by
  rw [signal_iff p q i o hp (blank q i hp) hb,(no_initial_offset i).1,TreeN.zero_add]
  intro hc
  change pick i u = u at hc
  have hg := (identified i u).1
  rw [hc,TreeR.natR_one] at hg
  have h : eval (weightPrefix (feed i) u) = H := by
    rw [← ideal_history]
    change 𝟘+deposit i (turn ideal o) = H
    rw [zero_add,turn_zero]
    cases i
    · change H*(𝟙*𝟙) = H
      rw [one_mul,mul_one]
    · change H*((-𝟙)*(-𝟙)) = H
      rw [neg_mul,mul_neg (𝟙 : F),neg_neg,one_mul,mul_one]
  rw [h] at hg
  have hl := TreeR.add_lt_add_right H c109_half_pos
  rw [zero_add,c109_half_double] at hl
  exact TreeR.not_lt_of_le hg hl

end CNNA.PaperEPrototype
