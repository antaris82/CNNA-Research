import Herald12Band

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

open CNNA.PaperETemporal.GateLedger

local notation "lt" => TreeN.PathLT

def ordinal (E : TreeN → Prop) : TreeN → TreeN → Prop
  | [], t => E t ∧ ∀ j, lt j t → ¬ E j
  | _::k, t => E t ∧ ∃ v, ordinal E k v ∧ lt v t ∧ ∀ a, lt v a → lt a t → ¬ E a

def aligned (E : TreeN → Prop) := ∀ t, E t ↔ ∃ k, L (s k) n ∧ t = lead d k

theorem lead_prior {i j : TreeN} (h : lt i j) :
    L (s (lead d i)) (elapsed d (tick j)) := by
  have hh : L (s (s (s (tick i)))) (tick j) :=
    TreeN.le_trans (TreeN.le_succ _) (CNNA.DotActiveDetector.tick_mono (TreeN.succ_le_of_lt h))
  exact TreeN.le_trans (TreeN.le_add (s (lead d i)) (d (s (s (tick i))))) (clock_mono d hh)

theorem lead_mono {i j : TreeN} (h : lt i j) : lt (lead d i) (lead d j) :=
  TreeN.lt_of_succ_le (TreeN.le_trans (lead_prior d h)
    (clock_mono d (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))

theorem lead_order {i j : TreeN} (h : lt (lead d i) (lead d j)) : lt i j := by
  rcases TreeN.lt_or_eq_or_gt i j with hi|hi|hi
  · exact hi
  · rw [hi] at h
    exact False.elim (TreeN.lt_irrefl _ h)
  exact False.elim (TreeN.lt_irrefl _ (TreeN.lt_trans h (lead_mono d hi)))

theorem indexed {E : TreeN → Prop} (he : aligned n d E) (k t : TreeN) :
    ordinal E k t ↔ L (s k) n ∧ t = lead d k := by
  induction k generalizing t with
  | nil =>
    constructor
    · rintro ⟨h,hf⟩
      obtain ⟨j,hj,rfl⟩ := (he _).mp h
      rcases TreeN.eq_or_lt_of_le (TreeN.zero_le j) with hz|hz
      · rw [← hz] at hj ⊢
        exact ⟨hj,rfl⟩
      have hi := lead_mono d hz
      have h₀ : L (s o) n := TreeN.le_trans (TreeN.succ_le_of_lt hz)
        (TreeN.le_trans (TreeN.le_succ _) hj)
      exact False.elim (hf _ hi ((he _).mpr ⟨o,h₀,rfl⟩))
    · rintro ⟨hn,rfl⟩
      refine ⟨(he _).mpr ⟨o,hn,rfl⟩,?_⟩
      intro j hj hw
      obtain ⟨i,_,rfl⟩ := (he _).mp hw
      exact TreeN.not_lt_of_le (TreeN.zero_le _) (lead_order d hj)
  | cons a k ih =>
    cases a
    change ordinal E (s k) t ↔ _
    constructor
    · rintro ⟨h,v,hv,hlt,hm⟩
      obtain ⟨j,hj,rfl⟩ := (he _).mp h
      obtain ⟨_,rfl⟩ := (ih _).mp hv
      have hz := TreeN.succ_le_of_lt (lead_order d hlt)
      rcases TreeN.eq_or_lt_of_le hz with hh|hh
      · rw [← hh] at hj ⊢
        exact ⟨hj,rfl⟩
      have hu : L (s (s k)) n := TreeN.le_trans (TreeN.succ_le_of_lt hh)
        (TreeN.le_trans (TreeN.le_succ _) hj)
      exact False.elim (hm _ (lead_mono d (TreeN.lt_succ_self k)) (lead_mono d hh)
        ((he _).mpr ⟨s k,hu,rfl⟩))
    · rintro ⟨hn,rfl⟩
      refine ⟨(he _).mpr ⟨s k,hn,rfl⟩,lead d k,
          (ih _).mpr ⟨TreeN.le_trans (TreeN.le_succ _) hn,rfl⟩,
          lead_mono d (TreeN.lt_succ_self k),?_⟩
      intro j hp hq hw
      obtain ⟨i,_,rfl⟩ := (he _).mp hw
      exact TreeN.not_lt_of_le (TreeN.succ_le_of_lt (lead_order d hp)) (lead_order d hq)

def labels (y : TreeN → F) (t : TreeN) :=
  L t (variableBudget r.a r.b n d) ∧ band (y t)

theorem decoder {y : TreeN → F} {e : F} (he : margin e)
    (hy : ∀ t, L t (variableBudget r.a r.b n d) → Near (y t) (level r (runAt r n d t)) e) :
    aligned n d (labels r n d y) := by
  intro t
  constructor
  · rintro ⟨ht,h⟩
    exact (robust r n d ht he (hy t ht)).mp h
  · rintro ⟨k,hk,rfl⟩
    have hu : L (lead d k) (variableBudget r.a r.b n d) :=
      TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (lead_prior d (TreeN.lt_of_succ_le hk))
        (TreeN.le_add_left _ _))
    exact ⟨hu,(robust r n d hu he (hy _ hu)).mpr ⟨k,hk,rfl⟩⟩

theorem exact_source :
    aligned n d (labels r n d (fun t => level r (runAt r n d t))) := by
  have hm : margin 𝟘 := by
    rw [margin,zero_add,add_zero]
    exact ⟨early_pos,early_late⟩
  apply decoder r n d hm
  intro t _
  rw [Near,add_zero]
  exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩

end CNNA.PaperEHerald
