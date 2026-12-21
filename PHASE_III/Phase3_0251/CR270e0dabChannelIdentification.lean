import Phase3_0251.CR270e0dabMaxwellChannel
import Phase3_0251.CR270e0dabGGain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.ClosedReturn
namespace CNNA.MaxwellChannel

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "Y" => ffLateralOut p h
local notation "W" => ffLateralIn p h
local notation "T" => round p c b

local notation "R" => outgoing p c
local notation "I" => incoming p c
local notation "E" => electric p c
local notation "M" => magnetic p c

def linearRead (x y : F) (z : V p) (j : TreeN) := x * R z j + y * I z j

local notation "A" => linearRead p c

def hasCharacteristics (x y u v : F) : Prop :=
    ∀ (z : V p) (j : TreeN),
    A x y (T z) (s j) + A u v (T z) (s j) = A x y z j + A u v z j ∧
    A x y (T z) j + -(A u v (T z) j) = A x y z (s j) + -(A u v z (s j))

theorem linear_iff (x y u v : F) :
    hasCharacteristics p c b x y u v ↔ u = x ∧ v = -y := by
    constructor
    · intro hc
      have hw := (hc (W o) o).1
      have hy := (hc (Y (s o)) (s o)).2
      unfold linearRead at hw hy
      rw [shift_in,shift_out] at hw hy
      unfold outgoing incoming at hw hy
      have hn : s (s o) ≠ o := TreeN.succ_ne_zero _
      have hn' : s (s (s o)) ≠ s o := fun he => hn (TreeN.succ_injective he)
      simp only [cl104_gVW,cl104_gWWne p h _ _ hn,cl104_gWW,mul_zero,
          mul_one,zero_add] at hw
      simp only [cl104_gWV,cl104_gVVne p h _ _ hn',cl104_gVV,mul_zero,
          mul_one,add_zero,neg_zero] at hy
      exact ⟨(eq_of_add_neg_eq_zero hy).symm,(neg_eq_of_add_eq_zero hw.symm).symm⟩
    · rintro ⟨rfl,rfl⟩ z j
      unfold linearRead
      rw [shift_out,shift_in,shift_in]
      constructor
      · rw [neg_mul,neg_mul,add_add_add_comm,add_neg_cancel,add_zero,
            add_add_add_comm,add_neg_cancel,add_zero]
      · rw [neg_add,neg_add,add_add_add_comm,add_neg_cancel,zero_add,
            add_add_add_comm,add_neg_cancel,zero_add]

theorem normalized_unique (x y u v : F) (hc : hasCharacteristics p c b x y u v)
    (hy : A x y (Y (s o)) o = 𝟙) (hw : A x y (W o) o = 𝟙) :
    ∀ z j, A x y z j = E z j ∧ A u v z j = M z j := by
    obtain ⟨rfl,rfl⟩ := (linear_iff p c b x y u v).mp hc
    unfold linearRead outgoing incoming at hy hw
    rw [cl104_gVV,cl104_gWV,mul_one,mul_zero,add_zero] at hy
    rw [cl104_gVW,cl104_gWW,mul_zero,zero_add,mul_one] at hw
    intro z j
    unfold linearRead electric magnetic
    rw [hy,hw,one_mul,one_mul,neg_mul,one_mul]
    exact ⟨rfl,rfl⟩

theorem readout_obstruction :
    let z := SourceRecordBirth.tuned p c b
    ClosedReturn.clean p c z ∧
    (∀ n, PersistentRecordFeedback.phaseLabel p c (PersistentRecordFeedback.orbit p c b z n) ≠ 𝟘) ∧
    ClosedReturn.record p c (T z) ≠ 𝟘 ∧ ClosedReturn.fresh p c (T z) = 𝟘 ∧
    ClosedReturn.fresh p c (T (T z)) ≠ 𝟘 ∧
    ∀ a d : F, a ≠ 𝟘 →
        a * ClosedReturn.record p c (T z) ≠ d * ClosedReturn.fresh p c (T z) := by
    dsimp only
    obtain ⟨hf,hr,_,hnext⟩ := SourceRecordBirth.tuned_dark_then_regeneration p c b
    have hu := SourceRecordBirth.amplitude_ne b
    have hn : ClosedReturn.record p c (T (SourceRecordBirth.tuned p c b)) ≠ 𝟘 := by
        rw [hr]
        exact TreeR.mul_ne_zero' hu hu
    refine ⟨⟨SourceRecordBirth.capture_right_slot p c b _ _ _,
        SourceRecordBirth.capture_right_inlet p c b _ _ _⟩,
        SourceRecordBirth.tuned_label_nonzero p c b,hn,hf,hnext,?_⟩
    intro a d ha
    rw [hf,mul_zero]
    exact TreeR.mul_ne_zero' ha hn

open LocalStar.Rootless.PaperG

theorem no_creator_match (w : TreeN → F) (r : F) (hc : gainBracket p h w r) :
    ¬ ∀ j, read (act w false (PaperG.mode p h (s j))) = T (Y (s j)) := by
    intro hm
    have hw (j : TreeN) : w (s j) = 𝟙 := by
        have hh := hm j
        rw [raise_mode,shift_axis] at hh
        have he := congrArg (B p (Y (s (s j)))) hh
        rw [omegaHaarCompletion_pair_scale_right,cl104_gVV,mul_one] at he
        exact he
    obtain ⟨h0,hstep⟩ := (gain_bracket_iff_uniform p h w r).mp hc
    have hr := hstep (s o)
    rw [hw,hw,add_neg_cancel] at hr
    have h1 := hstep o
    rw [hw,one_mul,h0,← hr,neg_zero,add_zero] at h1
    exact TreeR.zero_ne_one h1.symm

theorem prefix_separate :
    gainBracket p h (gainFromPrefix p h) 𝟙 ∧
    ¬ ∀ j, read (act (gainFromPrefix p h) false (PaperG.mode p h (s j))) = T (Y (s j)) :=
    ⟨gain_from_prefix_bracket p h,no_creator_match p c b _ _ (gain_from_prefix_bracket p h)⟩

end CNNA.MaxwellChannel
