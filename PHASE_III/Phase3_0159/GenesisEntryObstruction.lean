import Phase3_0159.GenesisFirstDetectorEffects
import Phase3_0158.SharedRecordFirstJointGram
import Phase3_0158.SharedRecordBankDark
import Phase3_0158.SharedRecordBankScalarQ

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "M" => ffAutoDualMark
local notation "A" => ffAutoDual
local notation "of" => TreeR.ofQ

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def ffFirstEntry (z : TreeZ) (b : Bool) (x : H (oZ z)) : TreeR QStar :=
    B (oZ z) (M z b TreeN.zero) (A z x)

def ffFirstAlgebraicExclusive (z : TreeZ) (x : H (oZ z)) : Prop :=
    ffFirstEntry z false x = 𝟘 ∨ ffFirstEntry z true x = 𝟘

def ffFirstFullInitialDark (z : TreeZ) (x : H (oZ z)) : Prop :=
    ffBothCutDark (oZ z) x ∧ ∀ a n, B (oZ z) x (M z a n) = 𝟘

theorem ff_first_entry_add (z : TreeZ) (b : Bool) (x y : H (oZ z)) :
    ffFirstEntry z b (J (oZ z) x y) = ffFirstEntry z b x + ffFirstEntry z b y := by
    unfold ffFirstEntry
    rw [← ff_aut_dual_back_adj,omegaHaarCompletion_pair_add_right,
        ff_aut_dual_back_adj,ff_aut_dual_back_adj]

theorem ff_additive_preparation_cannot_force_exclusive (z : TreeZ) (K : H (oZ z) → Prop)
    (hadd : ∀ {x y}, K x → K y → K (J (oZ z) x y))
    (l r : H (oZ z)) (hl : K l) (hr : K r)
    (hl₀ : ffFirstEntry z true l = 𝟘) (hl₁ : ffFirstEntry z false l ≠ 𝟘)
    (hr₀ : ffFirstEntry z false r = 𝟘) (hr₁ : ffFirstEntry z true r ≠ 𝟘) :
    ∃ x : H (oZ z), K x ∧ ¬ ffFirstAlgebraicExclusive z x := by
    refine ⟨J (oZ z) l r,hadd hl hr,?_⟩
    intro he
    rcases he with h | h
    · rw [ff_first_entry_add,hr₀,add_zero] at h
      exact hl₁ h
    · rw [ff_first_entry_add,hl₀,zero_add] at h
      exact hr₁ h

local notation "R" => bankRatQ
local notation "nThree" => TreeN.succ TreeN.two
local notation "nFour" => TreeN.succ nThree
local notation "nFive" => TreeN.succ nFour
local notation "nEight" => TreeN.succ (TreeN.succ (TreeN.succ nFive))
local notation "nNine" => TreeN.succ nEight

def ffEntryThird : TreeR QStar := of (R TreeN.one nThree)
def ffEntryNinth : TreeR QStar := of (R TreeN.one nNine)

private theorem ff_entry_third_square : ffEntryThird * ffEntryThird = ffEntryNinth := by
    unfold ffEntryThird ffEntryNinth
    rw [← TreeR.ofQ_mul]
    exact congrArg of (bankRat_mul TreeN.one TreeN.two TreeN.one TreeN.two)

private theorem ff_entry_visible_as_ratio : ffCutVisibleRate = of (R nFour nNine) := rfl

private theorem ff_entry_dark_as_ratio : ffDarkRate = of (R nFive nNine) := rfl

private theorem ff_entry_weights_sum : ffCutVisibleRate + ffEntryNinth = ffDarkRate := by
    rw [ff_entry_visible_as_ratio,ffEntryNinth,ff_entry_dark_as_ratio,← TreeR.ofQ_add]
    exact congrArg of (bankRat_add nFour TreeN.one nNine)

private theorem ff_entry_ratio_nine_nonzero (n : TreeN) : of (R (TreeN.succ n) nNine) ≠ 𝟘 := by
    intro h
    rw [← TreeR.ofQ_zero] at h
    have hq := congrArg (fun a : QStar => a * natCast nNine) (TreeR.ofQ_injective h)
    change R (TreeN.succ n) nNine * natCast nNine = 𝟘 * natCast nNine at hq
    rw [bankRat_times,zero_mul] at hq
    exact TField.natCast_succ_ne_zero n hq

private theorem ff_entry_ninth_nonzero : ffEntryNinth ≠ 𝟘 :=
    ff_entry_ratio_nine_nonzero TreeN.zero

private theorem ff_entry_larger_weight_nonzero : ffCutVisibleRate ≠ 𝟘 := by
    rw [ff_entry_visible_as_ratio]
    exact ff_entry_ratio_nine_nonzero nThree

def ffEntryUnitAmplitudes (b : Bool) : TreeR QStar :=
    if b then ffEntryThird else ffDarkRho

def ffEntryUnitState (z : TreeZ) : H (oZ z) :=
    ffFirstJointInput z ffEntryUnitAmplitudes

theorem ff_first_input_full_dark (z : TreeZ) (f : Bool → TreeR QStar) :
    ffFirstFullInitialDark z (ffFirstJointInput z f) := by
    refine ⟨(ff_first_joint_exact z f).1,?_⟩
    intro a n
    exact ff_joint_history_bank_dark z (fun i => ffDarkRateInv * f i.1) ffBothFirstSlots a n

theorem ff_first_full_dark_add (z : TreeZ) (x y : H (oZ z))
    (hx : ffFirstFullInitialDark z x) (hy : ffFirstFullInitialDark z y) :
    ffFirstFullInitialDark z (J (oZ z) x y) := by
    refine ⟨?_,?_⟩
    · intro b
      change omegaHaarCompletion_reminimize (oZ z) (ffSharedCut (oZ z) b) (J (oZ z) x y) =
        omegaHaarCompletion_zero (oZ z)
      rw [omegaHaarCompletion_reminimize_add,hx.1 b,hy.1 b,omegaHaarCompletion_add_zero]
    · intro b n
      rw [omegaHaarCompletion_pair_add_left,hx.2 b n,hy.2 b n,add_zero]

def ffFirstSideUnit (z : TreeZ) (a : Bool) : H (oZ z) :=
    ffFirstJointInput z (fun b => if b = a then 𝟙 else 𝟘)

theorem ff_first_side_unit_reads (z : TreeZ) (a : Bool) :
    ffFirstFullInitialDark z (ffFirstSideUnit z a) ∧
    ffFirstEntry z a (ffFirstSideUnit z a) = 𝟙 ∧
    ffFirstEntry z (!a) (ffFirstSideUnit z a) = 𝟘 := by
    unfold ffFirstSideUnit
    let f : Bool → TreeR QStar := fun b => if b = a then 𝟙 else 𝟘
    have h (b : Bool) : ffFirstEntry z b (ffFirstJointInput z f) = f b :=
        (ff_first_joint_exact z f).2.1 b
    refine ⟨ff_first_input_full_dark z f,?_,?_⟩
    · exact (h a).trans (ite_eq_left rfl)
    · exact (h (!a)).trans (ite_eq_right (by cases a <;> decide))

theorem ff_entry_unit_state_energy (z : TreeZ) : B (oZ z) (ffEntryUnitState z) (ffEntryUnitState z) = 𝟙 := by
    unfold ffEntryUnitState
    have h := (ff_first_joint_exact z ffEntryUnitAmplitudes).2.2
    rw [h]
    change ffDarkRateInv * (ffDarkRho*ffDarkRho + ffEntryThird*ffEntryThird) = 𝟙
    rw [ff_cut_rho_square,ff_entry_third_square,ff_entry_weights_sum]
    rw [mul_comm]
    exact ff_dark_rate_mul_inv

theorem ff_entry_weight_identification (z : TreeZ) (b : Bool) (x : H (oZ z)) :
    ffDualWeight z b TreeN.one (A z x) = ffFirstEntry z b x * ffFirstEntry z b x := by
    rfl

theorem ff_first_input_attains_early_capacity (z : TreeZ) (f : Bool → TreeR QStar) :
    let x := ffFirstJointInput z f
    ffDualWeight z false TreeN.one (A z x) + ffDualWeight z true TreeN.one (A z x) =
        ffDarkRate * B (oZ z) x x := by
    dsimp only
    have hg (b : Bool) : ffFirstEntry z b (ffFirstJointInput z f) = f b :=
        (ff_first_joint_exact z f).2.1 b
    have h := (ff_first_joint_exact z f).2.2
    rw [ff_entry_weight_identification,ff_entry_weight_identification,hg false,hg true,h,
        ← mul_assoc,ff_dark_rate_mul_inv,one_mul]

theorem ff_entry_unit_registered_weights (z : TreeZ) :
    ffDualWeight z false TreeN.one (A z (ffEntryUnitState z)) = ffCutVisibleRate ∧
    ffDualWeight z true TreeN.one (A z (ffEntryUnitState z)) = ffEntryNinth := by
    have h := (ff_first_joint_exact z ffEntryUnitAmplitudes).2.1
    have hg (b : Bool) : ffFirstEntry z b (ffEntryUnitState z) = ffEntryUnitAmplitudes b := h b
    constructor
    · rw [ff_entry_weight_identification,hg]
      exact ff_cut_rho_square
    · rw [ff_entry_weight_identification,hg]
      exact ff_entry_third_square

theorem ff_entry_unit_registered_total (z : TreeZ) :
    ffDualWeight z false TreeN.one (A z (ffEntryUnitState z)) +
      ffDualWeight z true TreeN.one (A z (ffEntryUnitState z)) = ffDarkRate := by
    obtain ⟨hl,hr⟩ := ff_entry_unit_registered_weights z
    rw [hl,hr,ff_entry_weights_sum]

theorem ff_entry_unit_remainder (z : TreeZ) :
    B (oZ z) (ffEntryUnitState z) (ffFirstResponseUnregistered (oZ z) (ffEntryUnitState z)) =
        ffCutVisibleRate := by
    let x := ffEntryUnitState z
    have hd : ffBothCutDark (oZ z) x := (ff_first_input_full_dark z ffEntryUnitAmplitudes).1
    unfold ffFirstResponseUnregistered
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        ff_first_response_registered_read z false _ hd,ff_first_response_registered_read z true _ hd,
        ff_entry_unit_registered_total,ff_entry_unit_state_energy,ff_first_response_floor_value]

theorem ff_entry_unit_nonexclusive (z : TreeZ) :
    ¬ ffFirstAlgebraicExclusive z (ffEntryUnitState z) := by
    intro h
    obtain ⟨hl,hr⟩ := ff_entry_unit_registered_weights z
    rcases h with h | h
    · rw [ff_entry_weight_identification,h,zero_mul] at hl
      exact ff_entry_larger_weight_nonzero hl.symm
    · rw [ff_entry_weight_identification,h,zero_mul] at hr
      exact ff_entry_ninth_nonzero hr.symm

theorem ff_entry_unit_both_records_persist (z : TreeZ) (n : TreeN) :
    let y := ffAutoDualRepeat z n (A z (ffEntryUnitState z))
    ffDualWeight z false (ffAutAge true n) y = ffCutVisibleRate ∧
    ffDualWeight z true (ffAutAge true n) y = ffEntryNinth := by
    dsimp only
    have h (b : Bool) :
        ffDualWeight z b (ffAutAge true n) (ffAutoDualRepeat z n (A z (ffEntryUnitState z))) =
          ffDualWeight z b TreeN.one (A z (ffEntryUnitState z)) :=
        (ff_aut_dual_first_record z b n _).trans (ff_aut_dual_entry z b _).symm
    obtain ⟨hl,hr⟩ := ff_entry_unit_registered_weights z
    exact ⟨(h false).trans hl,(h true).trans hr⟩

theorem ff_no_universal_unit_dark_single_entry (z : TreeZ) :
    ¬ ∀ x : H (oZ z), ffFirstFullInitialDark z x → B (oZ z) x x = 𝟙 →
      ffFirstAlgebraicExclusive z x := by
    intro h
    exact ff_entry_unit_nonexclusive z
      (h (ffEntryUnitState z) (ff_first_input_full_dark z ffEntryUnitAmplitudes)
        (ff_entry_unit_state_energy z))

def ffFirstLabelReading (z : TreeZ) (x : H (oZ z)) : TreeR QStar × TreeR QStar :=
    (ffDualWeight z false TreeN.one (A z x),ffDualWeight z true TreeN.one (A z x))

theorem ff_no_exchange_covariant_weight_selector (z : TreeZ)
    (pick : TreeR QStar × TreeR QStar → Bool)
    (h : ∀ x : H (oZ z), ffFirstFullInitialDark z x →
        (ffFirstLabelReading z x).1 ≠ 𝟘 → (ffFirstLabelReading z x).2 ≠ 𝟘 →
        (ffFirstLabelReading z x).1 + (ffFirstLabelReading z x).2 = ffDarkRate * B (oZ z) x x →
        pick ((ffFirstLabelReading z x).2,(ffFirstLabelReading z x).1) =
            !(pick (ffFirstLabelReading z x))) : False := by
    let x := ffFirstJointInput z (fun _ => ffEntryThird)
    have hx : ffFirstFullInitialDark z x := ff_first_input_full_dark z _
    have hm (b : Bool) : ffFirstEntry z b x = ffEntryThird :=
        (ff_first_joint_exact z (fun _ => ffEntryThird)).2.1 b
    have hs : ffFirstLabelReading z x =
        (ffEntryThird*ffEntryThird,ffEntryThird*ffEntryThird) := by
      unfold ffFirstLabelReading
      rw [ff_entry_weight_identification,ff_entry_weight_identification,hm,hm]
    have hp : ffEntryThird*ffEntryThird ≠ 𝟘 := by
        rw [ff_entry_third_square]
        exact ff_entry_ninth_nonzero
    have hl : (ffFirstLabelReading z x).1 ≠ 𝟘 := by rw [hs]; exact hp
    have ht : (ffFirstLabelReading z x).2 ≠ 𝟘 := by rw [hs]; exact hp
    have hc : (ffFirstLabelReading z x).1 + (ffFirstLabelReading z x).2 = ffDarkRate * B (oZ z) x x :=
        ff_first_input_attains_early_capacity z (fun _ => ffEntryThird)
    have hr := h x hx hl ht hc
    rw [hs] at hr
    have hn (t : Bool) : t ≠ !t := by cases t <;> decide
    exact hn _ hr

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_entry_add
#print axioms LocalStar.Rootless.ff_additive_preparation_cannot_force_exclusive
#print axioms LocalStar.Rootless.ff_first_input_full_dark
#print axioms LocalStar.Rootless.ff_entry_unit_state_energy
#print axioms LocalStar.Rootless.ff_entry_unit_registered_weights
#print axioms LocalStar.Rootless.ff_entry_unit_registered_total
#print axioms LocalStar.Rootless.ff_entry_unit_nonexclusive
#print axioms LocalStar.Rootless.ff_no_universal_unit_dark_single_entry
#print axioms LocalStar.Rootless.ff_no_exchange_covariant_weight_selector

#print axioms LocalStar.Rootless.ff_entry_unit_remainder

#print axioms LocalStar.Rootless.ff_entry_unit_both_records_persist

#print axioms LocalStar.Rootless.ff_first_full_dark_add
#print axioms LocalStar.Rootless.ff_first_side_unit_reads

#print axioms LocalStar.Rootless.ff_first_input_attains_early_capacity
