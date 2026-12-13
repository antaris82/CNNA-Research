import Phase3_0159.GenesisFiniteDetectorEffects
import Phase3_0158.SharedRecordBankDark

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => ffAutoDualMark
local notation "D" => ffJointDark

def ffGenesisAddStored (z : TreeZ) (x : H (O z))
    (b : Bool) (k : TreeN) (c : TreeR QStar) : H (O z) :=
    J (O z) x (S (O z) c (M z b k))

theorem ff_genesis_stored_no_future_feedback (z : TreeZ) (x : H (O z))
    (b : Bool) (k : TreeN) (c : TreeR QStar) (i : ffHistorySlot) :
    B (O z) (M z i.1 TreeN.zero)
        (ffAutoDualRepeat z (TreeN.succ i.2) (ffGenesisAddStored z x b k c)) =
    B (O z) (M z i.1 TreeN.zero) (ffAutoDualRepeat z (TreeN.succ i.2) x) := by
    rw [← ff_hist_sample_adjoint,← ff_hist_sample_adjoint]
    unfold ffGenesisAddStored
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_aut_dual_precursor_dark,mul_zero,add_zero]

theorem ff_genesis_stored_projected_silent (z : TreeZ) (b : Bool) (k : TreeN)
    (i : ffHistorySlot) : B (O z) (ffJointRow z i) (M z b k) = 𝟘 := by
    exact ff_joint_precursor_bank_dark z i.1 i.2 b k

theorem ff_genesis_stored_effect_coord (z : TreeZ) (x : H (O z))
    (b : Bool) (k : TreeN) (c : TreeR QStar) (i : ffHistorySlot) :
    ffFiniteResponseCoord z (ffGenesisAddStored z x b k c) i = ffFiniteResponseCoord z x i := by
    unfold ffFiniteResponseCoord ffGenesisAddStored
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_genesis_stored_projected_silent,mul_zero,add_zero]

theorem ff_genesis_stored_registered_energy (z : TreeZ) (x : H (O z))
    (b : Bool) (k : TreeN) (c : TreeR QStar) (l : List ffHistorySlot) :
    B (O z) (ffGenesisAddStored z x b k c)
        (ffFiniteResponseRegistered z (ffGenesisAddStored z x b k c) l) =
    B (O z) x (ffFiniteResponseRegistered z x l) := by
    rw [ff_finite_response_registered_energy,ff_finite_response_registered_energy,
        show ffFiniteResponseCoord z (ffGenesisAddStored z x b k c) =
            ffFiniteResponseCoord z x from funext (ff_genesis_stored_effect_coord z x b k c)]

def ffGenesisBankHistory (z : TreeZ) (d : TreeN) (x : H (O z)) :
    (n : TreeN) → (∃ r : TreeN, d = n + r) → Bool → TreeN → TreeR QStar :=
    fun n _ b k => B (O z) (ffAutoDualRepeat z n x) (M z b k)

theorem ff_genesis_delayed_bank_history_dark (z : TreeZ) (d : TreeN) (a : Bool)
    (n : TreeN) (h : ∃ r : TreeN, d = n + r) (b : Bool) (k : TreeN) :
    ffGenesisBankHistory z d (ffAutoDualPrecursor z a (TreeN.succ d)) n h b k = 𝟘 := by
    obtain ⟨r,hr⟩ := h
    change B (O z) (ffAutoDualRepeat z n (ffAutoDualPrecursor z a (TreeN.succ d))) (M z b k) = 𝟘
    rw [hr,← TreeN.add_succ]
    exact ff_aut_dual_delay_silent z a b n r k

theorem ff_genesis_delayed_opposite_next (z : TreeZ) (d : TreeN) :
    let l := ffAutoDualPrecursor z false (TreeN.succ d)
    let r := ffAutoDualPrecursor z true (TreeN.succ d)
    B (O z) l l = 𝟙 ∧ B (O z) r r = 𝟙 ∧
    ffGenesisBankHistory z d l = ffGenesisBankHistory z d r ∧
    B (O z) (ffAutoDualRepeat z (TreeN.succ d) l) (M z false TreeN.zero) = 𝟙 ∧
    B (O z) (ffAutoDualRepeat z (TreeN.succ d) r) (M z false TreeN.zero) = 𝟘 := by
    dsimp only
    obtain ⟨hl,_,hleft⟩ := ff_aut_dual_exact_late_unit z false d
    obtain ⟨hr,_,hright⟩ := ff_aut_dual_exact_late_unit z true d
    refine ⟨hl,hr,?_,?_,?_⟩
    · funext n h b k
      exact (ff_genesis_delayed_bank_history_dark z d false n h b k).trans
          (ff_genesis_delayed_bank_history_dark z d true n h b k).symm
    · rw [hleft]
      exact ff_aut_dual_precursor_unit z false TreeN.zero
    · rw [hright]
      unfold ffAutoDualMark
      exact ff_dual_mark_cross z true false (by decide) _ _

theorem ff_genesis_no_bank_history_prediction (z : TreeZ) (d : TreeN) :
    ¬ ∃ F : ((n : TreeN) → (∃ r : TreeN, d = n + r) → Bool → TreeN → TreeR QStar) → TreeR QStar,
        ∀ x : H (O z), B (O z) x x = 𝟙 → F (ffGenesisBankHistory z d x) =
            B (O z) (ffAutoDualRepeat z (TreeN.succ d) x) (M z false TreeN.zero) := by
    rintro ⟨F,hF⟩
    obtain ⟨hl,hr,hEq,hL,hR⟩ := ff_genesis_delayed_opposite_next z d
    have eL := (hF _ hl).trans hL
    have eR := (hF _ hr).trans hR
    exact TreeR.zero_ne_one (eR.symm.trans ((congrArg F hEq).symm.trans eL))


end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_stored_no_future_feedback
#print axioms LocalStar.Rootless.ff_genesis_stored_projected_silent
#print axioms LocalStar.Rootless.ff_genesis_stored_effect_coord
#print axioms LocalStar.Rootless.ff_genesis_stored_registered_energy

#print axioms LocalStar.Rootless.ff_genesis_delayed_bank_history_dark
#print axioms LocalStar.Rootless.ff_genesis_delayed_opposite_next
#print axioms LocalStar.Rootless.ff_genesis_no_bank_history_prediction
