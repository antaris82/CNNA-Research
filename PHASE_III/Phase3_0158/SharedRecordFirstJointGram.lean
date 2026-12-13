import Phase3_0158.SharedRecordJointCut
import Phase3_0154.SharedRecordCutVisibility

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => ffAutoDual
local notation "M" => ffAutoDualMark
local notation "C" => ffDarkRate

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

private theorem ff_joint_first_projection_zero (z : TreeZ) (a b : Bool) (hab : a ≠ b) :
    P (oZ z) (ffSharedCut (oZ z) a) (ffCutPrecursor z (b,TreeN.zero)) = Z (oZ z) := by
    let x := P (oZ z) (ffSharedCut (oZ z) a) (ffCutPrecursor z (b,TreeN.zero))
    have h : B (oZ z) x x = 𝟘 := by
        have h := ff_cut_first_precursor_visibility z a b
        dsimp only at h
        rw [ite_eq_right hab] at h
        exact h
    apply omegaHaarNamedEnergyCompletion_pinned_injective (oZ z)
    rw [omegaHaarCompletion_zero_pinned]
    exact (omegaHaarCompletion_pair_self_zero _ _).mp h

private theorem ff_joint_first_visible (z : TreeZ) (a b : Bool) :
    let x := P (oZ z) (ffSharedCut (oZ z) a) (ffCutPrecursor z (b,TreeN.zero))
    B (oZ z) x x = if a = b then ffCutVisibleRate else 𝟘 := by
    have h := ff_cut_first_precursor_visibility z a b
    rw [ff_cut_rho_square] at h
    exact h

private theorem ff_joint_first_rate_eq : (𝟙 : TreeR QStar) + -ffCutVisibleRate = C := by
    unfold ffCutVisibleRate ffDarkRate ffDarkRateQ
    rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem ff_joint_first_gram (z : TreeZ) (a b : Bool) :
    ffJointGram z (a,TreeN.zero) (b,TreeN.zero) = if a = b then C else 𝟘 := by
    rw [ff_joint_gram_actual]
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl,ff_joint_first_visible,ff_joint_first_visible]
      cases a <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,neg_zero,add_zero,ff_joint_first_rate_eq]
    · have hp : (a,TreeN.zero) ≠ (b,TreeN.zero) := fun he => h (congrArg Prod.fst he)
      rw [ite_eq_right h,ite_eq_right hp]
      cases a <;> cases b
      · exact False.elim (h rfl)
      · rw [ff_joint_first_projection_zero z false true Bool.false_ne_true,
            ff_joint_first_projection_zero z true false (Ne.symm Bool.false_ne_true),
            omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero,add_zero]
      · rw [ff_joint_first_projection_zero z false true Bool.false_ne_true,
            ff_joint_first_projection_zero z true false (Ne.symm Bool.false_ne_true),
            omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,add_zero]
      · exact False.elim (h rfl)

def ffBothFirstSlots : List ffHistorySlot := [(false,TreeN.zero),(true,TreeN.zero)]

def ffFirstJointInput (z : TreeZ) (f : Bool → TreeR QStar) : H (oZ z) :=
    ffJointState z (fun i => ffDarkRateInv * f i.1) ffBothFirstSlots

private theorem ff_first_joint_cert (z : TreeZ) (f : Bool → TreeR QStar) :
    ∀ i ∈ ffBothFirstSlots, ffJointAction z (fun j => ffDarkRateInv * f j.1) i ffBothFirstSlots = f i.1 := by
    intro i hi
    have hh : i = (false,TreeN.zero) ∨ i = (true,TreeN.zero) := by
        simpa only [ffBothFirstSlots,List.mem_cons,List.mem_nil_iff,or_false] using hi
    have hC : ffDarkRateInv * C = 𝟙 := by rw [mul_comm]; exact ff_dark_rate_mul_inv
    obtain (rfl | rfl) := hh <;>
      simp only [ffBothFirstSlots,ffJointAction,ff_joint_first_gram,Bool.false_eq_true,Bool.true_eq_false,
        ite_true,ite_false,mul_zero,zero_add,add_zero] <;>
      rw [mul_comm ffDarkRateInv, mul_assoc,hC,mul_one]

private theorem ff_first_joint_cost (f : Bool → TreeR QStar) :
    ffJointDot (fun i => f i.1) (fun i => ffDarkRateInv * f i.1) ffBothFirstSlots =
      ffDarkRateInv * (f false * f false + f true * f true) := by
    unfold ffBothFirstSlots
    rw [ffJointDot,ffJointDot,ffJointDot,add_zero, left_distrib, mul_assoc,mul_assoc]

theorem ff_first_joint_exact (z : TreeZ) (f : Bool → TreeR QStar) :
    let y := ffFirstJointInput z f
    ffBothCutDark (oZ z) y ∧
    (∀ b, B (oZ z) (M z b TreeN.zero) (A z y) = f b) ∧
    B (oZ z) y y = ffDarkRateInv * (f false * f false + f true * f true) := by
    dsimp only
    have h := ff_joint_certificate z (fun i => f i.1) (fun i => ffDarkRateInv * f i.1) ffBothFirstSlots
        (ff_first_joint_cert z f)
    rcases h with ⟨hd,hs,he⟩
    refine ⟨hd,fun b => ?_,he.trans (ff_first_joint_cost f)⟩
    exact hs (b,TreeN.zero) (by cases b <;> simp only [ffBothFirstSlots,List.mem_cons,List.mem_nil_iff,
        true_or,or_true])

theorem ff_first_joint_optimal (z : TreeZ) (f : Bool → TreeR QStar) (x : H (oZ z))
    (hd : ffBothCutDark (oZ z) x)
    (hx : ∀ b, B (oZ z) (M z b TreeN.zero) (A z x) = f b) :
    ffDarkRateInv * (f false * f false + f true * f true) ≤ B (oZ z) x x := by
    rw [← ff_first_joint_cost f]
    exact ff_joint_certificate_minimum z (fun i => f i.1) (fun i => ffDarkRateInv * f i.1) ffBothFirstSlots
        (ff_first_joint_cert z f) x hd (by
            intro i hi
            have hh : i = (false,TreeN.zero) ∨ i = (true,TreeN.zero) := by
                simpa only [ffBothFirstSlots,List.mem_cons,List.mem_nil_iff,or_false] using hi
            obtain (rfl | rfl) := hh
            · exact hx false
            · exact hx true)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_first_gram
#print axioms LocalStar.Rootless.ff_first_joint_exact
#print axioms LocalStar.Rootless.ff_first_joint_optimal
