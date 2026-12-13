import Phase3_0158.SharedRecordBankDark

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "cut" => (fun o w => r249Deep o TreeN.zero TreeN.zero w)
local notation "M" => ffAutoDualMark

set_option maxHeartbeats 150000
set_option maxRecDepth 8000

theorem ff_joint_bank_certificate (z : TreeZ) (f g : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (hg : ∀ i ∈ l, ffJointAction z g i l = f i) :
    let y := ffJointState z g l
    ffBothCutDark (oZ z) y ∧
      (∀ b k, B (oZ z) y (M z b k) = 𝟘) ∧
      (∀ i ∈ l, B (oZ z) (M z i.1 TreeN.zero)
        (ffAutoDualRepeat z (TreeN.succ i.2) y) = f i) ∧
      B (oZ z) y y = ffJointDot f g l := by
    dsimp only
    have h := ff_joint_certificate z f g l hg
    exact ⟨h.1, ff_joint_history_bank_dark z g l, h.2.1, h.2.2⟩

theorem ff_bank_extra_witness (z : TreeZ) (n : TreeN) :
    ffBothCutDark (oZ z) (M z true n) ∧
    B (oZ z) (M z true n) (M z true n) = 𝟙 := by
    refine ⟨ff_bank_true_both_dark z n, ?_⟩
    let k := ffAutAge true n
    change B (oZ z) (ffDualMark z true k) (ffDualMark z true k) = 𝟙
    rw [ff_dual_mark_gram,IntrinsicLaneRead.delta,ite_eq_left rfl]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_bank_certificate
#print axioms LocalStar.Rootless.ff_bank_extra_witness

