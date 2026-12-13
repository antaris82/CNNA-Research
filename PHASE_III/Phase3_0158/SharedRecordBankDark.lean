import Phase3_0158.SharedRecordBankShadow
import Phase3_0158.SharedRecordJointCut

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

theorem ff_bank_false_left (z : TreeZ) (n : TreeN) :
    P (oZ z) (ffSharedCut (oZ z) false) (M z false n) = M z false n := by
    let o := oZ z
    let k := ffAutAge true n
    let w : W := [lch,lch]
    let t := p3ppSpine k w
    let u := rch :: t
    let x := p3daBinaryMode o u
    change P o (cut o [lch]) x = x
    have hu : OmegaHaarAnchorLE (cut o u) (cut o [lch]) :=
      omegaHaarAnchorLE_trans _ _ _ (p3pf_child_le o TreeN.zero t rch)
        (omegaHaarAnchorLE_trans _ _ _ (p3pp_spine_le o TreeN.zero k w)
          (p3pf_child_le o TreeN.zero [lch] lch))
    have hx : P o (cut o u) x = x := p3pp_seed_fixed o TreeN.zero u
    calc
      _ = P o (cut o [lch]) (P o (cut o u) x) :=
        congrArg (P o (cut o [lch])) hx.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up o _ _ hu x).trans hx

theorem ff_bank_false_right (z : TreeZ) (n : TreeN) :
    P (oZ z) (ffSharedCut (oZ z) true) (M z false n) = Z (oZ z) :=
    (congrArg (P (oZ z) (ffSharedCut (oZ z) true)) (ff_bank_false_left z n).symm).trans
      (omegaHaarCompletion_reminimize_disjoint_zero _ _ _ _
        (fun d => (ff_joint_original_disjoint (oZ z) d).symm))

private theorem bank_base_dark (o : N) (x : H o) (hx : P o (r249Base o TreeN.zero) x = Z o) :
    ffBothCutDark o x := by
    intro b
    change P o (ffSharedCut o b) x = Z o
    have hb : OmegaHaarAnchorLE (ffSharedCut o b) (r249Base o TreeN.zero) := by
      cases b
      · exact p3pf_child_le o TreeN.zero [] lch
      · exact p3pf_child_le o TreeN.zero [] rch
    calc
      _ = P o (ffSharedCut o b) (P o (r249Base o TreeN.zero) x) :=
        (omegaHaarCompletion_reminimize_nested_down o _ _ hb x).symm
      _ = P o (ffSharedCut o b) (Z o) := congrArg (P o (ffSharedCut o b)) hx
      _ = _ := omegaHaarCompletion_reminimize_zero o _

theorem ff_bank_true_both_dark (z : TreeZ) (n : TreeN) :
    ffBothCutDark (oZ z) (M z true n) := by
    unfold ffAutoDualMark ffDualMark
    rw [ite_eq_left rfl]
    apply bank_base_dark
    unfold p3csEmitted
    exact ff_bank_converter_binary_dark _ _

theorem ff_joint_dark_preserves_bank_dark (z : TreeZ) (x : H (oZ z))
    (h : ∀ b k, B (oZ z) x (M z b k) = 𝟘) (b : Bool) (k : TreeN) :
    B (oZ z) (ffJointDark (oZ z) x) (M z b k) = 𝟘 := by
    rw [ff_joint_dark_adjoint]
    cases b
    · have hfalse : ffJointDark (oZ z) (M z false k) = Z (oZ z) := by
        unfold ffJointDark
        rw [ff_bank_false_left,ff_bank_false_right,
          (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl]
        exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl
      rw [hfalse,omegaHaarCompletion_pair_zero_right]
    · rw [ff_joint_dark_fixed _ _ (ff_bank_true_both_dark z k)]
      exact h true k

theorem ff_joint_precursor_bank_dark (z : TreeZ) (b : Bool) (d : TreeN) (a : Bool) (k : TreeN) :
    B (oZ z) (ffJointDark (oZ z) (ffAutoDualPrecursor z b (TreeN.succ d))) (M z a k) = 𝟘 :=
    ff_joint_dark_preserves_bank_dark z _ (fun j n => ff_aut_dual_precursor_dark z b j d n) a k

theorem ff_joint_history_bank_dark (z : TreeZ) (f : ffHistorySlot → TreeR QStar)
    (l : List ffHistorySlot) (b : Bool) (k : TreeN) :
    B (oZ z) (ffJointState z f l) (M z b k) = 𝟘 :=
    ff_joint_dark_preserves_bank_dark z _ (ff_hist_bank_dark z f l) b k

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_bank_false_left
#print axioms LocalStar.Rootless.ff_bank_false_right
#print axioms LocalStar.Rootless.ff_bank_true_both_dark
#print axioms LocalStar.Rootless.ff_joint_dark_preserves_bank_dark
#print axioms LocalStar.Rootless.ff_joint_precursor_bank_dark
#print axioms LocalStar.Rootless.ff_joint_history_bank_dark

