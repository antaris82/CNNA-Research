import Phase3_0162.GenesisStoredPhaseHorizon
import Phase3_0118.RegionalAccess

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "q" => (fun o w => r249Deep o TreeN.zero TreeN.two w)
local notation "e" => p3daBinaryMode
local notation "u" => (fun n => p3ppSpine (ffAutAge true n) [c₀,c₀])

private theorem stored_packet_fixed (o : N) (w : W) (x : H o)
    (hx : P3ppPacket o TreeN.two w x) : P o (q o w) x = x := by
    induction hx with
    | front n =>
      exact p3pf_supported o o TreeN.two n w (q o w) (omegaHaarAnchorLE_refl _) (e o w)
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_reminimize_add,h₁,h₂]
    | scale s _ h => rw [omegaHaarCompletion_reminimize_scale,h]

def ffStoredControllerRegion (z : TreeZ) : OmegaHaarAnchorIndex := q (O z) [c₀,c₀]

theorem ff_stored_fixed_region_marks (z : TreeZ) (n : TreeN) :
    P (O z) (ffStoredControllerRegion z) (ffAutoDualMark z false n) = ffAutoDualMark z false n ∧
    P (O z) (ffStoredControllerRegion z) (ffAutoDualMark z true n) = ffAutoDualMark z true n := by
    let o := O z
    let w := u n
    have hw : OmegaHaarAnchorLE (q o w) (ffStoredControllerRegion z) :=
      p3pp_spine_le o TreeN.two (ffAutAge true n) [c₀,c₀]
    have hl : ffAutoDualMark z false n = e o (c₁::w) := by
      unfold ffAutoDualMark ffDualMark
      rw [ite_eq_right (by decide : false ≠ true)]
      rfl
    have hr : ffAutoDualMark z true n = p3cvT o w (e o w) := by
      unfold ffAutoDualMark ffDualMark
      rw [ite_eq_left rfl]
      rfl
    constructor
    · rw [hl]
      have hf := p3pp_seed_fixed o TreeN.two (c₁::w)
      calc
        _ = P o (ffStoredControllerRegion z) (P o (q o (c₁::w)) (e o (c₁::w))) := by rw [hf]
        _ = P o (q o (c₁::w)) (e o (c₁::w)) :=
          omegaHaarCompletion_reminimize_nested_up o _ _
            (omegaHaarAnchorLE_trans _ _ _ (p3pf_child_le o TreeN.two w c₁) hw) _
        _ = _ := hf
    · rw [hr]
      have hf := stored_packet_fixed o w _ (p3pp_emission_packet o w)
      calc
        _ = P o (ffStoredControllerRegion z) (P o (q o w) (p3cvT o w (e o w))) := by rw [hf]
        _ = P o (q o w) (p3cvT o w (e o w)) := omegaHaarCompletion_reminimize_nested_up o _ _ hw _
        _ = _ := hf

theorem ff_stored_fixed_region_probe (z : TreeZ) (n : TreeN) :
    OmegaHaarAnchorLE (ffStoredPhaseCut (O z) (u n)) (ffStoredControllerRegion z) := by
    let o := O z
    let w := u n
    have h₀ : OmegaHaarAnchorLE (q o w) (ffStoredControllerRegion z) :=
      p3pp_spine_le o TreeN.two (ffAutAge true n) [c₀,c₀]
    have h₁ := p3pf_child_le o TreeN.two w c₁
    have h₂ := p3pp_spine_le o TreeN.two (TreeN.succ TreeN.two) (c₁::w)
    exact omegaHaarAnchorLE_trans _ _ _ h₂ (omegaHaarAnchorLE_trans _ _ _ h₁ h₀)

theorem ff_stored_fixed_region_read_coefficients (z : TreeZ) (n : TreeN) :
    OmegaHaarAnchorLE (ffStoredPhaseCut (O z) (u n)) (ffStoredControllerRegion z) ∧
    B (O z) (ffAutoDualMark z false n) (ffStoredSpatialProbe z n (ffAutoDualMark z false n)) = ffStoredOwnReadScalar ∧
    B (O z) (ffAutoDualMark z false n) (ffStoredSpatialProbe z n (ffAutoDualMark z true n)) = ffStoredCrossReadScalar :=
    ⟨ff_stored_fixed_region_probe z n,ff_stored_spatial_probe_mark_coefficients z n⟩

theorem ff_region_word_dark_arm (o : N) (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hw : ∀ a, InL a w → p3accBoundaryAlphabet r a) (x y : H o)
    (hy : P o r y = Z o) :
    P o r (r181ResponseEval o (p3dkPrimitiveWordExpr w) (J o x y)) =
    P o r (r181ResponseEval o (p3dkPrimitiveWordExpr w) (D o x y)) := by
    rw [p3acc_boundary_word_commute o r w hw,p3acc_boundary_word_commute o r w hw,
      omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_difference,hy,
      omegaHaarCompletion_add_zero]
    have h : D o (P o r x) (Z o) = P o r x := by
      apply omegaHaarCompletion_pair_ext o
      intro v
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
    rw [h]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_fixed_region_marks
#print axioms LocalStar.Rootless.ff_stored_fixed_region_probe
#print axioms LocalStar.Rootless.ff_stored_fixed_region_read_coefficients
#print axioms LocalStar.Rootless.ff_region_word_dark_arm
