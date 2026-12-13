import Phase3_0122.WaveReadout
import Phase3_0001.Reduction
import Phase3_0108.TernaryProfiles

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "Z" => omegaHaarCompletion_zero g
local notation "A" => omegaHaarCompletion_add g
local notation "D" => omegaHaarCompletion_difference g
local notation "S" => omegaHaarCompletion_scale g
local notation "R" => omegaHaarCompletion_reflection g

theorem p3tr_pulse_read (a : OmegaHaarAnchorIndex) (E F : R165Endo g)
    (hF : ∀ x, P a (F x) = P a x) (x : H) (hx : P a x = Z) :
    P a (p3dtWaveStep g E F x) = S (-omegaRealTwo) (P a (E x)) := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  unfold p3dtWaveStep
  rw [omegaHaarCompletion_reminimize_neg, omegaHaarCompletion_pair_neg_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint g a y,
    p3ds_reflection_read,
    omegaHaarCompletion_reminimize_selfAdjoint, hF,
    omegaHaarCompletion_reminimize_selfAdjoint,
    omegaRealTwo_mul_eq_add, add_assoc, add_neg_cancel, add_zero,
    ← omegaHaarCompletion_reminimize_selfAdjoint g a y (r165ProjectorReflection g E x),
    p3ds_reflection_read, omegaHaarCompletion_reminimize_selfAdjoint g a y (E x),
    omegaHaarCompletion_reminimize_selfAdjoint g a y x, hx,
    omegaHaarCompletion_pair_zero_right, neg_zero, add_zero,
    omegaHaarCompletion_pair_scale_right, neg_mul]

local notation "d₀" => r249Deep g TreeN.zero TreeN.one [cnnaBinaryOne]
local notation "d₁" => r249Deep g TreeN.zero TreeN.one [cnnaBinaryOne,p3daBinaryChild]
local notation "e" => p3daBinaryMode g []
local notation "F" => (fun x : H => A (P d₀ x) (P d₁ x))
local notation "E₀" => cnnaBinaryShell g []
local notation "tq" => ((𝟙 : QStar) + 𝟙)
local notation "c8" => (inv (tq*(tq*tq)) : QStar)
local notation "halfQ" => (inv tq : QStar)
local notation "c32" => (halfQ * (halfQ * c8))
local notation "blankScalar" => ((𝟙 : TreeR QStar) + -(TreeR.ofQ c8 + TreeR.ofQ c32))

def p3trBlank : H := D e (F e)

private theorem sideApart : R251EdgeDisjoint d₀ d₁ := by
  intro edge
  let a := (d₀).root
  let c := omegaSelectedWordNode TreeN.zero g [p3daBinaryChild]
  letI := omegaConeDecidable a edge.1
  by_cases ha : OmegaInCone TreeN.zero a edge.1
  · right
    intro n hn
    have hc : OmegaInCone TreeN.zero c (d₁).root :=
      (omegaSelectedCone_iff_suffix TreeN.zero g [p3daBinaryChild] [cnnaBinaryOne,p3daBinaryChild]).mpr
        ⟨[cnnaBinaryOne],rfl⟩
    have hne : cnnaBinaryOne ≠ p3daBinaryChild := by intro hh; cases congrArg Child.idx hh
    apply r249C_sibling_disjoint g TreeN.zero cnnaBinaryOne p3daBinaryChild [] hne edge.1 ha
    exact omegaConfluentCone_trans _ _ _ hc (r227_cut_parent_in_cone _ _ _ edge hn)
  · exact Or.inl (fun n hn => ha (r227_cut_parent_in_cone _ _ _ edge hn))

private theorem sideAbsorb₀ (x : H) : P d₀ (F x) = P d₀ x := by
  change P d₀ (A (P d₀ x) (P d₁ x)) = P d₀ x
  rw [omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem, omegaHaarCompletion_reminimize_disjoint_zero g d₀ d₁ x (sideApart g),
    omegaHaarCompletion_add_zero]

private theorem sideAbsorb₁ (x : H) : P d₁ (F x) = P d₁ x := by
  change P d₁ (A (P d₀ x) (P d₁ x)) = P d₁ x
  rw [omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem, omegaHaarCompletion_reminimize_disjoint_zero g d₁ d₀ x
      (fun z => (sideApart g z).symm), omegaHaarCompletion_zero_add]

theorem p3tr_blank_zero : P d₀ (p3trBlank g) = Z ∧ P d₁ (p3trBlank g) = Z := by
  unfold p3trBlank
  rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_difference,
    sideAbsorb₀, sideAbsorb₁]
  exact ⟨(omegaHaarCompletion_difference_zero_iff g _ _).mpr rfl,
    (omegaHaarCompletion_difference_zero_iff g _ _).mpr rfl⟩

private theorem slotPair (s : R248Word TreeN.zero) (c : Child (r248Arity TreeN.zero)) :
    B e (P (r249Deep g TreeN.zero TreeN.one (appL s [c])) e) =
      TreeR.ofQ (r249Coeff TreeN.zero (r249Amplitude TreeN.zero p3daBinaryChild) c s *
        (r249Coeff TreeN.zero (r249Amplitude TreeN.zero p3daBinaryChild) c s * r248CEnergy TreeN.zero TreeN.one)) := by
  have h := r249_Q_ancestor g TreeN.zero TreeN.one (TreeN.zero_le _) s c []
    (r249Amplitude TreeN.zero p3daBinaryChild) (r249_amp_balanced _ _)
  rw [appL_nil] at h
  change P (r249Deep g TreeN.zero TreeN.one (appL s [c])) e = _ at h
  have hp := omegaHaarCompletion_reminimize_selfAdjoint g
    (r249Deep g TreeN.zero TreeN.one (appL s [c])) e
      (P (r249Deep g TreeN.zero TreeN.one (appL s [c])) e)
  rw [omegaHaarCompletion_reminimize_idem] at hp
  rw [← hp, h, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    r249_profile_self, ← TreeR.ofQ_mul, ← TreeR.ofQ_mul]

theorem p3tr_slot_pair₀ : B e (P d₀ e) = TreeR.ofQ c8 := by
  change B e (P (r249Deep g TreeN.zero TreeN.one (appL [] [cnnaBinaryOne])) e) = _
  rw [slotPair g [] cnnaBinaryOne, p3df_ternCEnergy]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem p3tr_slot_pair₁ : B e (P d₁ e) = TreeR.ofQ c32 := by
  have hh := slotPair g [cnnaBinaryOne] p3daBinaryChild
  have hw : appL [cnnaBinaryOne] [p3daBinaryChild] = [cnnaBinaryOne,p3daBinaryChild] := rfl
  have h : r249Coeff TreeN.zero (r249Amplitude TreeN.zero p3daBinaryChild) p3daBinaryChild
      [cnnaBinaryOne] = halfQ := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  rw [hw, h, p3df_ternCEnergy] at hh
  exact hh

theorem p3tr_blank_shell : B e (p3trBlank g) = blankScalar := by
  unfold p3trBlank
  change B e (D e (A (P d₀ e) (P d₁ e))) = _
  rw [omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right, p3da_binary_mode_unit,
    p3tr_slot_pair₀, p3tr_slot_pair₁]

theorem p3tr_both_signals :
    P d₀ (p3dtWaveStep g E₀ F (p3trBlank g)) =
      S ((-omegaRealTwo) * blankScalar) (P d₀ e) ∧
    P d₁ (p3dtWaveStep g E₀ F (p3trBlank g)) =
      S ((-omegaRealTwo) * blankScalar) (P d₁ e) := by
  have hr : E₀ (p3trBlank g) = S blankScalar e := by
    rw [cnna_binary_shell_rank_one, omegaHaarCompletion_pair_comm,
      p3tr_blank_shell]
  constructor
  · rw [p3tr_pulse_read g d₀ E₀ F (sideAbsorb₀ g) _ (p3tr_blank_zero g).1,
      hr, omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_scale_mul]
  · rw [p3tr_pulse_read g d₁ E₀ F (sideAbsorb₁ g) _ (p3tr_blank_zero g).2,
      hr, omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_scale_mul]

theorem p3tr_five_reflections (x : H) :
    R d₀ (R d₁ (R (r249Deep g TreeN.zero TreeN.zero [])
      (R (r249Deep g TreeN.zero TreeN.zero [p3daBinaryChild])
        (R (r249Deep g TreeN.zero TreeN.zero [cnnaBinaryOne]) x)))) =
      p3dtWaveStep g E₀ F x := by
  rw [p3de_binary_shell_word]
  unfold p3dtWaveStep
  generalize r165ProjectorReflection g E₀ x = y
  apply omegaHaarCompletion_pair_ext g
  intro z
  change B z (R d₀ (R d₁ y)) = _
  rw [p3dr_disjoint_layer_read g d₀ d₁ (sideApart g) y z]
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, neg_add, neg_neg]
  exact add_comm _ _

theorem p3tr_blank_energy_pair : B (p3trBlank g) (p3trBlank g) = blankScalar := by
  let z := p3trBlank g
  have hz : B (F e) z = 𝟘 := by
    change B (A (P d₀ e) (P d₁ e)) z = _
    rw [omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_reminimize_selfAdjoint g d₀ e z,
      omegaHaarCompletion_reminimize_selfAdjoint g d₁ e z,
      (p3tr_blank_zero g).1, (p3tr_blank_zero g).2,
      omegaHaarCompletion_pair_zero_right, zero_add]
  change B (D e (F e)) z = _
  rw [omegaHaarCompletion_pair_difference_left, hz, neg_zero, add_zero]
  exact p3tr_blank_shell g

theorem p3tr_written_energy_pairs :
    let V := p3dtWaveStep g E₀ F (p3trBlank g)
    let k := (-omegaRealTwo) * blankScalar
    B (P d₀ V) (P d₀ V) = k*(k*TreeR.ofQ c8) ∧
    B (P d₁ V) (P d₁ V) = k*(k*TreeR.ofQ c32) := by
  dsimp only
  constructor
  · rw [(p3tr_both_signals g).1, omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_reminimize_selfAdjoint,
      omegaHaarCompletion_reminimize_idem, p3tr_slot_pair₀]
  · rw [(p3tr_both_signals g).2, omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_reminimize_selfAdjoint,
      omegaHaarCompletion_reminimize_idem, p3tr_slot_pair₁]

theorem p3tr_written_joint_zero (x : H) :
    P d₀ (P d₁ (p3dtWaveStep g E₀ F x)) = Z :=
  omegaHaarCompletion_reminimize_disjoint_zero g d₀ d₁ _ (sideApart g)

theorem p3tr_temporal_transfer :
    P d₀ (p3dtWaveStep g E₀ F (P d₁ e)) =
      S ((-omegaRealTwo)*TreeR.ofQ c32) (P d₀ e) := by
  have hz := omegaHaarCompletion_reminimize_disjoint_zero g d₀ d₁ e (sideApart g)
  rw [p3tr_pulse_read g d₀ E₀ F (sideAbsorb₀ g) _ hz,
    cnna_binary_shell_rank_one, omegaHaarCompletion_pair_comm,
    p3tr_slot_pair₁, omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_scale_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3tr_pulse_read
#print axioms LocalStar.Rootless.p3tr_blank_zero
#print axioms LocalStar.Rootless.p3tr_slot_pair₀
#print axioms LocalStar.Rootless.p3tr_slot_pair₁
#print axioms LocalStar.Rootless.p3tr_blank_shell
#print axioms LocalStar.Rootless.p3tr_both_signals
#print axioms LocalStar.Rootless.p3tr_five_reflections
#print axioms LocalStar.Rootless.p3tr_blank_energy_pair
#print axioms LocalStar.Rootless.p3tr_written_energy_pairs
#print axioms LocalStar.Rootless.p3tr_written_joint_zero
#print axioms LocalStar.Rootless.p3tr_temporal_transfer

#print axioms LocalStar.Rootless.p3trBlank
