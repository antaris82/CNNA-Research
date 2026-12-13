import Phase3_0158.GenesisEscapeSilence
import Phase3_0158.SharedRecordEscapeGeometry

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "W" => R248Word TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "e" => p3daBinaryMode
local notation "b0" => TreeN.zero
local notation "ss" => TreeN.succ
local notation "len" => LocalStar.countL
local notation "two" => TreeN.two
local notation "three" => (ss two)
local notation "four" => (ss three)
local notation "Q" => ffAutoDualPrecursor
local notation "V" => ffAutoDualBack
local notation "A" => ffAutoDual
local notation "M" => ffAutoDualMark
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "Z" => omegaHaarCompletion_zero
local notation "base" => (fun o => r249Base o b0)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem ff_genesis_escape_cross_depth (z : TreeZ) (w : W) (h : TreeN.PathLE three (len w)) :
    B (oZ z) (e (oZ z) w) (V z (e (oZ z) [c₀,c₀,c₀,c₀])) = 𝟘 := by
    let u := e (oZ z) [c₀,c₀,c₀,c₀]
    change B (oZ z) (e (oZ z) w) (V z u) = _
    rw [omegaHaarCompletion_pair_comm _ (e (oZ z) w),ff_aut_dual_back_adj]
    obtain ⟨s,hs⟩ := ff_escape_deep_binary_step z w h
    rw [hs]
    have hne : ([c₀,c₀,c₀,c₀] : W) ≠ ffEscapeNext (ffEscapeNext w) := by
      intro he
      have hh := congrArg (fun v : W => len v) he
      change four = len (ffEscapeAdvance (ss b0) w) at hh
      have hmin := TreeN.le_trans (TreeN.add_le_add_right two h) (ff_escape_advance_succ_depth b0 w)
      rw [← hh] at hmin
      exact TreeN.not_lt_of_le hmin (TreeN.lt_succ_self four)
    have h0 := p3da_binary_mode_orth (oZ z) _ _ hne
    cases s
    · exact h0
    · change B (oZ z) u (omegaHaarCompletion_neg (oZ z) (e (oZ z) (ffEscapeNext (ffEscapeNext w)))) = _
      rw [omegaHaarCompletion_pair_neg_right,h0,neg_zero]


private def ffGenesisEscapeInside (z : TreeZ) (i : FFGenesisEscape) : H (oZ z) :=
    if i = .secondDeep then V z (e (oZ z) [c₀,c₀,c₀,c₀]) else e (oZ z) (ffGenesisEscapeWord i)

private theorem ff_escape_probe_inside (z : TreeZ) (i : FFGenesisEscape) :
    ffGenesisEscapeProbe z i = V z (ffGenesisEscapeInside z i) := by cases i <;> rfl

private theorem ff_escape_word_depth (i : FFGenesisEscape) : TreeN.PathLE three (len (ffGenesisEscapeWord i)) := by
    cases i <;> decide

private theorem ff_escape_first_word_ne (i j : FFGenesisEscape)
    (hi : i ≠ .secondDeep) (hj : j ≠ .secondDeep) (hn : i ≠ j) :
    ffGenesisEscapeWord i ≠ ffGenesisEscapeWord j := by
    cases i <;> cases j <;> first | exact (hi rfl).elim | exact (hj rfl).elim | exact (hn rfl).elim | decide

theorem ff_genesis_escape_gram (z : TreeZ) (i j : FFGenesisEscape) :
    B (oZ z) (ffGenesisEscapeProbe z i) (ffGenesisEscapeProbe z j) = if i = j then 𝟙 else 𝟘 := by
    rw [ff_escape_probe_inside z i,ff_escape_probe_inside z j,ff_aut_dual_back_pair]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      by_cases hj : i = .secondDeep
      · unfold ffGenesisEscapeInside
        rw [ite_eq_left hj,ff_aut_dual_back_pair,p3da_binary_mode_unit]
      · unfold ffGenesisEscapeInside
        rw [ite_eq_right hj,p3da_binary_mode_unit]
    · rw [ite_eq_right h]
      by_cases hi : i = .secondDeep
      · have hj : j ≠ .secondDeep := fun he => h (hi.trans he.symm)
        unfold ffGenesisEscapeInside
        rw [ite_eq_left hi,ite_eq_right hj,omegaHaarCompletion_pair_comm]
        exact ff_genesis_escape_cross_depth z _ (ff_escape_word_depth j)
      · by_cases hj : j = .secondDeep
        · unfold ffGenesisEscapeInside
          rw [ite_eq_right hi,ite_eq_left hj]
          exact ff_genesis_escape_cross_depth z _ (ff_escape_word_depth i)
        · unfold ffGenesisEscapeInside
          rw [ite_eq_right hi,ite_eq_right hj]
          exact p3da_binary_mode_orth _ _ _ (ff_escape_first_word_ne i j hi hj h)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_escape_gram
