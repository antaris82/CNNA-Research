import Phase3_0158.GenesisResponseGramBridge
import Phase3_0158.SharedRecordBankShadow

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

inductive FFGenesisEscape where
    | firstSpine | firstSide | firstDeep | secondDeep
    deriving DecidableEq

def ffGenesisEscapeWord : FFGenesisEscape → W
    | .firstSpine => [c₀,c₀,c₀]
    | .firstSide => [c₁,c₀,c₀]
    | .firstDeep | .secondDeep => [c₀,c₀,c₀,c₀]

def ffGenesisEscapeProbe (z : TreeZ) (j : FFGenesisEscape) : H (oZ z) :=
    let u := V z (e (oZ z) (ffGenesisEscapeWord j))
    match j with
    | .secondDeep => V z u
    | _ => u

private theorem ff_genesis_main_bank_binary_zero (z : TreeZ) (n : TreeN) (w : W) :
    B (oZ z) (M z true n) (e (oZ z) w) = 𝟘 := by
    let o := oZ z
    let m := M z true n
    let v := e o w
    have hz : P o (base o) m = Z o :=
        ff_genesis_main_bank_base_dark z n
    calc
      _ = B o m (P o (base o) v) := congrArg (B o m) (p3da_binary_mode_fixed o w).symm
      _ = B o (P o (base o) m) v := (omegaHaarCompletion_reminimize_selfAdjoint o _ m v).symm
      _ = 𝟘 := by rw [hz,omegaHaarCompletion_pair_zero_left]

private theorem ff_genesis_mouth_orth (z : TreeZ) (b : Bool) (j : FFGenesisEscape) :
    B (oZ z) (M z b b0) (e (oZ z) (ffGenesisEscapeWord j)) = 𝟘 := by
    cases b
    · change B (oZ z) (e (oZ z) [c₁,c₀,c₀,c₀]) (e (oZ z) (ffGenesisEscapeWord j)) = 𝟘
      apply p3da_binary_mode_orth
      cases j <;> decide
    · exact ff_genesis_main_bank_binary_zero z _ _

private theorem ff_genesis_advance_mouth_deep (z : TreeZ) (b : Bool) :
    B (oZ z) (M z b (ss b0)) (e (oZ z) [c₀,c₀,c₀,c₀]) = 𝟘 := by
    cases b
    · change B (oZ z) (e (oZ z) [c₁,c₀,c₀,c₀,c₀,c₀]) (e (oZ z) [c₀,c₀,c₀,c₀]) = 𝟘
      exact p3da_binary_mode_orth _ _ _ (by decide)
    · exact ff_genesis_main_bank_binary_zero z _ _

private theorem ff_genesis_unshifted_silent (z : TreeZ) (b : Bool) (d : TreeN) (j : FFGenesisEscape) :
    B (oZ z) (Q z b d) (e (oZ z) (ffGenesisEscapeWord j)) = 𝟘 := by
    cases d with
    | nil => exact ff_genesis_mouth_orth z b j
    | cons h n =>
        cases h
        exact ff_genesis_precursor_outside z b n _ (by cases j <;> decide)

theorem ff_genesis_escape_silent (z : TreeZ) (b : Bool) (d : TreeN) (j : FFGenesisEscape) :
    B (oZ z) (Q z b (ss d)) (ffGenesisEscapeProbe z j) = 𝟘 := by
    cases j
    · change B (oZ z) (V z (Q z b d)) (V z (e (oZ z) (ffGenesisEscapeWord .firstSpine))) = _
      rw [ff_aut_dual_back_pair]
      exact ff_genesis_unshifted_silent z b d .firstSpine
    · change B (oZ z) (V z (Q z b d)) (V z (e (oZ z) (ffGenesisEscapeWord .firstSide))) = _
      rw [ff_aut_dual_back_pair]
      exact ff_genesis_unshifted_silent z b d .firstSide
    · change B (oZ z) (V z (Q z b d)) (V z (e (oZ z) (ffGenesisEscapeWord .firstDeep))) = _
      rw [ff_aut_dual_back_pair]
      exact ff_genesis_unshifted_silent z b d .firstDeep
    · let v := e (oZ z) (ffGenesisEscapeWord .secondDeep)
      change B (oZ z) (V z (Q z b d)) (V z (V z v)) = _
      rw [ff_aut_dual_back_pair]
      cases d with
      | nil =>
          change B (oZ z) (M z b b0) (V z v) = _
          have hv : B (oZ z) (M z b (ss b0)) v = 𝟘 := ff_genesis_advance_mouth_deep z b
          rw [omegaHaarCompletion_pair_comm _ (M z b b0),ff_aut_dual_back_adj,
              ff_aut_dual_mark_negative_shift,omegaHaarCompletion_pair_neg_right,
              omegaHaarCompletion_pair_comm _ v,hv,neg_zero]
      | cons h n =>
          cases h
          change B (oZ z) (V z (Q z b n)) (V z v) = _
          rw [ff_aut_dual_back_pair]
          exact ff_genesis_unshifted_silent z b n .secondDeep

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_escape_silent
