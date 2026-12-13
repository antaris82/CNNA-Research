import Phase3_0160.GenesisRecordFeedback
import Phase3_0158.GenesisResponseGramBridge

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "B" => omegaHaarCompletion_pair
local notation "Q" => ffAutoDualPrecursor
local notation "T" => ffAutoDualRepeat
local notation "M" => ffAutoDualMark
local notation "ss" => TreeN.succ

theorem ff_genesis_waiting_cut_four (z : TreeZ) (b : Bool) (n d : TreeN) :
    ffGenesisCutSum (O z) (T z n (Q z b (n + ss d))) =
        ffGenesisHaarSynthesis (O z) (ffGenesisCoord z (b,d)) ffGenesisVisibleWords := by
    rw [ff_aut_dual_delay_exact]
    exact ff_genesis_visible_four z (b,d)

theorem ff_genesis_waiting_bank_and_cut (z : TreeZ) (a : Bool) (n d : TreeN) :
    (∀ b k, B (O z) (T z n (Q z a (n + ss d))) (M z b k) = 𝟘) ∧
    ffGenesisCutSum (O z) (T z n (Q z a (n + ss d))) =
        ffGenesisHaarSynthesis (O z) (ffGenesisCoord z (a,d)) ffGenesisVisibleWords :=
    ⟨fun b k => ff_aut_dual_delay_silent z a b n d k,ff_genesis_waiting_cut_four z a n d⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_waiting_cut_four
#print axioms LocalStar.Rootless.ff_genesis_waiting_bank_and_cut
