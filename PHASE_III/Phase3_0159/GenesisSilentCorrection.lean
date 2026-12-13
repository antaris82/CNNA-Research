import Phase3_0158.GenesisResponseGramBridge
import Phase3_0158.GenesisEscapeGram

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "P" => omegaHaarCompletion_reminimize
local notation "e" => p3daBinaryMode


def ffGenesisFiniteShadow (o : N) (x : H o) : H o :=
    ffGenesisHaarSynthesis o (fun w => B o x (e o w)) ffGenesisVisibleWords

def ffGenesisCorrectedSilent (o : N) (x : H o) : H o :=
    J o (ffJointDark o x) (ffGenesisFiniteShadow o x)

private theorem ff_genesis_synthesis_adjoint (o : N) (x y : H o) (l : List W) :
    B o x (ffGenesisHaarSynthesis o (fun w => B o y (e o w)) l) =
    B o (ffGenesisHaarSynthesis o (fun w => B o x (e o w)) l) y := by
    induction l with
    | nil => rw [ffGenesisHaarSynthesis,ffGenesisHaarSynthesis,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_zero_left]
    | cons w l ih =>
        rw [ffGenesisHaarSynthesis,ffGenesisHaarSynthesis,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_left,ih,omegaHaarCompletion_pair_comm o (e o w) y,
            mul_comm (B o y (e o w)) (B o x (e o w))]

theorem ff_genesis_finite_shadow_adjoint (o : N) (x y : H o) :
    B o x (ffGenesisFiniteShadow o y) = B o (ffGenesisFiniteShadow o x) y :=
    ff_genesis_synthesis_adjoint o x y ffGenesisVisibleWords

theorem ff_genesis_corrected_preserves_sample (z : TreeZ) (i : ffHistorySlot) (y : H (oZ z)) :
    B (oZ z) (ffCutPrecursor z i) (ffGenesisCorrectedSilent (oZ z) y) =
        B (oZ z) (ffCutPrecursor z i) y := by
    let o := oZ z
    let u := ffCutPrecursor z i
    have hs : ffGenesisFiniteShadow o u = ffGenesisCutSum o u :=
        (ff_genesis_visible_four z i).symm
    unfold ffGenesisCorrectedSilent
    rw [omegaHaarCompletion_pair_add_right,← ff_joint_dark_adjoint,
        ff_genesis_finite_shadow_adjoint,hs,ff_joint_dark_pair]
    unfold ffGenesisCutSum
    rw [omegaHaarCompletion_pair_add_left]
    have hp (b : Bool) : B o (P o (ffSharedCut o b) u) y =
        B o (P o (ffSharedCut o b) u) (P o (ffSharedCut o b) y) := by
      calc
        _ = B o u (P o (ffSharedCut o b) y) := omegaHaarCompletion_reminimize_selfAdjoint o _ u y
        _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint o (ffSharedCut o b) u
            (P o (ffSharedCut o b) y),omegaHaarCompletion_reminimize_idem]
    rw [hp false,hp true]
    let a := B o u y
    let b := B o (P o (ffSharedCut o false) u) (P o (ffSharedCut o false) y)
    let c := B o (P o (ffSharedCut o true) u) (P o (ffSharedCut o true) y)
    change (a + -b + -c) + (b + c) = a
    rw [add_assoc (a + -b),add_comm b c,← add_assoc (-c) c b,
        neg_add_cancel,zero_add,add_assoc,neg_add_cancel,add_zero]

theorem ff_genesis_corrected_escape_silent (z : TreeZ) (i : ffHistorySlot) (j : FFGenesisEscape) :
    B (oZ z) (ffCutPrecursor z i) (ffGenesisCorrectedSilent (oZ z) (ffGenesisEscapeProbe z j)) = 𝟘 := by
    rw [ff_genesis_corrected_preserves_sample]
    exact ff_genesis_escape_silent z i.1 i.2 j

theorem ff_genesis_corrected_entry_unchanged (z : TreeZ) (i : ffHistorySlot)
    (x y : H (oZ z)) (hy : B (oZ z) (ffCutPrecursor z i) y = 𝟘) :
    B (oZ z) (ffCutPrecursor z i) (J (oZ z) x (ffGenesisCorrectedSilent (oZ z) y)) =
        B (oZ z) (ffCutPrecursor z i) x := by
    rw [omegaHaarCompletion_pair_add_right,ff_genesis_corrected_preserves_sample,hy,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_genesis_finite_shadow_adjoint
#print axioms LocalStar.Rootless.ff_genesis_corrected_preserves_sample
#print axioms LocalStar.Rootless.ff_genesis_corrected_escape_silent
#print axioms LocalStar.Rootless.ff_genesis_corrected_entry_unchanged
