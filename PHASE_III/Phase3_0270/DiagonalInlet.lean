import Phase3_0270.EarlyInlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain
open CNNA.ReducedScores
namespace CNNA.EarlyInlet

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "R" => nativeOutletSurvival
local notation "P" => cl104Pow
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE

theorem diagonal_deep : JointReduction.Deep (fun i => i) :=
    fun m => ⟨m,fun _ h => h⟩

theorem diagonal_gain : ConvergesTo (fun i => gain i i) 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := fast_gain k
    refine ⟨m,?_⟩
    intro b hb
    have h := FixedOmega.gain_mono b (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b)))
    have hp : 𝟘 ≤ E k := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg _)
    exact ⟨TreeR.le_trans h (hm b hb).1,c109_add_nonneg (gain_nonneg b b) hp⟩

end CNNA.EarlyInlet
