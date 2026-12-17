import Bridge.SectorHeat.BoundaryHeatWitness
import Bridge.InverseHaar.InverseHaarNativeBinding
import Rootless_Global.G465StrictHaarOperatorDomain
import Rootless_Global.G723HaarJumpGradientGeometry
import Rootless_Global.G713HaarDepthResistanceNormalization
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/3a4d73c2faf94b8d9d710aae2346cd22/BoundaryHeatNative.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.BoundaryHeatNative.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open CSR CRing TField ListOps

namespace CNNAComparison

noncomputable section

local notation "nℝ" => CNNAComparison.count

theorem boundary_native_nat_eval (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (nℝ n : ℝ) := by
    have h := InverseHaar.native_level_count n TreeN.one
    change rationalValue ((TField.natCast n : QStar)*𝟙) = (nℝ n : ℝ)^1 at h
    rwa [CSR.mul_one,pow_one] at h

theorem boundary_native_rate (q n : TreeN) :
    rationalValue (omegaHaarEnergyRate q n) = boundaryRate (nℝ q : ℝ) (nℝ n) :=
    InverseHaar.native_rate q n

theorem boundary_native_cylinder_mass (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    rationalValue (omegaSectorCylinderWeight q n) = ((nℝ q : ℝ)^nℝ n)⁻¹ := by
    let x := omegaWordLevelCount q n
    have hx : x ≠ 𝟘 := LocalStar.ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)
    have hn : rationalValue x ≠ 0 := fun h => hx (rational_injective (h.trans rational_zero.symm))
    have he := congrArg rationalValue (TField.mul_inv_cancel' hx)
    rw [rational_mul,rational_one] at he
    rw [← InverseHaar.native_level_count, ← one_div]
    exact (eq_div_iff hn).mpr ((_root_.mul_comm _ _).trans he)

theorem boundary_native_code_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) :
    rationalValue (omegaHaarWeightedPair (omegaCylinderCodePot hq C) (omegaCylinderCodePot hq D)) =
      rationalValue (omegaFiniteCylinderPair C D) :=
    congrArg rationalValue (omegaCylinderCodePot_pair hq C D)

theorem boundary_native_detail_energy (q n : TreeN) (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    rationalValue (omegaHaarFiniteEnergyPair
      (omegaCylinderLevelPot q (TreeN.succ n) f) (omegaCylinderLevelPot q (TreeN.succ n) g)) =
      boundaryRate (nℝ q : ℝ) (nℝ n) * rationalValue (omegaCylinderLevelPair q (TreeN.succ n) f g) := by
    rw [r165LevelEnergyPair,rational_mul,boundary_native_rate]

theorem boundary_native_jump_density (q : TreeN) (a b : Word (Child q)) (hne : a ≠ b) :
    rationalValue (r186JumpKernel a b) =
      let Q := (nℝ q : ℝ)
      let k := nℝ (r165CommonPrefixDepth a b)
      (Q-1)*(Q^(2*k+1)+1)/(Q+1) := by
    have h := congrArg rationalValue (r186JumpKernel_scaled a b hne)
    rw [rational_mul,rational_add,boundary_native_nat_eval,rational_one,rational_mul,
      rational_add,rational_neg,boundary_native_nat_eval,rational_one,rational_add,rational_mul,
      boundary_native_nat_eval,rational_mul,InverseHaar.native_level_count,rational_one] at h
    dsimp only
    have hp : (nℝ q : ℝ)+1 ≠ 0 := by positivity
    apply (eq_div_iff hp).mpr
    rw [_root_.mul_comm (rationalValue (r186JumpKernel a b)),h,pow_succ,two_mul,pow_add]
    ring

theorem boundary_native_binary_operator_cut (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one)) (H : TreeN) :
    rationalValue ((omegaHaarWeightedForm _ hq).sq
      (omegaHaarSpectralPot (omegaBinaryHaarSeriesPot (fun n => TOField.eps n) H))) =
      (nℝ H : ℝ) := by
    rw [omegaBinaryHaarSeriesOperator_norm,boundary_native_nat_eval]

end

end CNNAComparison
