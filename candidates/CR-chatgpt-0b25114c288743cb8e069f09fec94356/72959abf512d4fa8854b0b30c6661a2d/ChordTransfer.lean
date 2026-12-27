import IndependentCuts
import Phase3_0263.NativeChord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27

namespace CNNA.FoilObserver

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "N" => r85D_energyNorm p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "u" => r249Eta p b [c]
local notation "v" => ffFoilAdjacentJ p b c (r249Eta p b [c])
local notation "C" => ffFoilAdjacentChart p b c
local notation "q" => r240Powers (ffFoilAdjacentCoord b) n
local notation "a" => r249Base p b
local notation "d" => r249Deep p b (TreeN.succ b) [c]
local notation "run" => omegaHaarCompletion_responseIterate p a d n
local notation "abs" => SComplex.absR
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

local notation "h" => chord p b c n
local notation "dist" => CNNA.NativePhaseMetric.dist

theorem chart_distance (x y z w : F) :
    N (D (C x y) (C z w)) = dist (x,y) (z,w) := by
    have e : N (D (C x y) (C z w)) * N (D (C x y) (C z w)) =
        dist (x,y) (z,w) * dist (x,y) (z,w) := by
        rw [r85D_energyNorm_square,← omegaHaarCompletion_pair_self,
            omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right]
        simp only [ff_foil_adjacent_chart_pair,CNNA.NativePhaseMetric.dist,r86D_complexModulus_square]
        let X := PE.var o
        let Y := PE.var (s o)
        let Z := PE.var (s (s o))
        let W := PE.var (s (s (s o)))
        exact fast_sound (lookup [x,y,z,w])
            (show fastCheck (((X*X+Y*Y)+ -(X*Z+Y*W))+ -((Z*X+W*Y)+ -(Z*Z+W*W)))
            ((X+ -Z)*(X+ -Z)+(Y+ -W)*(Y+ -W)) = true from by decide +kernel)
    apply TreeR.le_antisymm
    · apply r67C_le_of_sq_le _ _ (CNNA.NativePhaseMetric.dist_nonneg _ _)
      rw [e]
      exact TreeR.le_refl _
    · apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p _)
      rw [e]
      exact TreeR.le_refl _

theorem inverse_chord : h = NativeChord.chord (r173RotationInv q) := by
    rw [chord,slopeProbe,← chart_axis p b c,pulled,chart_distance]
    rfl

theorem standard_chord : h = NativeChord.chord q := by
    have e : h * h = NativeChord.chord q * NativeChord.chord q := by
        rw [chord_square,NativeChord.chord,CNNA.NativePhaseMetric.dist,r86D_complexModulus_square]
        change _ = (q.1 + -𝟙)*(q.1 + -𝟙) + (q.2 + -𝟘)*(q.2 + -𝟘)
        rw [neg_zero,add_zero]
    apply TreeR.le_antisymm
    · apply r67C_le_of_sq_le _ _ (NativeChord.chord_nonneg _)
      rw [e]
      exact TreeR.le_refl _
    · apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p _)
      rw [← e]
      exact TreeR.le_refl _

theorem tangent_pair (x : H) :
    increment p b c n x + -(h * B v x) =
        B (D (pulled p b c n) (C 𝟙 h)) x := by
    rw [increment,sample_pair,omegaHaarCompletion_pair_difference_left,
        ffFoilAdjacentChart,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        one_mul,neg_add,add_assoc]
    rfl

theorem tangent_error (x : H) (hi : 𝟘 ≤ -q.2) :
    abs (increment p b c n x + -(h * B v x)) ≤ h * h * N x := by
    have hu : r173RotationUnit q :=
        unit_power _ (r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c)) n
    have e : N (D (pulled p b c n) (C 𝟙 h)) ≤ h*h := by
        rw [pulled,chart_distance,inverse_chord]
        exact NativeChord.chord_defect _ (r173Rotation_inv_unit q hu) hi
    rw [tangent_pair]
    apply TreeR.le_trans (y := N (D (pulled p b c n) (C 𝟙 h)) * N x)
    · apply r67C_le_of_sq_le _ _ (r84C_mul_nonneg (r85D_energyNorm_nonneg p _) (r85D_energyNorm_nonneg p _))
      rw [r85D_absR_square,← r84C_idP,r85D_energyNorm_square,r85D_energyNorm_square,
          ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
      exact r61C_haarPair_cauchySchwarz p _ _
    · rw [mul_comm,mul_comm (h*h)]
      exact TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p x) e

theorem two_errors (x y : H) (hi : 𝟘 ≤ -q.2) :
    abs (increment p b c n y + -(h * B v x)) ≤ h * (N (D y x) + h * N x) := by
    have e (i j k : F) : i + -k = (i + -j) + (j + -k) := by
        rw [add_assoc,← add_assoc (-j),neg_add_cancel,zero_add]
    rw [e _ (increment p b c n x),left_distrib,← mul_assoc h h]
    exact TreeR.le_trans (SComplex.absR_add_le _ _)
        (TreeR.add_le_add (coherent_bound p b c n y x) (tangent_error p b c n x hi))

end CNNA.FoilObserver
