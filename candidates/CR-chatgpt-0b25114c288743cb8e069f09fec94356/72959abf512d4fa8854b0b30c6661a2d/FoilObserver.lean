import ObserverCuts
import Phase3_0200.FoilCutBackAction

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

def sample (x : H) := B u (P a (run x))

def pulled := C q.1 (-q.2)

def slopeProbe := D (pulled p b c n) u

def chord := N (slopeProbe p b c n)

def increment (x : H) := sample p b c n x + -B u x

theorem unit_power (w : r173RotationCoord) (hw : r173RotationUnit w) (j : TreeN) :
    r173RotationUnit (r240Powers w j) := by
    induction j with
    | nil => exact r173Rotation_one_unit
    | cons h j ih => exact r173Rotation_mul_unit _ _ hw ih

theorem chart_axis : C 𝟙 𝟘 = u := by
    unfold ffFoilAdjacentChart omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem actual_pull : run (pulled p b c n) = u := by
    have hu : r173RotationUnit q :=
        unit_power _ (r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c)) n
    have e : r173RotationMul q (q.1,-q.2) = r173RotationOne := r173Rotation_mul_inv q hu
    rw [pulled,ff_foil_adjacent_actual_iterate,e]
    exact chart_axis p b c

theorem sample_pair (x : H) : sample p b c n x = B (pulled p b c n) x := by
    have h : P a u = u := (p3cy_adjacent_angle_mode p b c).1
    rw [sample,← omegaHaarCompletion_reminimize_selfAdjoint,h]
    have g := omegaHaarCompletion_responseIterate_pair p a d n (pulled p b c n) x
    rwa [actual_pull] at g

theorem all_states (x : H) : sample p b c n x = q.1 * B u x + -(q.2 * B v x) := by
    rw [sample_pair,pulled,ffFoilAdjacentChart,omegaHaarSpectralPlane,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,neg_mul]
    rfl

theorem residual_read (x : H) :
    sample p b c n x + -sample p b c n (P a x) = -(q.2 * B v x) := by
    have hu : P a u = u := (p3cy_adjacent_angle_mode p b c).1
    have hv : P a v = omegaHaarCompletion_zero p :=
        omegaHaarSpectralComplex_mode_transverse p a d _ _ u (p3cy_adjacent_angle_mode p b c)
    rw [all_states,all_states,← omegaHaarCompletion_reminimize_selfAdjoint,hu,
        ← omegaHaarCompletion_reminimize_selfAdjoint,hv,omegaHaarCompletion_pair_zero_left,
        mul_zero,neg_zero,add_zero,add_comm,← add_assoc,neg_add_cancel,zero_add]

theorem chord_square : chord p b c n * chord p b c n =
    (q.1 + -𝟙)*(q.1 + -𝟙) + q.2*q.2 := by
    rw [chord,r85D_energyNorm_square,← omegaHaarCompletion_pair_self,slopeProbe,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,← chart_axis p b c,pulled]
    simp only [ff_foil_adjacent_chart_pair,neg_mul,mul_neg,neg_neg,mul_zero,zero_mul,neg_zero,add_zero,
        mul_one,one_mul]
    let X := PE.var o
    let Y := PE.var (s o)
    exact fast_sound (lookup [q.1,q.2])
        (show fastCheck (((X*X+Y*Y)+ -X)+ -(X+ -PE.one))
            ((X+ -PE.one)*(X+ -PE.one)+Y*Y) = true from by decide +kernel)

theorem coherent_return (x y : H) :
    increment p b c n x + -increment p b c n y = B (slopeProbe p b c n) (D x y) := by
    rw [increment,increment,sample_pair,sample_pair,omegaHaarCompletion_pair_difference_right,
        slopeProbe,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left]

theorem coherent_bound (x y : H) :
    abs (increment p b c n x + -increment p b c n y) ≤ chord p b c n * N (D x y) := by
    rw [coherent_return,chord]
    apply r67C_le_of_sq_le _ _ (r84C_mul_nonneg (r85D_energyNorm_nonneg p _) (r85D_energyNorm_nonneg p _))
    rw [r85D_absR_square,← r84C_idP,r85D_energyNorm_square,r85D_energyNorm_square,
        ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact r61C_haarPair_cauchySchwarz p _ _

theorem coherent_cut (e : OmegaHaarAnchorIndex) (x : H) :
    abs (increment p b c n x + -increment p b c n (P e x)) ≤ chord p b c n * N (Q e x) :=
    coherent_bound p b c n x (P e x)

end CNNA.FoilObserver
