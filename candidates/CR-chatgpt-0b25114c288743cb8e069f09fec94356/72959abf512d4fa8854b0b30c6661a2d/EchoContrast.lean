import FoilObserver
import SkewOrder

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

open CNNA.StarTriangle (twice_active product_active)
local notation "energy" => ffFoilCutEnergy p b c n
local notation "t" => omegaRealTwo

theorem energy_read (x : H) :
    energy x = (q.1 * B u x + -(q.2 * B v x)) * (q.1 * B u x + -(q.2 * B v x)) := by
    change sample p b c n x * sample p b c n x = _
    rw [all_states]

theorem signed_identification (x y : H) (h : B u x = B u y) (hn : q.2 ≠ 𝟘)
    (g : sample p b c n x = sample p b c n y) : B v x = B v y := by
    rw [all_states,all_states,h] at g
    have e := congrArg Neg.neg (CRing.add_left_cancel g)
    rw [neg_neg,neg_neg] at e
    exact TreeR.mul_left_cancel_of_ne hn e

theorem blind_exact (x y : H) (h : B u x = B u y) (g : B v x = B v y) :
    sample p b c n x = sample p b c n y := by
    rw [all_states,all_states,h,g]

theorem polar (x y : F) :
    (x + -y)*(x + -y) + -((x+y)*(x+y)) = -(t*(t*(x*y))) := by
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.one+PE.one
    exact fast_sound (lookup [x,y])
        (show fastCheck ((X+ -Y)*(X+ -Y)+ -((X+Y)*(X+Y))) (-(T*(T*(X*Y)))) = true from by decide +kernel)

theorem echo_contrast (x y : H) (h : B u x = B u y) (g : B v y = -(B v x)) :
    energy x + -energy y = -(t*(t*((q.1 * B u x)*(q.2 * B v x)))) := by
    rw [energy_read,energy_read,← h,g,mul_neg,neg_neg,polar]

theorem distinguishes (x y : H) (h : B u x = B u y) (g : B v y = -(B v x)) :
    energy x = energy y ↔ (q.1 * B u x)*(q.2 * B v x) = 𝟘 := by
    have e := echo_contrast p b c n x y h g
    constructor
    · intro he
      rw [he,add_neg_cancel] at e
      have hh := congrArg Neg.neg e
      rw [neg_zero,neg_neg] at hh
      apply TreeR.mul_left_cancel_of_ne Interleave.two_ne
      apply TreeR.mul_left_cancel_of_ne Interleave.two_ne
      rw [mul_zero,mul_zero,hh]
    · intro he
      rw [he,mul_zero,mul_zero,neg_zero] at e
      exact CRing.eq_of_add_neg_eq_zero e

theorem mirror_chart (x y : F) :
    energy (C x y) + -energy (C x (-y)) = -(t*(t*((q.1*x)*(q.2*y)))) := by
    have h := ff_foil_cut_coherent_mirror_energy p b c n x y
    have g := congrArg (fun z : F × F => z.1 + -z.2) h
    exact g.trans (polar _ _)

end CNNA.FoilObserver
