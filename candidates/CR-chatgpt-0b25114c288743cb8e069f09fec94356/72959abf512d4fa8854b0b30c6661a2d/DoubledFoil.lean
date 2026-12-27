import ChordTransfer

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

local notation "t" => omegaRealTwo
local notation "r" => ffFoilAdjacentCoord b
local notation "m" => TreeN.succ TreeN.one
local notation "h" => chord p b c m
local notation "l" => ofQ (ffGapAdjacent b)
local notation "δ" => (eps : TreeN → QStar)
local notation "f" => (t*t)

theorem real_negative : (𝟘 : F) ≤ -r.1 := by
    have hg : ((𝟙:QStar)+𝟙) ≤ r249P b := by
        have g : ((𝟙:QStar)+𝟙) = natCast (TreeN.one + TreeN.one) := by rw [natCast_add,natCast_one]
        rw [g]
        exact natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)))
    have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
    have hq := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hp)) hg
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),right_distrib,one_mul] at hq
    have hu := ff_gap_adjacent_le_inv b
    have he := ofQ_le_ofQ (TOField.le_trans (TOField.add_le_add hu hu) hq)
    rw [ofQ_add,ofQ_one] at he
    have hz := TreeR.add_le_add_right (-(l+l)) he
    rw [add_neg_cancel] at hz
    change (𝟘 : F) ≤ -(t*l + -𝟙)
    rw [omegaRealTwo_mul_eq_add,neg_add,neg_neg,add_comm]
    exact hz

theorem imaginary_positive : (𝟘 : F) ≤ r.2 := by
    have g : 𝟘 ≤ (𝟙 + -l)*l := by
        rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (ff_foil_adjacent_defect_pos b (Child.first (TreeN.zero_lt_succ _))))
    have e := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
        (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
    rw [zero_add] at e
    exact r84C_mul_nonneg e (r84C_mul_nonneg (r84C_sqrtR_nonneg _) g)

theorem double_orientation : (𝟘 : F) ≤ -(r240Powers r m).2 := by
    rw [r240_power_succ,r240_power_one]
    change (𝟘 : F) ≤ -(r.2*r.1+r.1*r.2)
    have e := r84C_mul_nonneg (real_negative b) (imaginary_positive b)
    have g := TreeR.add_le_add e e
    rw [zero_add,neg_mul] at g
    rw [neg_add,mul_comm r.2]
    exact g

theorem circle (x y : F) :
    t*(𝟙+ -((t*x+ -𝟙)*(t*x+ -𝟙)+ -(y*y))) + (f*x)*(f*x) =
        f*(f*x) + t*(((t*x+ -𝟙)*(t*x+ -𝟙)+y*y)+ -𝟙) := by
    let X := PE.var o
    let Y := PE.var (s o)
    let T := PE.one+PE.one
    let A := T*X + -PE.one
    let R := (T*T)*X
    exact fast_sound (lookup [x,y])
        (show fastCheck (T*(PE.one+ -(A*A+ -(Y*Y))) + R*R)
            ((T*T)*R + T*((A*A+Y*Y)+ -PE.one)) = true from by decide +kernel)

theorem double_exact : h*h + (f*l)*(f*l) = f*(f*l) := by
    have hu : r173RotationUnit r := r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b c)
    rw [standard_chord,NativeChord.chord_square _ (unit_power _ hu _),r240_power_succ,r240_power_one]
    have g := circle l r.2
    have e : (t*l + -𝟙)*(t*l + -𝟙) + r.2*r.2 = 𝟙 := hu
    rw [e,add_neg_cancel,mul_zero,add_zero] at g
    exact g

theorem double_small (k : TreeN) (hb : TreeN.PathLE (twoPow (s (s k))) b) :
    h ≤ ofQ (δ k) := by
    have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
    have e : inv (r249P b) ≤ δ (s (s k)) :=
        TOField.inv_le_inv (natCast_twoPow_pos _) (natCast_le
            (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))
    have g := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos hp)) e
    have y := TOField.mul_le_mul_of_nonneg_right (eps_nonneg (s (s k))) e
    have ha := ofQ_le_ofQ (TOField.le_trans (ff_gap_adjacent_le_inv_square b) (TOField.le_trans g y))
    rw [ofQ_mul] at ha
    have hn := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
        (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
    rw [zero_add] at hn
    have ht : 𝟘 ≤ f := r84C_mul_nonneg hn hn
    have hl := TreeR.mul_le_mul_of_nonneg_left ht (TreeR.mul_le_mul_of_nonneg_left ht ha)
    have he : f * ofQ (δ (s (s k))) = ofQ (δ k) := by
        rw [mul_assoc,omegaRealTwo_mul_eq_add (ofQ (δ (s (s k)))),← ofQ_add,eps_succ_add,
            omegaRealTwo_mul_eq_add,← ofQ_add,eps_succ_add]
    have hg : ∀ j z : F, j*(j*(z*z)) = (j*z)*(j*z) := by
        intro j z
        rw [← mul_assoc,mul_mul_mul_comm]
    rw [hg f (ofQ (δ (s (s k)))),he,← double_exact p b c] at hl
    have hq : (𝟘 : F) ≤ ofQ (δ k) := by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg k)
    apply r67C_le_of_sq_le _ _ hq
    have hz := TreeR.add_le_add_left (h*h) (omegaReal_square_nonneg (f*l))
    rw [add_zero] at hz
    exact TreeR.le_trans hz hl

end CNNA.FoilObserver
