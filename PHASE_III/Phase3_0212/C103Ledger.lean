import Phase3_0212.C103Frame
-- CL-103 (claim f9f551556c074550971b4c2fa14e514d): accepted candidate file candidates/CL-103/f9f551556c074550971b4c2fa14e514d/C103Ledger.lean, body verbatim; integrated as native module Phase3_0212.C103Ledger; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy

def c103Weight (o : N) (k : TreeN) (x : H o) (j : Child (r248Arity k)) : TreeR QStar :=
    ofQ (r249M k*inv (r249P k)) * (B o x (ffMCSibV o k j)*B o x (ffMCSibV o k j))

theorem c103_weight_nonneg (o : N) (k : TreeN) (x : H o) (j : Child (r248Arity k)) :
    𝟘 ≤ c103Weight o k x j := by
    have hp : (𝟘 : QStar) < r249P k := natCast_pos (TreeN.zero_lt_succ _)
    have hm : (𝟘 : QStar) < r249M k := natCast_pos (TreeN.zero_lt_succ _)
    have hc : (𝟘 : TreeR QStar) ≤ ofQ (r249M k*inv (r249P k)) :=
        ofQ_le_ofQ (mul_nonneg (le_of_lt hm) (le_of_lt (inv_pos hp)))
    have hh := TreeR.mul_le_mul_of_nonneg_left hc (omegaReal_square_nonneg (B o x (ffMCSibV o k j)))
    rw [mul_zero] at hh
    exact hh

theorem c103_weight_sum (o : N) (k : TreeN) (f : Child (r248Arity k) → QStar) :
    let L := Child.enum (r248Arity k)
    let x := ffMCSiblingChart o k L f
    sumRL L (c103Weight o k x) = E o x := by
    let L := Child.enum (r248Arity k)
    let x := ffMCSiblingChart o k L f
    have h : c103Effects o k L x = x :=
        (c103_actual_cut_effects o k L L f).symm.trans (c103_full_resolution o k f)
    change sumRL L (c103Weight o k x) = E o x
    rw [← omegaHaarCompletion_pair_self]
    calc
        _ = B o x (c103Effects o k L x) := by
            unfold c103Effects
            rw [p3b_finite_linear_sum_pair]
            apply sumRL_congr
            intro j _
            unfold c103Weight
            rw [mul_assoc]
        _ = _ := congrArg (B o x) h

theorem c103_collective_inner (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (j : Child (r248Arity k)) (hj : InL j L) :
    B o (ffMCSiblingChart o k L (fun _ => 𝟙)) (ffMCSibV o k j) =
        ofQ (inv (r249M k)*(r249P k + -natCast (K := QStar) (Word.depth L))) := by
    rw [ff_mc_sibling_chart_gram_read o k L hL _ j hj,mul_one,c103_list_count_q]

theorem c103_collective_outer (o : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (j : Child (r248Arity k)) (hj : ¬ InL j L) :
    B o (ffMCSiblingChart o k L (fun _ => 𝟙)) (ffMCSibV o k j) =
        ofQ ((-inv (r249M k))*natCast (K := QStar) (Word.depth L)) := by
    rw [c103_sibling_chart_exterior_read o k L _ j (fun i hi he => hj (he ▸ hi)),c103_list_count_q]

theorem c103_collective_energy (o : N) (k : TreeN) (L : List (Child (r248Arity k))) (hL : NodupL L) :
    E o (ffMCSiblingChart o k L (fun _ => 𝟙)) =
        ofQ (natCast (K := QStar) (Word.depth L) *
            (inv (r249M k)*(r249P k + -natCast (K := QStar) (Word.depth L)))) := by
    rw [ff_mc_sibling_chart_energy o k L hL _]
    apply congrArg ofQ
    simp only [one_mul,mul_one,c103_list_count_q]
    let c : QStar := inv (r249M k)*(r249P k + -natCast (K := QStar) (Word.depth L))
    calc
        _ = sumL L (fun _ => (𝟙 : QStar)*c) := by
            apply sumL_congr
            intro j _
            rw [one_mul]
        _ = _ := by rw [sumL_mul_right,c103_list_count_q]

theorem c103_singleton_effect (o : N) (k : TreeN) (x : H o) (j : Child (r248Arity k)) :
    c103Effects o k [j] x =
        omegaHaarCompletion_scale o
            (ofQ (r249M k*inv (r249P k))*B o x (ffMCSibV o k j)) (ffMCSibV o k j) := by
    change omegaHaarCompletion_add o _ (omegaHaarCompletion_zero o) = _
    rw [omegaHaarCompletion_add_zero]

theorem c103_proper_effect_collective (o : N) (k : TreeN)
    (K : List (Child (r248Arity k))) (hK : NodupL K) :
    let x := ffMCSiblingChart o k K (fun _ => 𝟙)
    c103Effects o k K x =
        omegaHaarCompletion_scale o
            (ofQ (inv (r249P k)*(r249P k + -natCast (K := QStar) (Word.depth K)))) x := by
    dsimp only
    rw [← c103_actual_cut_effects]
    exact c103_scaled_sibling_collective o k K hK

theorem c103_effect_contrast (o : N) (k : TreeN)
    (K : List (Child (r248Arity k))) (hK : NodupL K)
    (f : Child (r248Arity k) → QStar) (hf : sumL K f = 𝟘) :
    let x := ffMCSiblingChart o k K f
    c103Effects o k K x = x := by
    dsimp only
    rw [← c103_actual_cut_effects]
    exact c103_scaled_sibling_contrast o k K hK f hf

end LocalStar.Rootless
