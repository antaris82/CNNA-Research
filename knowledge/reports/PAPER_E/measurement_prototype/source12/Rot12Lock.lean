import Rot12Hold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.PaperFNativeSampling CNNA.PaperEPrototype
namespace CNNA.PaperESource

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "X" => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (r : Machine p c)
local notation "a" => cl104A r.b
local notation "β" => cl104Beta r.b
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm

local notation "R" => nativeOutletSurvival r.b

def minusPair (x y : C) : C := (x.1 + -y.1,x.2 + -y.2)

theorem shift_difference (z x y : C) :
    minusPair (M z x) (M z y) = M z (minusPair x y) := by
    unfold minusPair r173RotationMul
    dsimp only
    rw [neg_add,neg_add,add_add_add_comm _ (-(z.2*x.2)),
        add_add_add_comm (z.2*x.1) (z.1*x.2)]
    simp only [left_distrib,mul_neg,neg_add]

theorem same_shift (x y : C) : squareGap (M O x) (M O y) = squareGap x y := by
    change D (minusPair (M O x) (M O y)) = D (minusPair x y)
    rw [shift_difference,same_cost]

theorem contract (x y q : C) :
    squareGap (advanceBank r x q) (advanceBank r y q) = R*squareGap x y := by
    have e : minusPair (advanceBank r x q) (advanceBank r y q) = S a (minusPair x y) := by
        simp only [minusPair,advanceBank,r179ComplexScale,add_sub_add_right,left_distrib,mul_neg]
    change D (minusPair _ _) = R*D (minusPair x y)
    rw [e,norm_scale]
    rfl

theorem bank_error (x y : V p) (q : C) {n : TreeN} (hx : uniform c x q n)
    (hy : uniform c y q n) {k : TreeN} (hk : L k n) :
    squareGap (bank p c (evolve r x k)) (bank p c (evolve r y k)) =
    cl104Pow R k*squareGap (bank p c x) (bank p c y) := by
    induction k with
    | nil => exact (one_mul _).symm
    | cons d k ih =>
        cases d
        have h := TreeN.lt_of_succ_le hk
        change squareGap (bank p c (evolve r x (s k))) (bank p c (evolve r y (s k))) = cl104Pow R (s k)*_
        rw [evolve_succ,evolve_succ,bank_update r _ _ (advance_supply r x q k (hx k h)),
            bank_update r _ _ (advance_supply r y q k (hy k h)),same_shift,contract,ih (TreeN.le_of_lt h),
            cl104_pow_succ,mul_assoc]

theorem output_error (x : V p) (q : C) {n : TreeN} (hx : uniform c x q n)
    {k : TreeN} (hk : X k n) :
    squareGap (tape p c (evolve r x (s k)) o) (turn q k) =
    (β*β)*cl104Pow R k*squareGap (bank p c x) (S r.charge q) := by
    let y := start r q n
    have hy : uniform c y q n := fun _ h => prepared_train r q h
    have he : tape p c (evolve r y (s k)) o = turn q k := by
        unfold y
        rw [on_start]
        exact emitted r q hk
    have e : minusPair (tape p c (evolve r x (s k)) o) (tape p c (evolve r y (s k)) o) =
       S β (minusPair (bank p c (evolve r x k)) (bank p c (evolve r y k))) := by
        rw [evolve_succ,evolve_succ,fresh_mass r _ _ (advance_supply r x q k (hx k hk)),
            fresh_mass r _ _ (advance_supply r y q k (hy k hk))]
        simp only [minusPair,r179ComplexScale,add_sub_add_right,left_distrib,mul_neg]
    change D (minusPair _ _) = _
    rw [← he,e,norm_scale]
    have hb := bank_error r x y q hx hy (TreeN.le_of_lt hk)
    rw [show bank p c y = _ from bank_initial r q n] at hb
    exact (congrArg (fun u => β*β*u) hb).trans (mul_assoc _ _ _).symm

def unloaded (q : C) (n : TreeN) : V p :=
    omegaHaarCompletion_difference p (start r q n) (prepare p c (S r.charge q))

theorem unloaded_bank (q : C) (n : TreeN) : bank p c (unloaded r q n) = (𝟘,𝟘) := by
    have e := (bank_initial r q n).trans (prepared p c (S r.charge q)).symm
    refine Prod.ext ?_ ?_
    · have h := congrArg Prod.fst e
      unfold bank at h
      dsimp only at h
      exact (omegaHaarCompletion_pair_difference_right _ _ _ _).trans (by rw [h,add_neg_cancel])
    · have h := congrArg Prod.snd e
      unfold bank at h
      dsimp only at h
      exact (omegaHaarCompletion_pair_difference_right _ _ _ _).trans (by rw [h,add_neg_cancel])

theorem unloaded_supply (q : C) (n : TreeN) : uniform c (unloaded r q n) q n := by
    intro j h
    have e := prepared_train r q h
    have b : inlet p c (prepare p c (S r.charge q)) j = (𝟘,𝟘) :=
        initial_blank r q (TreeN.zero_le _)
    rw [incoming_coords] at b e
    have u := congrArg Prod.fst b
    have v := congrArg Prod.snd b
    dsimp only at u v
    rw [incoming_coords,unloaded,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,u,v,neg_zero,add_zero,add_zero,e]

theorem relaxation (f : TreeN → V p) (v q : C)
    (hx : ∀ k, uniform c (f k) q (s k))
    (hv : ∀ k, bank p c (f k) = v) :
    ConvergesTo (fun k => squareGap (tape p c (evolve r (f k) (s k)) o) (turn q k)) 𝟘 := by
    have e (k : TreeN) := output_error r (f k) q (hx k) (TreeN.lt_succ_self k)
    have h := TreeR.converges_mul
       (TreeR.converges_mul (omegaRealConverges_constant (β*β))
        (CNNA.PaperFOutletLimit.fixed_tail_limit r.b))
       (omegaRealConverges_constant (squareGap v (S r.charge q)))
    rw [mul_zero,zero_mul] at h
    have g : (fun k => squareGap (tape p c (evolve r (f k) (s k)) o) (turn q k)) =
        fun k => β*β*cl104Pow R k*squareGap v (S r.charge q) := by
        funext k
        rw [e k,hv]
    rw [g]
    exact h

theorem from_dark (q : C) :
    ConvergesTo (fun k => squareGap (tape p c (evolve r (unloaded r q (s k)) (s k)) o) (turn q k)) 𝟘 :=
    relaxation r (fun k => unloaded r q (s k)) (𝟘,𝟘) q
      (fun _ => unloaded_supply r q _) (fun _ => unloaded_bank r q _)

end CNNA.PaperESource
