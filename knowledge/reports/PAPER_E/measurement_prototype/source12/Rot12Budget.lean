import Rot12Source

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
local notation "num" => (TreeR.natR : TreeN → F)

theorem charge_unique (d : F) (e : β*d = 𝟙+a) : d = r.charge :=
    TreeR.mul_left_cancel_of_ne (leak_ne r.b) (e.trans r.tuned.symm)

theorem norm_scale (d : F) (q : C) : D (S d q) = d*d*D q := by
    unfold r173RotationNorm r179ComplexScale
    dsimp only
    rw [mul_mul_mul_comm d q.1 d,mul_mul_mul_comm d q.2 d,left_distrib]

theorem start_cost (q : C) (n : TreeN) :
    E p (start r q n) = (r.charge*r.charge+num n)*D q := by
    induction n with
    | nil =>
      change E p (prepare p c (S r.charge q)) = (r.charge*r.charge+𝟘)*D q
      obtain ⟨hl,hr,he⟩ := SixArm.frame p c
      rw [← omegaHaarCompletion_pair_self,prepare,r169Frame_pair p _ _ _ _ hl hr he,
          one_mul,one_mul,add_zero]
      exact norm_scale _ q
    | cons d n ih =>
      cases d
      have h := initial_blank r q (TreeN.le_refl n)
      rw [incoming_coords] at h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      dsimp only at hx hy
      change E p (replace p c (start r q n) n (-q.1,-q.2)) = (r.charge*r.charge+num (s n))*D q
      have he := (omegaHaarCompletion_pair_comm _ _ _).trans (apart p c n n)
      rw [replace,hx,hy,neg_zero,add_zero,add_zero,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_add_right,r169Frame_pair p _ _ 𝟙 𝟙 (same_mode p _ n)
              (same_mode p _ n) he,omegaHaarCompletion_pair_comm _ _ (r169Frame _ _ _ _ _),
          r169Frame_pair_left,hx,hy,mul_zero,mul_zero,add_zero,add_zero,zero_add,
          one_mul,one_mul,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg,
          omegaHaarCompletion_pair_self,ih,← TreeN.add_one,natR_add,natR_one,← add_assoc,
          right_distrib (_ + _ : F) 𝟙,one_mul,add_comm]
      rfl

theorem ledger (q : C) (n k : TreeN) :
    E p (run r q n k) = (r.charge*r.charge+num n)*D q := by
    induction k with
    | nil => exact start_cost r q n
    | cons d k ih =>
      cases d
      change E p (run r q n (s k)) = _
      rw [run_succ,← omegaHaarCompletion_pair_self,step_pair,omegaHaarCompletion_pair_self,ih]

theorem bank_norm (q : C) {n k : TreeN} (h : L k n) :
    D (bank p c (run r q n k)) = r.charge*r.charge*D q := by
    rw [sustained r q h,norm_scale,turn_norm]

theorem cost_split (q : C) {n k : TreeN} (h : L k n) :
    E p (run r q n k) = D (bank p c (run r q n k)) +
      num k*D q + num (TreeN.diff k n)*D q := by
    rw [ledger,bank_norm r q h,add_assoc,← right_distrib,← natR_add,TreeN.add_diff h,
        right_distrib]

theorem cost_per_active (q : C) {n k : TreeN} (h : X k n) :
    D (inlet p c (run r q n k) o) = D (pulse r q n k) ∧
    D (pulse r q n k) = D q := by
    rw [energy r q h,present r q h]
    refine ⟨?_,rfl⟩
    rw [r173RotationNorm]
    dsimp only
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
    exact turn_norm q k

end CNNA.PaperESource
