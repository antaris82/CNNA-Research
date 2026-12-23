import Contact12Adaptive
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

variable (q : C) (b : TreeN → Bool) (n : TreeN)

open CNNA.SixArmBudget

theorem volume :
    inputPrefix (fun j => incoming q (b j)) n = num (prior b n)*D q := by
  induction n with
  | nil => exact (zero_mul _).symm
  | cons j n ih =>
    cases j
    change D (incoming q (b n)) + inputPrefix _ n = num (prior b (s n))*D q
    rw [ih,prior_succ]
    cases b n
    · change 𝟘*𝟘+𝟘*𝟘+num (prior b n)*D q = num (prior b n)*D q
      rw [zero_mul,zero_add,zero_add]
    · change (-q.1)*(-q.1)+(-q.2)*(-q.2)+num (prior b n)*D q = num (s (prior b n))*D q
      rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg,← TreeN.add_one,natR_add,natR_one,
        right_distrib,one_mul,add_comm]
      rfl

theorem cost (hc : 𝟙 ≤ K*capacity q) {t : TreeN} (ht : L t n) :
    let v := actual m g K q b n t
    E p v.data + CNNA.PaperETrigger.balance v =
      (m.charge*m.charge+num (prior b n))*D q + num n*(𝟙+𝟙) := by
  have he : E p (cycle m g K q b n t) = E p (seed m q b n) := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      cases j
      have hh := TreeN.lt_of_succ_le ht
      exact (resolved m g K q b n hc hh).2.2.1.trans (ih (TreeN.le_of_lt hh))
  dsimp only
  rw [data m g K q b n ht,he,actual,equivalent m g K _ _ _ ht,stored_cost,
      ← omegaHaarCompletion_pair_self,seed,prefix_prepare_energy,norm_scale,volume,right_distrib]

theorem tracks (hc : 𝟙 ≤ K*capacity q) {k a : TreeN} (ht : L (s k + a) n) :
    let v := actual m g K q b n (s k+a)
    lamp p g (atAge p g v.past a) = (if b k then 𝟙 else 𝟘) ∧
    tape p c v.data a = if b k then turn q (prior b k) else (𝟘,𝟘) := by
  dsimp only
  rw [record m g K q b n hc ht,data m g K q b n ht]
  constructor
  · cases b k
    · exact lamp_ready p g
    exact lamp_record p g (s a)
  induction a with
  | nil =>
    change L (s k+o) n at ht
    change tape p c (cycle m g K q b n (s k+o)) o = _
    rw [TreeN.add_zero] at ht ⊢
    exact (resolved m g K q b n hc (TreeN.lt_of_succ_le ht)).2.1
  | cons j a ih =>
    cases j
    change L (s k+s a) n at ht
    change tape p c (cycle m g K q b n (s k+s a)) (s a) = _
    rw [TreeN.add_succ] at ht ⊢
    have hh := TreeN.lt_of_succ_le ht
    exact ((resolved m g K q b n hc hh).2.2.2 a).trans (ih (TreeN.le_of_lt hh))

end CNNA.PaperETrigger.Live
