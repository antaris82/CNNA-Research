import Unit16FOutput
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

local notation "lt" => TreeN.PathLT

def keep : (n : TreeN) → TreeN → Bank p n → Bank p n
  | [],_,_ => vac p o
  | _::n,[],x => (vac p n,x.2)
  | _::n,_::j,x => (keep n j x.1,keep n j x.2)

theorem keep_vac (n j : TreeN) : keep p n j (vac p n) = vac p n := by
  induction n generalizing j with
  | nil => rfl
  | cons i n ih =>
    cases j with
    | nil => rfl
    | cons h j => exact Prod.ext (ih j) (ih j)

theorem single_path (n j : TreeN) (hj : lt j n) (x : V p) :
    keep p n j (path p false n x) = vac p n ∧
    keep p n j (path p true n x) = path p true n x := by
  induction n generalizing j with
  | nil => exact False.elim (TreeN.not_lt_zero _ hj)
  | cons i n ih =>
    cases i
    cases j with
    | nil => exact ⟨rfl,rfl⟩
    | cons h j =>
      cases h
      obtain ⟨l,r⟩ := ih j (TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hj))
      exact ⟨Prod.ext l (keep_vac p n j),Prod.ext (keep_vac p n j) r⟩

def bright (n : TreeN) (b : F) := path p true (s n) (arm p (Q p g u) b)

theorem one_branch {n j : TreeN} (hj : lt j (s n)) (a b : F) :
    keep p (s n) j (state p g n a b) = bright p g n b := by
  rw [output]
  cases j with
  | nil => rfl
  | cons h j =>
    cases h
    have hi : lt j n := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hj)
    exact Prod.ext (single_path p n j hi _).1 (single_path p n j hi _).2

def weight (n : TreeN) (x : Bank p n) := J*(form p n x x).1

theorem lit (n : TreeN) (b : F) : weight p (s n) (bright p g n b) = b*b := by
  rw [weight,bright,path_pair]
  change J*(form p o (arm p (Q p g u) b) (arm p (Q p g u) b)).1 = _
  have hn : B p (Q p g u) (Q p g u) = 𝟙+𝟙 := by
    rw [← pulse_fires,pulse_pair]
    exact ready_norm p g
  rw [arm_form,hn,mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]

theorem marginal {n j : TreeN} (hj : lt j (s n)) (a b : F) :
    weight p (s n) (keep p (s n) j (state p g n a b)) = b*b := by
  rw [one_branch p g hj,lit]

theorem joint {n j k : TreeN} (hj : lt j (s n)) (hk : lt k (s n)) (a b : F) :
    weight p (s n) (keep p (s n) k (keep p (s n) j (state p g n a b))) = b*b := by
  rw [one_branch p g hj]
  have h : keep p (s n) k (bright p g n b) = bright p g n b :=
    (single_path p _ _ hk _).2
  rw [h,lit]

theorem coincident {n j : TreeN} (hj : lt j (s n)) (a b : F) :
    meter p g (s n) (keep p (s n) j (state p g n a b)) = b*b := by
  rw [one_branch p g hj,bright,path_lamp,arm_meter,lamp_record,mul_one]

end CNNA.PaperEUnit.Cascade
