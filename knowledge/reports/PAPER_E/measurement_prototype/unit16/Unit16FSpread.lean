import Unit16FPad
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

local notation "T" => (𝟙+𝟙:F)
local notation "lt" => TreeN.PathLT
local notation "num" => TreeR.natR (K := QStar)

theorem strand_keep (n j : TreeN) (hj : lt j n) (x : Bank p u) :
    keep p (s n) j (strand p false n x) = vac p (s n) ∧
    keep p (s n) j (strand p true n x) = strand p true n x := by
  induction n generalizing j with
  | nil => exact False.elim (TreeN.not_lt_zero _ hj)
  | cons i n ih =>
    cases i
    cases j with
    | nil => exact ⟨rfl,rfl⟩
    | cons h j =>
      cases h
      obtain ⟨l,r⟩ := ih j (TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hj))
      exact ⟨Prod.ext l (keep_vac p (s n) j),Prod.ext (keep_vac p (s n) j) r⟩

theorem copy_branch {n j : TreeN} (hj : lt j (s n)) (x : Bank p (s u)) :
    keep p (s (s n)) j (spread p n x) = strand p true (s n) x.2 := by
  have he : spread p n x = (strand p false n x.1,strand p true n x.2) := spread_route p n x.1 x.2
  rw [he]
  cases j with
  | nil => rfl
  | cons h j =>
    cases h
    have hi : lt j n := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hj)
    exact Prod.ext (strand_keep p n j hi _).1 (strand_keep p n j hi _).2

theorem copy_marginal {n j : TreeN} (hj : lt j (s n)) (x : Bank p (s u)) :
    weight p (s (s n)) (keep p (s (s n)) j (spread p n x)) = weight p u x.2 := by
  rw [copy_branch p hj,weight,strand_pair]
  rfl

theorem copy_joint {n j k : TreeN} (hj : lt j (s n)) (hk : lt k (s n)) (x : Bank p (s u)) :
    weight p (s (s n)) (keep p (s (s n)) k (keep p (s (s n)) j (spread p n x))) =
      weight p u x.2 := by
  rw [copy_branch p hj,(strand_keep p _ _ hk _).2,weight,strand_pair]
  rfl

theorem signal_keep (i : Bool) (n : TreeN) (x : Bank p u) :
    keep p (s n) n (strand p i n x) = strand p i n (keep p u o x) := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i
    · exact Prod.ext ih (keep_vac p (s n) n)
    · exact Prod.ext (keep_vac p (s n) n) ih

theorem copy_signal (n : TreeN) (x : Bank p (s u)) :
    keep p (s (s n)) (s n) (spread p n x) = spread p n (keep p (s u) u x) := by
  have hl : spread p n x = (strand p false n x.1,strand p true n x.2) := spread_route p n x.1 x.2
  have hr : spread p n (keep p (s u) u x) =
      (strand p false n (keep p u o x.1),strand p true n (keep p u o x.2)) :=
    spread_route p n _ _
  rw [hl,hr]
  exact Prod.ext (signal_keep p false n x.1) (signal_keep p true n x.2)

theorem copy_initial {n j : TreeN} (hj : lt j n) (x : Bank p (s u)) :
    onWeight p (s n) j (pad p n x) = 𝟘 := by
  have hv : keep p (s (s n)) (s j) (pad p n x) = vac p (s (s n)) :=
    Prod.ext (strand_keep p n j hj x.1).1 (strand_keep p n j hj x.2).1
  rw [onWeight,hv,weight,vac_inner]
  exact mul_zero _

theorem first_unchanged (n : TreeN) (x : Bank p (s u)) :
    weight p (s (s n)) (keep p (s (s n)) o (pad p n x)) = weight p u x.2 := by
  change weight p (s (s n)) (vac p (s n),strand p false n x.2) = _
  unfold weight
  change J*(join (form p (s n) (vac p (s n)) (vac p (s n)))
    (form p (s n) (strand p false n x.2) (strand p false n x.2))).1 = _
  rw [vac_inner,strand_pair]
  exact congrArg (fun z => J*z) (zero_add _)

end CNNA.PaperEUnit.Cascade
