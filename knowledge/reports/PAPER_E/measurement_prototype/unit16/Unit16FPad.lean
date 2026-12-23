import Unit16FCoherence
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

open CNNA.PaperEUnit.Transport (both both_iso cascade_iso)

def copyRun : (n : TreeN) → Bank p (s (s n)) → Bank p (s (s n))
  | [] => id
  | _::n => both p (s (s n)) (copyRun n) ∘ edge p (s n)

def copyUndo : (n : TreeN) → Bank p (s (s n)) → Bank p (s (s n))
  | [] => id
  | _::n => edge p (s n) ∘ both p (s (s n)) (copyUndo n)

theorem copy_iso (n : TreeN) : Iso p (s (s n)) (copyRun p n) (copyUndo p n) := by
  induction n with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons i n ih =>
    cases i
    exact cascade_iso (both_iso p ih) (edge_iso p (s n))

def strand (i : Bool) : (n : TreeN) → Bank p u → Bank p (s n)
  | [],x => x
  | _::n,x => bif i then (vac p (s n),strand i n x) else (strand i n x,vac p (s n))

def pad (n : TreeN) (x : Bank p (s u)) : Bank p (s (s n)) :=
  (strand p false n x.1,strand p false n x.2)

theorem strand_dark (i : Bool) (n : TreeN) : strand p i n (vac p u) = vac p (s n) := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i <;> exact Prod.ext (by first | exact ih | rfl) (by first | exact ih | rfl)

theorem strand_pair (i : Bool) (n : TreeN) (x y : Bank p u) :
    form p (s n) (strand p i n x) (strand p i n y) = form p u x y := by
  induction n with
  | nil => rfl
  | cons j n ih =>
    cases i
    · change join (form p (s n) (strand p false n x) (strand p false n y))
        (form p (s n) (vac p (s n)) (vac p (s n))) = _
      rw [ih,vac_inner]
      exact Prod.ext (add_zero _) (add_zero _)
    · change join (form p (s n) (vac p (s n)) (vac p (s n)))
        (form p (s n) (strand p true n x) (strand p true n y)) = _
      rw [ih,vac_inner]
      exact Prod.ext (zero_add _) (zero_add _)

theorem strand_sum (n : TreeN) (x y : Bank p u) :
    strand p false n (addBank p u x y) = addBank p (s n) (strand p false n x) (strand p false n y) := by
  induction n with
  | nil => rfl
  | cons j n ih => exact Prod.ext ih (vac_sum p (s n)).symm

theorem strand_scalar (q : C) (n : TreeN) (x : Bank p u) :
    strand p false n (scale p q u x) = scale p q (s n) (strand p false n x) := by
  induction n with
  | nil => rfl
  | cons j n ih => exact Prod.ext ih (vac_scalar p q (s n)).symm

theorem pad_linear (n : TreeN) :
    (∀ x y, pad p n (addBank p (s u) x y) = addBank p (s (s n)) (pad p n x) (pad p n y)) ∧
    (∀ q x, pad p n (scale p q (s u) x) = scale p q (s (s n)) (pad p n x)) ∧
    (∀ x y, form p (s (s n)) (pad p n x) (pad p n y) = form p (s u) x y) := by
  refine ⟨fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
  · exact Prod.ext (strand_sum p n x.1 y.1) (strand_sum p n x.2 y.2)
  · exact Prod.ext (strand_scalar p q n x.1) (strand_scalar p q n x.2)
  · exact congr (congrArg join (strand_pair p false n x.1 y.1)) (strand_pair p false n x.2 y.2)

def spread (n : TreeN) (x : Bank p (s u)) := copyRun p n (pad p n x)

theorem spread_pair (n : TreeN) (x y : Bank p (s u)) :
    form p (s (s n)) (spread p n x) (spread p n y) = form p (s u) x y := by
  rw [spread,spread,(copy_iso p n).inner,(pad_linear p n).2.2]

theorem spread_route (n : TreeN) (x y : Bank p u) :
    spread p n (x,y) = (strand p false n x,strand p true n y) := by
  induction n generalizing x y with
  | nil => rfl
  | cons i n ih =>
    cases i
    have h := ih x (vac p u)
    have k := ih (vac p u) y
    unfold spread pad at h k
    rw [strand_dark,strand_dark] at h
    rw [strand_dark] at k
    exact Prod.ext h k

end CNNA.PaperEUnit.Cascade
