import Unit16Lamp
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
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
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

open Cascade (vac weight tally fuel pad keep)
def initial (d : TreeN) (x : Bank p u) := pad p d (x,vac p u)

theorem initial_form (d : TreeN) (x y : Bank p u) :
    form p (s (s d)) (initial p d x) (initial p d y) = form p u x y := by
  refine ((Cascade.pad_linear p d).2.2 (x,vac p u) (y,vac p u)).trans ?_
  change join (form p u x y) (form p u (vac p u) (vac p u)) = _
  rw [Cascade.vac_inner]
  exact Prod.ext (add_zero _) (add_zero _)

theorem cold (d : TreeN) (x : Bank p u) : tally p d (initial p d x) = 𝟘 := by
  refine (Cascade.pad_tally p d (x,vac p u)).trans ?_
  change J*(form p u (vac p u) (vac p u)).1=𝟘
  rw [Cascade.vac_inner]
  exact mul_zero _

theorem credit (d : TreeN) (x : Bank p u) :
    fuel p g d (initial p d x) = TreeR.natR (s d)*(form p u x x).1 := by
  have e := Cascade.copy_balance p g d (initial p d x)
  rwa [cold,zero_add,initial_form] at e

theorem paid (d t : TreeN) (x : Bank p u) :
    let y := amplify p g d (run p g t x)
    tally p d y + fuel p g d y = fuel p g d (initial p d x) := by
  dsimp only
  rw [Cascade.copy_balance,faithful,(reversible p g t).inner,credit]

theorem agreement {d i j : TreeN} (hi : TreeN.PathLT i (s d)) (hj : TreeN.PathLT j (s d))
    (a b : F) (t : TreeN) :
    let y := amplify p g d (outputState p g a b t)
    let cut := keep p (s (s d))
    let norm := Cascade.weight p (s (s d))
    norm (cut i y) = light p g a b t ∧ norm (cut j (cut i y)) = light p g a b t := by
  exact ⟨(Cascade.copy_marginal p hi _).trans (signal p g a b t),
    (Cascade.copy_joint p hi hj _).trans (signal p g a b t)⟩

def select (t : TreeN) := Tag.flip p g ∘ Transport.both p u (run p g t)
def deselect (t : TreeN) := Transport.both p u (unrun p g t) ∘ Tag.flip p g

theorem select_iso (t : TreeN) : Iso p (s u) (select p g t) (deselect p g t) :=
  Transport.cascade_iso (Tag.reversible p g) (Transport.both_iso p (reversible p g t))

theorem silent_run (t : TreeN) : run p g t (vac p u) = vac p u := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    change couple p g (run p g t (vac p u)) = _
    rw [ih]
    exact Prod.ext (Cascade.wire_vac p g 𝟘) (Cascade.wire_vac p g W)

theorem selected (t : TreeN) (x : Bank p u) :
    select p g t (x,vac p u) = labelled p g (run p g t x) := by
  change Tag.flip p g (run p g t x,run p g t (vac p u)) = _
  rw [silent_run]
  rfl

end CNNA.PaperEUnit.Exchange
