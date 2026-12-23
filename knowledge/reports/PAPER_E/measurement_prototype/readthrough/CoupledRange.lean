import CoupledWriter
import Ranging

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.DotBallisticRanging
open CNNA.PaperETrain CNNA.PaperESpace CNNA.PaperEPrototype LocalStar.Rootless.PortBridge

namespace CNNA.PaperECapture

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "S" => ffPairedLateralStep
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "E" => omegaHaarCompletion_energy
local notation "rad" => TreeZ.absN

def Stamp2 (T : H p → H p) (q : C) (d : TreeN) (x : TreeZ) (a b : TreeN) :=
  First p c (travel T (atom p c 𝟘 q)) x a ∧ First p c (travel T (atom p c (-Z d) q)) x b

variable {p c} {T R : H p → H p} (hh : Native p c U U T R)
include hh

/-- The right-only impulse of the dispersive calibration is unusable on the ballistic step. -/
theorem blind_left (z : TreeZ) {d : TreeN} (hd : TreeN.PathLT o d) (n : TreeN) :
    cell p c (paths p c T z n) (z+ -Z d) = czero := by
  have hn : z+ -Z d+ -Z n ≠ z := by
    intro he
    rw [add_assoc,← neg_add,← TreeZ.ofN_add] at he
    have hn := congrArg Neg.neg (CRing.add_left_cancel (he.trans (CSR.add_zero _).symm))
    rw [neg_neg,neg_zero,← TreeZ.ofN_zero] at hn
    exact TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hd (TreeN.le_add_right d n))
      (TreeZ.ofN_injective hn.symm)
  rw [paths,transport hh,atom_off _ _ _ _ _ hn]
  cases TreeZ.decEq (z+ -Z d+ Z n) z with
  | isTrue e => rw [e,atom_same]; rfl
  | isFalse e => rw [atom_off _ _ _ _ _ e]

variable (q : C) (hr : q.1 ≠ 𝟘) (hl : q.2 ≠ 𝟘)
include hr hl

theorem decoded {m d : TreeN} (hd : TreeN.PathLT o d) (x : TreeZ) :
    (Stamp2 p c T q d x (m+d) m ↔ x = -Z (m+d)) ∧
    (Stamp2 p c T q d x (m+d) ((m+d)+d) ↔ x = Z (m+d)) := by
  simp only [Stamp2,first_iff_ballistic hh q hr hl,neg_zero,add_zero,neg_neg]
  have la : rad (-Z (m+d)) = m+d := by rw [TreeZ.absN_neg,TreeZ.absN_ofN]
  have lb : rad (-Z (m+d)+Z d) = m := by
    rw [TreeZ.ofN_add,neg_add,add_assoc,neg_add_cancel,add_zero,TreeZ.absN_neg,TreeZ.absN_ofN]
  have ra := TreeZ.absN_ofN (m+d)
  have rb : rad (Z (m+d)+Z d) = (m+d)+d := by rw [← TreeZ.ofN_add,TreeZ.absN_ofN]
  exact ⟨⟨fun h => ranging hd (h.1.symm.trans la.symm) (h.2.symm.trans lb.symm),
      fun e => e.symm ▸ And.intro la.symm lb.symm⟩,
    ⟨fun h => ranging hd (h.1.symm.trans ra.symm) (h.2.symm.trans rb.symm),
      fun e => e.symm ▸ And.intro ra.symm rb.symm⟩⟩

/-- A nonzero slot from a point test decodes the position directly when the
    propagation lane is known. Intervening writes do not change this criterion. -/
theorem slot_location (j k z : TreeZ) (t a : TreeN) :
    let y := travel (recordStep p c T j k) (atom p c z q) (s t+a)
    (read p c true a y ≠ 𝟘 ↔ j = z+Z (s t)) ∧
    (read p c false a y ≠ 𝟘 ↔ k = z+ -Z (s t)) := by
  dsimp only
  have h := history hh j k (atom p c z q) t a
  dsimp only at h
  rw [h.1,h.2,transport hh,transport hh]
  constructor
  · cases TreeZ.decEq (j+ -Z (s t)) z with
    | isTrue e =>
      rw [e,atom_same]
      exact ⟨fun _ => by rw [← e,add_assoc,neg_add_cancel,add_zero],fun _ => hr⟩
    | isFalse e =>
      rw [atom_off _ _ _ _ _ e]
      exact ⟨fun h => False.elim (h rfl),fun h => False.elim (e (by rw [h,add_assoc,add_neg_cancel,add_zero]))⟩
  · cases TreeZ.decEq (k+Z (s t)) z with
    | isTrue e =>
      rw [e,atom_same]
      exact ⟨fun _ => by rw [← e,add_assoc,add_neg_cancel,add_zero],fun _ => hl⟩
    | isFalse e =>
      rw [atom_off _ _ _ _ _ e]
      exact ⟨fun h => False.elim (h rfl),fun h => False.elim (e (by rw [h,add_assoc,neg_add_cancel,add_zero]))⟩

end CNNA.PaperECapture
