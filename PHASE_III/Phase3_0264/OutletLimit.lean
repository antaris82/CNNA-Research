import Phase3_0264.ReturnLimit
import Phase3_0264.SixArm

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (cross_read)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.second
local notation "h₀" => c.g.first
local notation "W" => ffLateralIn p g
local notation "Y" => ffLateralOut p g
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "J" => emitted p c.toPorts b
local notation "R" => fresh p c.toPorts

theorem outlet_limit (z : V p) (hw : ∀ j, B p (W j) z = 𝟘) :
    ConvergesTo (fun n => J z (s n)) (X z + I z * I z) := by
    have hc : clean p c.toPorts (T z) :=
        ⟨(right_slot p c.toPorts b z).trans (hw o),
         fun j => (right_inlet p c.toPorts b z j).trans (hw (s j))⟩
    have ha (n : TreeN) : J z (s n) = R (T z) * R (T z) + J (T z) n := by
        have h := TailLedger.emission_append p c.toPorts b z TreeN.one n
        change J z (s n) = 𝟘 + R (T z) * R (T z) + J (T z) n at h
        rwa [zero_add] at h
    have ht := TreeR.converges_add (omegaRealConverges_constant (R (T z) * R (T z)))
        (total_emitted p c.toPorts b (T z) hc)
    rw [add_comm _ (X (T z)),TailLedger.one_step] at ht
    simp only [ha]
    exact ht

theorem shift_read (z : V p) (j : TreeN) :
    B p (Y (s (s j))) (T z) = B p (Y (s j)) z := by
    let l := ffLateralLimit p h₀ true
    let u := ewBridgeOutletStep p h₀ c.k b (l z)
    have ht := cl104_step_pair p g c.k c.lo b (Y (s j)) u
    rw [cl104_step_vs p g c.k c.lo] at ht
    have hu : B p (Y (s j)) u = B p (Y (s j)) (l z) :=
        cross_read p h₀ c.k c.ko b (l z) c.g.secondOut (Ne.symm c.g.outOut)
            (Ne.symm c.g.inOut) c.lo (s j)
    have hf := ff_lateral_other_cut_fixed p h₀ true c.g.secondOut (Ne.symm c.g.outOut)
        (Ne.symm c.g.inOut) (Y (s j))
    have he : omegaHaarCompletion_reminimize p
        (ffBufferRead c.g.first.node c.g.first.arity c.g.secondOut) (Y (s j)) = Y (s j) :=
        ff_buffer_read_same p c.g.first.node c.g.first.arity c.g.secondOut (s j)
    rw [he] at hf
    have hv := ff_lateral_limit_pair p h₀ true (Y (s j)) z
    rw [hf] at hv
    exact ht.trans (hu.trans hv)

theorem stored_read (z : V p) (n j : TreeN) :
    B p (Y (s j)) (U (s n + j) z) = R (U (s n) z) := by
    induction j with
    | nil =>
        change B p (Y (s o)) (U (s n + o) z) = _
        rw [TreeN.add_zero]
        rfl
    | cons h j ih =>
        cases h
        change B p (Y (s (s j))) (U (s n + s j) z) = _
        rw [TreeN.add_succ]
        exact (shift_read p c b (U (s n+j) z) j).trans ih

def occupation (y : V p) : TreeN → F
    | [] => 𝟘
    | _ :: j => occupation y j + B p (Y (s j)) y * B p (Y (s j)) y

theorem occupation_step (z : V p) (n : TreeN) :
    occupation p c (T z) (s n) = occupation p c z n + R (T z) * R (T z) := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change occupation p c (T z) (s n) + B p (Y (s (s n))) (T z) * B p (Y (s (s n))) (T z) =
            (occupation p c z n + B p (Y (s n)) z * B p (Y (s n)) z) + _
        rw [ih,shift_read,add_right_comm]

theorem occupation_eq (z : V p) (n : TreeN) :
    occupation p c (U n z) n = J z n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change occupation p c (T (U n z)) (s n) =
            J z n + R (T (U n z)) * R (T (U n z))
        rw [occupation_step,ih]

theorem occupation_limit (z : V p) (hw : ∀ j, B p (W j) z = 𝟘) :
    ConvergesTo (fun n => occupation p c (U (s n) z) (s n)) (X z + I z * I z) := by
    simp only [occupation_eq]
    exact outlet_limit p c b z hw

end CNNA.Radiative
