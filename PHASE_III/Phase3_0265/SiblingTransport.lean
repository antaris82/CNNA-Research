import Phase3_0265.SiblingCapture

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.SiblingCapture

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "L" => mode p g c.l
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "G" => Radiative.step p c b
local notation "O" => Radiative.orbit p c b
local notation "Q" => LoadedContact.pulse p c
local notation "VRun" => run p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem shift_source_fixed (w : Child (r248Arity (g).arity)) (j : TreeN) :
    ffLateralLimit p gR false (mode p g w j) = mode p g w j := by
    apply ff_lateral_limit_off_bank
    intro i
    exact ⟨(omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c w (gR).out j i),
        (omegaHaarCompletion_pair_comm _ _ _).trans (lane_orth p c w (gR).inlet j i)⟩

theorem source_read_after_route (w : Child (r248Arity (g).arity)) (j : TreeN) (x : V p)
    (hy : B p (mode p g w j) (Y (s o)) = 𝟘) :
    B p (mode p g w j) (ffLateralLimit p gR false (write p c x)) = B p (mode p g w j) x := by
    have hh := ff_lateral_limit_pair p gR false (mode p g w j) (write p c x)
    rw [shift_source_fixed] at hh
    rw [hh]
    have hz : B p (mode p g w j) (R o) = 𝟘 := lane_orth p c w (gR).out j o
    unfold write ffOutletRankReflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,hy,hz,neg_zero,add_zero,mul_zero,neg_zero,add_zero]

theorem other_arm_dark (w : Child (r248Arity (g).arity)) (j : TreeN) (hn : w.idx ≠ c.g.secondOut.idx) :
    B p (mode p g w j) (Y (s o)) = 𝟘 :=
    ff_buffer_arms_orthogonal p (g).node (g).arity w c.g.secondOut (fun e => hn (congrArg Child.idx e)) j (s o)

theorem next_source_core (x : V p) : Radiative.equalCore p c (next p c b x) (G x) := by
    unfold Radiative.equalCore next
    exact ⟨source_read_after_route p c c.l o _ (other_arm_dark p c c.l o c.so),
        source_read_after_route p c c.k o _ (other_arm_dark p c c.k o c.lo),
        source_read_after_route p c (g).out (s o) _ (other_arm_dark p c (g).out (s o) c.g.outOut)⟩

theorem next_pilot (x : V p) : LoadedContact.pilot p c (next p c b x) = LoadedContact.pilot p c x := by
    unfold next LoadedContact.pilot
    rw [source_read_after_route p c c.l (s (s o)) _ (other_arm_dark p c c.l _ c.so)]
    exact Radiative.pilot_orbit p c b x (s o)

theorem next_slot (x : V p) : slot p c.toPorts (next p c b x) = B p (ffLateralIn p hsite o) x := by
    have ho : B p (Y o) (Y (s o)) = 𝟘 :=
        (ff_buffer_arm_gram p (hsite).node (hsite).arity (hsite).out).2 o (s o) (by decide +kernel)
    change B p (mode p g c.g.secondOut o) (ffLateralLimit p gR false (write p c (G x))) = _
    rw [source_read_after_route p c c.g.secondOut o _ ho]
    change slot p c.toPorts (G x) = _
    rw [Radiative.step,right_slot,(Radiative.preserve p c x).2.2]

theorem next_inlet (x : V p) (j : TreeN) :
    B p (ffLateralIn p hsite j) (next p c b x) = B p (ffLateralIn p hsite (s j)) x := by
    change B p (mode p g c.g.secondIn j) (ffLateralLimit p gR false (write p c (G x))) = _
    rw [source_read_after_route p c c.g.secondIn j _ (other_arm_dark p c c.g.secondIn j (Ne.symm c.g.secondSeparate))]
    change B p (ffLateralIn p hsite j) (G x) = _
    rw [Radiative.step,right_inlet,(Radiative.preserve p c x).2.2]

theorem run_pilot (x : V p) (n : TreeN) : LoadedContact.pilot p c (VRun x n) = LoadedContact.pilot p c x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change LoadedContact.pilot p c (VRun x (s n)) = _
        rw [run_succ,next_pilot,ih]

theorem run_inlet (x : V p) (n j : TreeN) : B p (ffLateralIn p hsite j) (VRun x n) = B p (ffLateralIn p hsite (j+n)) x := by
    induction n generalizing j with
    | nil => change B p (ffLateralIn p hsite j) x = B p (ffLateralIn p hsite (j+o)) x; rw [TreeN.add_zero]
    | cons h n ih =>
        cases h
        change B p (ffLateralIn p hsite j) (VRun x (s n)) = B p (ffLateralIn p hsite (j+s n)) x
        rw [run_succ,next_inlet,ih,TreeN.succ_add,TreeN.add_succ]

theorem run_arrival (x : V p) (n : TreeN) : slot p c.toPorts (VRun x n) = LoadedContact.feed p c x n := by
    cases n with
    | nil => rfl
    | cons h n =>
        cases h
        change slot p c.toPorts (VRun x (s n)) = B p (ffLateralIn p hsite n) x
        rw [run_succ,next_slot,run_inlet,TreeN.zero_add]


end CNNA.Radiative.SiblingCapture
