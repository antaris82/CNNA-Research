import Phase3_0266.Res17Reference

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.Echo

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 75000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "h" => c.g.second
local notation "W" => ffLateralIn p h
local notation "Y" => ffLateralOut p h
local notation "I" => slot p c.toPorts
local notation "G" => step p c b
local notation "O" => orbit p c b

open CNNA.LoadedContact (pulse initialized round_fixes)

def remote (r u t w : F) (d : TreeN) :=
    A p (S p w (W (s d))) (pulse p c r u t d)

theorem remote_quiet (r u t w : F) (d : TreeN) :
    I (remote p c r u t w d) = 𝟘 := by
    have hh := (initialized p c r u t d).2.2
    unfold slot at hh
    rw [remote,slot,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gVW,hh,mul_zero,add_zero]

theorem advance (r u t w : F) (d : TreeN) :
    G (remote p c r u t w (s d)) = remote p c r u t w d := by
    rw [quiet p c b _ (remote_quiet p c _ _ _ _ _),remote,round_add,round_scale,
        TailCoherence.inlet_step,cl104_step_ws p h c.k c.li,pulse,round_add,round_fixes,
        round_scale,TailCoherence.inlet_step,cl104_step_ws p h c.k c.li]
    rfl

theorem deliver (r u t w : F) :
    G (remote p c r u t w o) = input p c r u t w := by
    rw [quiet p c b _ (remote_quiet p c _ _ _ _ _),remote,round_add,round_scale,
        TailCoherence.inlet_step,cl104_step_ws p h c.k c.li,pulse,round_add,round_fixes,
        round_scale,TailCoherence.inlet_step,cl104_step_w0 p h c.k c.li]
    rfl

theorem append (x : V p) (m n : TreeN) : O x (m+n) = O (O x m) n := by
    induction n with
    | nil =>
        change O x (m+o) = O x m
        rw [TreeN.add_zero]
    | cons j n ih =>
        cases j
        change O x (m+s n) = O (O x m) (s n)
        rw [TreeN.add_succ,orbit_succ,ih,orbit_succ]

theorem near (r u t w : F) (n d : TreeN) :
    O (remote p c r u t w (n+d)) n = remote p c r u t w d := by
    induction n with
    | nil =>
        change remote p c r u t w (o+d) = _
        rw [TreeN.zero_add]
    | cons j n ih =>
        cases j
        change O (remote p c r u t w (s n+d)) (s n) = _
        rw [TreeN.succ_add,← TreeN.one_add n,append]
        change O (G (remote p c r u t w (s (n+d)))) n = _
        rw [advance]
        exact ih

theorem delayed (r u t w : F) (d n : TreeN) :
    O (remote p c r u t w d) (s d+n) = O (input p c r u t w) n := by
    have hh := near p c b r u t w d o
    rw [TreeN.add_zero] at hh
    rw [append,orbit_succ,hh,deliver]

theorem stored_contrast (r u t : F) (d j : TreeN) (ht : u*t = 𝟙) (hr : r ≠ 𝟘) :
    let read := fun w =>
        B p (Y (s j)) (O (remote p c r u t w d) (s d+(s (s o)+j)))
    read (-t)*read (-t) ≠ read t*read t := by
    dsimp only
    rw [delayed,delayed]
    exact distinguish p c b r u t ht hr j

end CNNA.Radiative.Echo
