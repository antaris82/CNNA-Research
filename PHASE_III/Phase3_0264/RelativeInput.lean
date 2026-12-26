import Phase3_0264.LiveLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (loaded)
open CNNA.RetentionFeedback (rem rem_other)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "E" => omegaHaarCompletion_energy
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)

local notation "R" => loaded p c
local notation "D" => TailLedger.incoming p c.toPorts b
local notation "H" => bank p c.toPorts
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "Y" => record p c.toPorts
local notation "W" => ffLateralIn p c.g.second
local notation "U" => UnaryPath.iterate (round p c.toPorts b)

theorem load_reads (r u : F) :
    I (R r u) = 𝟘 ∧ H (R r u) = 𝟘 ∧ Y (R r u) = 𝟘 ∧
        ∀ j, B p (W j) (R r u) = 𝟘 := by
    have h := (at_slot p c r u 𝟘).2.2
    rwa [arrived,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at h

theorem relative_initial (r u : F) (v : V p) :
    X (A p (R r u) v) = X v ∧ H (A p (R r u) v) = H v := by
    obtain ⟨_,hb,hy,_⟩ := load_reads p c r u
    unfold activeEnergy
    unfold bank at hb ⊢
    unfold record at hy ⊢
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hb,hy,zero_add,zero_add]
    exact ⟨rfl,rfl⟩

def inputMode : TreeN → V p
    | [] => ffLateralOut p c.g.second o
    | _ :: j => W j

local notation "M" => inputMode p c

theorem mode_value (v : V p) (j : TreeN) : I (U j v) = B p (M j) v := by
    cases j with
    | nil => rfl
    | cons h j =>
        cases h
        exact TailLedger.slot_read p c.toPorts b v j

theorem mode_unit (i : TreeN) : B p (M i) (M i) = 𝟙 := by
    cases i with
    | nil => exact cl104_gVV p c.g.second o
    | cons _ j => exact cl104_gWW p c.g.second j

theorem mode_orth (i j : TreeN) (h : i <ₚ j) : B p (M i) (M j) = 𝟘 := by
    cases j with
    | nil => exact (TreeN.not_lt_zero _ h).elim
    | cons d j =>
        cases d
        cases i with
        | nil => exact cl104_gVW p c.g.second o j
        | cons e i =>
            cases e
            exact cl104_gWWne p c.g.second i j (fun he => TreeN.ne_of_lt h (congrArg TreeN.succ he))

theorem input_succ (v : V p) (n : TreeN) :
    D v (s n) = D v n + B p (M n) v * B p (M n) v := by
    change D v n + I (U n v)*I (U n v) = _
    rw [mode_value]

theorem input_congr (v w : V p) (n : TreeN)
    (h : ∀ j, j <ₚ n → B p (M j) v = B p (M j) w) : D v n = D w n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change D v (s n) = D w (s n)
        rw [input_succ,input_succ,h n (TreeN.lt_succ_self _),
            ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n)))]

theorem relative_input (r u : F) (v : V p) (n : TreeN) :
    D (A p (R r u) v) n = D v n := by
    apply input_congr
    intro j _
    have hz : B p (M j) (R r u) = 𝟘 := by
        cases j with
        | nil => exact (load_reads p c r u).1
        | cons _ j => exact (load_reads p c r u).2.2.2 j
    rw [omegaHaarCompletion_pair_add_right,hz,zero_add]

theorem active_rem (v : V p) (n : TreeN) : X (rem p (M n) v) = X v := by
    have hb : B p (cl104U p c.g.first c.k) (M n) = 𝟘 := by
        cases n with
        | nil => exact cl104_gUV p c.g.second c.k c.lo o
        | cons _ n => exact cl104_gUW p c.g.second c.k c.li n
    have hy : B p (ffLateralOut p c.g.first (s o)) (M n) = 𝟘 := by
        cases n with
        | nil =>
            exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out
                c.g.secondOut (fun e => c.g.outOut (congrArg Child.idx e)) (s o) o
        | cons _ n =>
            exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out
                c.g.secondIn (fun e => c.g.outIn (congrArg Child.idx e)) (s o) n
    unfold activeEnergy bank record
    rw [rem_other p (M n) _ v hb,rem_other p (M n) _ v hy]

theorem joint_input_bound (v : V p) (n : TreeN) :
    X v + D v n ≤ E p v := by
    induction n generalizing v with
    | nil =>
        change X v + 𝟘 ≤ E p v
        rw [add_zero]
        exact FullReturn.active_bound p c.toPorts v
    | cons d n ih =>
        cases d
        have hi := ih (rem p (M n) v)
        have hd : D (rem p (M n) v) n = D v n :=
            input_congr p c b _ v n (fun j hj => rem_other p _ _ _ (mode_orth p c j n hj))
        rw [active_rem,hd] at hi
        have he := RetentionFeedback.ledger p (M n) v (mode_unit p c n)
        rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at he
        have h := TreeR.add_le_add_right (B p (M n) v * B p (M n) v) hi
        rw [add_comm (E p (rem p (M n) v)),he,add_assoc] at h
        change X v + D v (s n) ≤ E p v
        rw [input_succ]
        exact h

theorem relative_input_bound (v : V p) (n : TreeN) : D v n ≤ E p v := by
    have h := TreeR.add_le_add_right (D v n) (active_nonnegative p c.toPorts v)
    rw [zero_add] at h
    exact TreeR.le_trans h (joint_input_bound p c b v n)

end CNNA.Radiative
