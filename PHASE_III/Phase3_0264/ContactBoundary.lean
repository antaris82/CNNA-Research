import Phase3_0264.DelayedPulse
import Phase3_0264.ReturnLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
open CNNA.SixArm (Site)

namespace CNNA.LoadedContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "M" => r173RotationMul

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "W" => ffLateralIn p c.g.second
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "X" => pulse p c
local notation "R" => loaded p c
local notation "H" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "K" => activeEnergy p c.toPorts
local notation "Q" => fresh p c.toPorts

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem round_fixes (r u : F) : T (R r u) = R r u := by
    have hb (x : V p) : T (back p c b x) = x := by
        have hl (z : V p) : ffLateralLimit p c.g.first true (ffLateralLimit p c.g.first false z) = z :=
            ff_lateral_limit_inverse p c.g.first false z
        unfold back round PaperFO6Concurrent.run
        rw [hl,cl104_step_inv p c.g.first c.k c.ko,cl104_step_inv p c.g.second c.k c.lo]
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_comm p x,omegaHaarCompletion_pair_comm p x,
        ← hb x,round_pair]
    unfold loaded
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,stationary,stationary]

theorem fixed_ready (r u : F) (n : TreeN) : O (R r u) n = R r u := by
    have hi : I (R r u) = 𝟘 := by
        rw [← pulse_zero p c r u o]
        exact (initialized p c r u 𝟘 o).2.2
    induction n with
    | nil => rfl
    | cons j n ih =>
        cases j
        change step p c b (O (R r u) n) = _
        rw [ih,step,contact,control,hi,mul_zero,turn_zero,r174AmbientRotation_one,round_fixes]

theorem pairing_drop (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) (hn : TreeN.PathLE (s (s d)) n) :
    B p (R r u) (X r u t d) = r*r + u*u ∧
    B p (O (R r u) n) (O (X r u t d) n) = u*u := by
    constructor
    · have h := input_pair p c r u 𝟘 t d
      rwa [pulse_zero,zero_mul,add_zero] at h
    · have ha : B p (L o) (O (X r u t d) n) = 𝟘 :=
          congrArg Prod.fst (switch p c b r u t ht d n hn).2
      have hu : B p (L (s (s o))) (O (X r u t d) n) = u :=
          (pilot_orbit p c b _ n).trans (initialized p c r u t d).2.1
      rw [fixed_ready,loaded,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
          omegaHaarCompletion_pair_scale_left,ha,hu,mul_zero,zero_add]

theorem not_isometric (r u t : F) (hr : 𝟘 < r*r) (ht : u*t = 𝟙) (d n : TreeN)
    (hn : TreeN.PathLE (s (s d)) n) :
    B p (O (R r u) n) (O (X r u t d) n) < B p (R r u) (X r u t d) := by
    obtain ⟨h₁,h₂⟩ := pairing_drop p c b r u t ht d n hn
    rw [h₁,h₂]
    have he := TreeR.add_lt_add_right (u*u) hr
    rwa [zero_add] at he

theorem inlet_same (x : V p) (n : TreeN) : I (O x n) = I (U n x) := by
    cases n with
    | nil => rfl
    | cons i n =>
        cases i
        change I (O x (s n)) = I (U (s n) x)
        rw [arrival,TailLedger.slot_read]
        rfl

theorem contact_reads (x : V p) :
    H (contact p c x) = H x ∧ Y (contact p c x) = Y x ∧ I (contact p c x) = I x := by
    have hk (j : TreeN) : B p (cl104U p c.g.first c.k) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.l
            (fun e => c.sep (congrArg Child.idx e)) o j
    have hy (j : TreeN) : B p (ffLateralOut p c.g.first (s o)) (L j) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.l
            (fun e => c.fo (congrArg Child.idx e.symm)) (s o) j
    exact ⟨untouched p c _ x (hk _) (hk _) _ (turn_unit _),
        untouched p c _ x (hy _) (hy _) _ (turn_unit _),
        untouched p c _ x (slot_orth p c _) (slot_orth p c _) _ (turn_unit _)⟩

theorem return_reads (x : V p) (n : TreeN) :
    H (O x n) = H (U n x) ∧ Y (O x n) = Y (U n x) ∧ Q (O x n) = Q (U n x) := by
    induction n with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons j n ih =>
        cases j
        change H (T (contact p c (O x n))) = H (T (U n x)) ∧
            Y (T (contact p c (O x n))) = Y (T (U n x)) ∧ Q (T (contact p c (O x n))) = Q (T (U n x))
        obtain ⟨h₁,h₂,h₃⟩ := contact_reads p c (O x n)
        obtain ⟨y₁,q₁,k₁⟩ := round_reads p c.toPorts b (contact p c (O x n))
        obtain ⟨y₂,q₂,k₂⟩ := round_reads p c.toPorts b (U n x)
        rw [k₁,k₂,y₁,y₂,q₁,q₂]
        simp only [drive,h₁,h₂,h₃,ih.1,ih.2.1,inlet_same,true_and]

theorem simultaneous_decay (x : V p) : ConvergesTo (fun n => K (O x n)) 𝟘 := by
    have he : (fun n => K (O x n)) = fun n => K (U n x) := by
        funext n
        rw [activeEnergy,activeEnergy,(return_reads p c b x n).1,(return_reads p c b x n).2.1]
    rw [he]
    exact FullReturn.full_decay p c.toPorts b x

theorem second_contact (x : V p) (n : TreeN) (r : F)
    (hr : meter p c (O x n) = (𝟘,r)) (ha : pilot p c x * feed p c x n = 𝟙) :
    meter p c (O x (s n)) = (-r,𝟘) := by
    rw [history,hr,ha,turn_one]
    change (𝟘*𝟘 + -(𝟙*r),𝟙*𝟘+𝟘*r) = _
    rw [zero_mul,one_mul,one_mul,zero_mul,zero_add,zero_add]

end CNNA.LoadedContact
