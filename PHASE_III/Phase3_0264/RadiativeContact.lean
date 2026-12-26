import Phase3_0264.ContactBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_zero turn_unit)
open CNNA.SixArm (Site)

open CNNA.LoadedContact (pilot feed stationary back apart same slot_orth inlet_orth)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul

variable (p : N) (c : Site) (b : TreeN)

local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p h
local notation "T" => round p c.toPorts b
local notation "I" => slot p c.toPorts
local notation "K" => cl104U p g c.k
local notation "H" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "R" => r174AmbientRotation p (L o) K

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

theorem bank_orth (j : TreeN) : B p K (L j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.l
        (fun e => c.sep (congrArg Child.idx e)) o j

theorem spare (j : TreeN) : B p (L j) K = 𝟘 :=
    (omegaHaarCompletion_pair_comm p _ _).trans (bank_orth p c j)

theorem frame : r170OrthonormalFrame p (L o) K :=
    ⟨same p c o,cl104_gUU p g c.k,bank_orth p c o⟩

def contact (x : V p) := R (turn (LoadedContact.control p c x)) x
def step (x : V p) := T (contact p c x)
def orbit (x : V p) (n : TreeN) := UnaryPath.iterate (step p c b) n x

theorem untouched (v x : V p) (ha : B p v (L o) = 𝟘) (hb : B p v K = 𝟘)
        (z : C) (hz : r173RotationUnit z) : B p v (R z x) = B p v x := by
    have he := r174AmbientRotation_pair p _ _ v x (frame p c) z hz
    rwa [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z ha hb] at he

theorem control_fixed (x : V p) (z : C) (hz : r173RotationUnit z) :
        LoadedContact.control p c (R z x) = LoadedContact.control p c x := by
    unfold LoadedContact.control pilot slot
    rw [untouched p c _ x (apart p c (by decide +kernel)) (spare p c _) z hz,
        untouched p c _ x (slot_orth p c _) (cl104_gVU p h c.k c.lo _) z hz]

def undoContact (x : V p) := R (r173RotationInv (turn (LoadedContact.control p c x))) x

theorem contact_inverse (x : V p) :
    undoContact p c (contact p c x) = x ∧ contact p c (undoContact p c x) = x := by
    unfold undoContact contact
    constructor
    · rw [control_fixed p c x _ (turn_unit _),r174AmbientRotation_inverse p _ _ _ (frame p c) _ (turn_unit _)]
    · rw [control_fixed p c x _ (r173Rotation_inv_unit _ (turn_unit _)),
          r174AmbientRotation_comp p _ _ _ (frame p c),r173Rotation_mul_inv _ (turn_unit _),
          r174AmbientRotation_one]

def retreat (x : V p) := undoContact p c (back p c b x)

theorem reversible (x : V p) :
    retreat p c b (step p c b x) = x ∧ step p c b (retreat p c b x) = x := by
    have h₁ (y : V p) : back p c b (T y) = y := by
        unfold back round PaperFO6Concurrent.run
        rw [cl104_inv_step p h c.k c.lo,cl104_inv_step p g c.k c.ko]
        exact ff_lateral_limit_inverse p g true y
    have h₂ (y : V p) : T (back p c b y) = y := by
        have hl (z : V p) : ffLateralLimit p g true (ffLateralLimit p g false z) = z :=
            ff_lateral_limit_inverse p g false z
        unfold back round PaperFO6Concurrent.run
        rw [hl,cl104_step_inv p g c.k c.ko,cl104_step_inv p h c.k c.lo]
    unfold retreat step
    constructor
    · rw [h₁,(contact_inverse p c x).1]
    · rw [(contact_inverse p c _).2,h₂]

theorem energy (x : V p) : E p (step p c b x) = E p x := by
    unfold step contact
    rw [← omegaHaarCompletion_pair_self,round_pair,
        r174AmbientRotation_pair p _ _ _ _ (frame p c) _ (turn_unit _),omegaHaarCompletion_pair_self]

theorem orbit_succ (x : V p) (n : TreeN) :
    orbit p c b x (s n) = step p c b (orbit p c b x n) := rfl

theorem orbit_energy (x : V p) (n : TreeN) : E p (orbit p c b x n) = E p x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        change E p (orbit p c b x (s n)) = _
        rw [orbit_succ,energy,ih]

theorem quiet (x : V p) (hs : I x = 𝟘) : step p c b x = T x := by
    rw [step,contact,LoadedContact.control,hs,mul_zero,turn_zero,r174AmbientRotation_one]

theorem read (x : V p) :
    (B p (L o) (contact p c x), H (contact p c x)) =
        M (turn (LoadedContact.control p c x)) (B p (L o) x, H x) := by
    change (B p (L o) (contact p c x), B p K (contact p c x)) =
        M (turn (LoadedContact.control p c x)) (B p (L o) x, B p K x)
    rw [omegaHaarCompletion_pair_comm p (L o),omegaHaarCompletion_pair_comm p K,
        omegaHaarCompletion_pair_comm p (L o) x,omegaHaarCompletion_pair_comm p K x]
    exact r174AmbientRotation_coord p _ _ _ (frame p c) _

theorem preserve (x : V p) :
    Y (contact p c x) = Y x ∧ I (contact p c x) = I x ∧
        ∀ j, B p (W j) (contact p c x) = B p (W j) x := by
    have hy : B p (ffLateralOut p g (s o)) (L o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.l
            (fun e => c.fo (congrArg Child.idx e.symm)) (s o) o
    exact ⟨untouched p c _ x hy (cl104_gVU p g c.k c.ko _) _ (turn_unit _),
        untouched p c _ x (slot_orth p c _) (cl104_gVU p h c.k c.lo _) _ (turn_unit _),
        fun j => untouched p c _ x (inlet_orth p c j _) (cl104_gWU p h c.k c.li j) _ (turn_unit _)⟩

theorem pilot_orbit (x : V p) (n : TreeN) : pilot p c (orbit p c b x n) = pilot p c x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        change pilot p c (orbit p c b x (s n)) = _
        rw [orbit_succ,← ih]
        unfold pilot step contact
        rw [stationary,untouched p c _ _ (apart p c (by decide +kernel))
            (spare p c _) _ (turn_unit _)]

theorem inlet_orbit (x : V p) (n j : TreeN) :
    B p (W j) (orbit p c b x n) = B p (W (j+n)) x := by
    induction n generalizing j with
    | nil =>
        change B p (W j) x = B p (W (j+o)) x
        rw [TreeN.add_zero]
    | cons i n ih =>
        cases i
        change B p (W j) (orbit p c b x (s n)) = B p (W (j+s n)) x
        rw [orbit_succ,step,right_inlet,(preserve p c _).2.2,
            ih,TreeN.succ_add,TreeN.add_succ]

theorem arrival (x : V p) (n : TreeN) : I (orbit p c b x n) = feed p c x n := by
    cases n with
    | nil => rfl
    | cons i n =>
        cases i
        change I (step p c b (orbit p c b x n)) = B p (W n) x
        rw [step,right_slot,(preserve p c _).2.2,inlet_orbit,TreeN.zero_add]

end CNNA.Radiative
