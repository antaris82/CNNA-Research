import Unit15TAngle
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.OmegaCellTreeN
open LocalStar.Rootless.PortBridge CNNA.PaperFNativeSampling
namespace CNNA.PaperEUnit.Transport

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "minus" => omegaHaarCompletion_difference
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "two" => TreeN.two
local notation "X" => r179ComplexScale
local notation "ca" => ffRecordSelfAmplitude apparatus u
local notation "a" => ca*ca*ca
local notation "b" => -ca
local notation "d" => r84C_sqrtR (𝟙 + -weight)

set_option maxHeartbeats 620000
set_option maxRecDepth 8192
variable {p : N} (c : Site) (r : Setup p)

def put (t e l h : C) : Ports p := ⟨head c t,slot r e,slot r l,slot r h⟩

def spin (x : Ports p) : Ports p :=
    put c r (pos (tape p c x.src o)) (rev (cell p r.c x.early r.z))
       (rev (cell p r.c x.late r.z)) (pos (cell p r.c x.lost r.z))

def neg (x : Ports p) : Ports p :=
    ⟨omegaHaarCompletion_neg p x.src,omegaHaarCompletion_neg p x.early,
     omegaHaarCompletion_neg p x.late,omegaHaarCompletion_neg p x.lost⟩

theorem spin_put (t e l h : C) :
    spin c r (put c r t e l h) = put c r (pos t) (rev e) (rev l) (pos h) := by
    dsimp only [spin,put,slot]
    rw [head_read,atom_same,atom_same,atom_same]

theorem spin_skew : skew (spin c r) := by
    intro x y
    dsimp only [pair,spin,put]
    rw [head_pair,head_pair,slot_read,slot_read,slot_read,slot_read,slot_read,slot_read,
        pos_skew,rev_skew,rev_skew (cell _ _ x.late _),pos_skew (cell _ _ x.lost _),
        neg_add,neg_add,neg_add]

theorem head_neg (v : C) : head c (p:=p) (cneg v) = omegaHaarCompletion_neg p (head c v) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm _ y,omegaHaarCompletion_pair_comm _ y,
        omegaHaarCompletion_pair_neg_left,head_pair,head_pair]
    simp only [dot,cneg,neg_mul,neg_add]

theorem slot_neg (v : C) : slot r (cneg v) = omegaHaarCompletion_neg p (slot r v) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm _ y,omegaHaarCompletion_pair_comm _ y,
        omegaHaarCompletion_pair_neg_left,slot_read,slot_read]
    simp only [dot,cneg,neg_mul,neg_add]

theorem spin_square (t e l h : C) : spin c r (spin c r (put c r t e l h)) =
    neg (put c r t e l h) := by
    rw [spin_put,spin_put]
    change put c r (cneg t) (cneg e) (cneg l) (cneg h) = _
    rw [put,head_neg,slot_neg,slot_neg,slot_neg]
    rfl

theorem spin_change (v : C) :
    spin c r (changeBy c r v) = changeBy c r (pos v) := by
    have hc (w : C) : changeBy c r w = put c r (cneg w) (first w) (second w) (rest w) := by
        rw [put,head_neg]
        rfl
    rw [hc,hc,spin_put,(axes v).1,(axes v).2.1,(axes v).2.2]
    rfl

theorem spin_commutes (x : Ports p) :
    spin c r (gate c r x) = gate c r (spin c r x) :=
    commute c r (spin_skew c r) (spin_change c r) x

def hermitian (x y : Ports p) : C := (pair x y,pair (spin c r x) y)

theorem hermitian_invariant (x y : Ports p) :
    hermitian c r (gate c r x) (gate c r y) = hermitian c r x y := by
    rw [hermitian,spin_commutes,isometry,isometry]
    rfl

end CNNA.PaperEUnit.Transport
