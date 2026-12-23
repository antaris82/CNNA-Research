import Unit15TComplex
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

def active (x : Ports p) : Prop :=
    ∃ t e l h, x = put c r t e l h

theorem pair_neg (x y : Ports p) : pair (neg x) y = -pair x y := by
    dsimp only [pair,neg]
    simp only [omegaHaarCompletion_pair_neg_left,neg_add]

theorem neg_iff (x y : Ports p) (e : neg x = neg y) : x = y := by
    apply separate
    intro w
    have h := congrArg (fun z => pair z w) e
    rw [pair_neg,pair_neg] at h
    have hh := congrArg Neg.neg h
    rw [neg_neg,neg_neg,pair_comm,pair_comm y] at hh
    exact hh

theorem gate_neg (x : Ports p) : gate c r (neg x) = neg (gate c r x) := by
    apply separate
    intro w
    rw [← adjoint,pair_comm,pair_comm w,pair_neg,pair_neg,adjoint]

theorem criterion (x : Ports p) :
    active c r x ↔ spin c r (spin c r x) = neg x := by
    constructor
    · rintro ⟨t,e,l,h,rfl⟩
      exact spin_square c r t e l h
    intro he
    unfold spin at he
    change spin c r (put c r _ _ _ _) = neg x at he
    rw [spin_put] at he
    have h := congrArg neg he
    have hn (y : Ports p) : neg (neg y) = y := by
        apply separate
        intro w
        rw [pair_comm,pair_neg,pair_neg,neg_neg,pair_comm]
    rw [hn] at h
    refine ⟨cneg (pos (pos (tape p c x.src o))),cneg (rev (rev (cell p r.c x.early r.z))),
      cneg (rev (rev (cell p r.c x.late r.z))),cneg (pos (pos (cell p r.c x.lost r.z))),
      h.symm.trans ?_⟩
    dsimp only [neg,put]
    rw [← head_neg,← slot_neg,← slot_neg,← slot_neg]

theorem active_add {x y : Ports p} (h : active c r x) (k : active c r y) :
    active c r (plus x y) := by
    rw [criterion,skew_add (spin_skew c r),skew_add (spin_skew c r),
        (criterion c r x).mp h,(criterion c r y).mp k]
    apply separate
    intro w
    rw [pair_comm,pair_comm w,pair_plus,pair_neg,pair_neg,pair_neg,pair_plus,neg_add]

theorem active_scale {x : Ports p} (h : active c r x) (z : F) :
    active c r (scale x z) := by
    rw [criterion,skew_scale (spin_skew c r),skew_scale (spin_skew c r),(criterion c r x).mp h]
    apply separate
    intro w
    rw [pair_comm,pair_comm w,pair_scale,pair_neg,pair_neg,pair_scale,mul_neg]

theorem closed (x : Ports p) : active c r (gate c r x) ↔ active c r x := by
    rw [criterion,criterion,spin_commutes,spin_commutes,← gate_neg]
    constructor
    · intro he
      have hh := congrArg (gate c r) he
      rwa [inverse,inverse] at hh
    exact congrArg (gate c r)

theorem spin_internal {x : Ports p} (h : active c r x) : active c r (spin c r x) := by
    obtain ⟨t,e,l,h',rfl⟩ := h
    exact ⟨_,_,_,_,spin_put c r t e l h'⟩

theorem quarter_metric {x : Ports p} (h : active c r x) (y : Ports p) :
    pair (spin c r x) (spin c r y) = pair x y := by
    rw [pair_comm,spin_skew,(criterion c r x).mp h,pair_neg,neg_neg]

theorem complex_unitary {x y : Ports p} (h : active c r x) (k : active c r y) :
    active c r (gate c r x) ∧ active c r (gate c r y) ∧
    gate c r (spin c r x) = spin c r (gate c r x) ∧
    gate c r (gate c r x) = x ∧
    hermitian c r (gate c r x) (gate c r y) = hermitian c r x y :=
    ⟨(closed c r x).mpr h,(closed c r y).mpr k,(spin_commutes c r x).symm,
      inverse c r x,hermitian_invariant c r x y⟩

end CNNA.PaperEUnit.Transport
