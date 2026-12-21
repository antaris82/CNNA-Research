import Phase3_0251.CR270e0dabSwitchArea
import ConsolidatedRun2.B04MarkedHolonomy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation

namespace CNNA.EndpointTransport

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "μ" => r173RotationMul
local notation "ι" => r173RotationInv
local notation "e" => r173RotationOne
local notation "ρ" => r173RotationNorm
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem norm_factor (v : C) : μ v (ι v) = (ρ v,𝟘) := by
    apply Prod.ext
    · change v.1*v.1 + -(v.2*(-v.2)) = v.1*v.1+v.2*v.2
      rw [mul_neg,neg_neg]
    · change v.2*v.1 + v.1*(-v.2) = 𝟘
      rw [mul_neg,mul_comm v.2 v.1,add_neg_cancel]

theorem real_left (x : F) (z : C) : μ (x,𝟘) z = (x*z.1,x*z.2) := by
    simp only [r173RotationMul,zero_mul,neg_zero,add_zero,zero_add]

theorem left_unit (z : C) : μ e z = z := by
    rw [r173Rotation_mul_comm,r173Rotation_mul_one]

theorem cancel_at (v : C) (hv : 𝟘 < ρ v) (q r : C) (h : μ q v = μ r v) : q = r := by
    have hh := congrArg (fun w => μ w (ι v)) h
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc,norm_factor,
        r173Rotation_mul_comm q,r173Rotation_mul_comm r,real_left,real_left] at hh
    exact Prod.ext (TreeR.mul_left_cancel_of_apart (Or.inr hv) (congrArg Prod.fst hh))
        (TreeR.mul_left_cancel_of_apart (Or.inr hv) (congrArg Prod.snd hh))

def walk (step : TreeN → C) : TreeN → C
    | [] => e
    | _ :: n => μ (step n) (walk step n)

theorem endpoints (step dir : TreeN → C)
    (h : ∀ i, μ (step i) (dir i) = dir (s i)) (n : TreeN) :
    μ (walk step n) (dir o) = dir n := by
    induction n with
    | nil => exact left_unit _
    | cons hd n ih =>
      cases hd
      change μ (μ (step n) (walk step n)) (dir o) = dir (s n)
      rw [r173Rotation_mul_assoc,ih,h]

theorem closed_iff (step dir : TreeN → C)
    (h : ∀ i, μ (step i) (dir i) = dir (s i)) (hv : 𝟘 < ρ (dir o)) (n : TreeN) :
    dir n = dir o ↔ walk step n = e := by
    constructor
    · intro he
      exact cancel_at _ hv _ _ ((endpoints step dir h n).trans (he.trans (left_unit _).symm))
    · intro he
      rw [← endpoints step dir h n,he,left_unit]

theorem no_closed_loop_realization (p v : N) (k : TreeN) (M : r173Marking k)
    (step dir : TreeN → C) (n : TreeN)
    (h : ∀ i, μ (step i) (dir i) = dir (s i)) (hv : 𝟘 < ρ (dir o)) (hc : dir n = dir o) :
    ∃ H, r173Holonomy p v k M H ∧
      ∀ encode : C → V p, encode e = r173MarkingA p v k M →
        encode (walk step n) ≠ H (r173MarkingA p v k M) := by
    obtain ⟨H,hH,hm⟩ := run2B04_every_marking_has_moving_holonomy p v k M
    refine ⟨H,hH,?_⟩
    intro encode hbase
    rw [(closed_iff step dir h hv n).mp hc,hbase]
    exact Ne.symm hm

end CNNA.EndpointTransport
