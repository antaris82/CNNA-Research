import CriticalReception
import CriticalPast
import CriticalHistory

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge
open CNNA.JointTransport CNNA.CriticalReception
open LocalStar.Rootless.ResponseCone LocalStar.Rootless.MemoryDuration

namespace CNNA.CriticalShift

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "W" => ffDRPProtectedRounds p apparatus u

theorem convected (x : H) (n t : TreeN) :
    intensity p (W x t) (W x t) (t+n) = intensity p x x n := by
    unfold JointTransport.intensity
    rw [old_read,old_read]

theorem survives (x : H) (n t : TreeN) (r : F) :
    (intensity p (W x t) (W x t) (t+s n) = r * intensity p (W x t) (W x t) (t+n)) ↔
    intensity p x x (s n) = r * intensity p x x n := by
    rw [convected,convected]

theorem anchored_lags (k l n t : TreeN) (b d : Bool) (L : Boost) (v : F)
    (x y : NullPair) (h : anchored p (world p k n) b L v x)
    (g : anchored p (world p l (n+t)) d L v y) :
    y.1 + -x.1 = L.u * elapsed v t ∧ y.2 + -x.2 = L.v * elapsed v t := by
    rw [(anchored_iff p k n b L v x).mp h,(anchored_iff p l (n+t) d L v y).mp g]
    unfold boost stamp
    dsimp only
    rw [RegisterDuration.elapsed_add,add_comm (elapsed v n),left_distrib,left_distrib,
        add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero]
    exact ⟨rfl,rfl⟩

theorem two_rates (k l n t : TreeN) (b d : Bool) (L : Boost) (v : F)
    (x y : NullPair) (h : anchored p (world p k n) b L v x)
    (g : anchored p (world p l (n+t)) d L v y)
    (hz : elapsed v t ≠ 𝟘) (f a c : F)
    (ha : a*(y.1 + -x.1) = f*elapsed v t)
    (hc : c*(y.2 + -x.2) = f*elapsed v t) :
    a = L.v*f ∧ c = L.u*f ∧ a*c = f*f := by
    obtain ⟨h1,h2⟩ := anchored_lags p k l n t b d L v x y h g
    rw [h1,← mul_assoc,mul_comm _ (elapsed v t),mul_comm f] at ha
    rw [h2,← mul_assoc,mul_comm _ (elapsed v t),mul_comm f] at hc
    have hu := TreeR.mul_left_cancel_of_ne hz ha
    have hv := TreeR.mul_left_cancel_of_ne hz hc
    have e : a = L.v*f := by
        rw [← hu,mul_left_comm, mul_comm L.v,L.unit,mul_one]
    have r : c = L.u*f := by
        rw [← hv,mul_left_comm,L.unit,mul_one]
    refine ⟨e,r,?_⟩
    rw [e,r,← mul_assoc,mul_comm (L.v*f),← mul_assoc,L.unit,one_mul]

theorem same_ratio (L : Boost) (f g T S : F) :
    (L.v*f)*(L.u*S) = (L.u*g)*(L.v*T) ↔ f*S = g*T := by
    rw [← mul_assoc,mul_comm (L.v*f),← mul_assoc,L.unit,one_mul,
        ← mul_assoc (L.u*g) L.v T,mul_comm (L.u*g),← mul_assoc,mul_comm L.v L.u,L.unit,one_mul]

end CNNA.CriticalShift
