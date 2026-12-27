import CriticalBoundary
import Rootless_Global.G103InfiniteBranchMean
import Rootless_Global.G18SiblingUniqueness
import Rootless_Global.G253SelectedArityHarmonicRoot

open CSR CRing TField TOField LocalStar LocalStar.Rootless ListOps
open CNNA.CriticalSplit CNNA.CriticalBoundary

namespace CNNA.CriticalFree

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
variable (v : N) (b : TreeN)
local notation "L" => omegaSelectedChildArity b

def pin (c : TreeN) (x : QStar) (p : N) := pt c (omegaIncoming o p) * x

def free (g : N → QStar) := omegaSiblingMeanPotential v L g

theorem response (g : N → QStar) :
    OmegaFiniteFreeResponse (omegaSiblingTerminals v L) g (free v b g)
        (omegaSiblingMeanEnergy v L g) := omegaSelectedChildRoot_global_free_response v b g

theorem expressed (g U : N → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse (omegaSiblingTerminals v L) g U E) :
    U v = rho b * sumL L (fun c => g (omegaStep o v c)) := by
    rw [omegaFiniteFreeResponse_finiteSiblings_center_unique v L
        (omegaSelectedChildArity_nodup b) (omegaSelectedChildArity_nonempty b) g U E h,
        omegaSiblingMean,omegaFiniteMean,omegaSelectedChildArity_count]
    rfl

theorem one_pin (c : TreeN) (hc : InL c L) (x : QStar)
    (U : N → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse (omegaSiblingTerminals v L) (pin c x) U E) :
    U v = rho b * x := by
    have e : sumL L (fun i => pin c x (omegaStep o v i)) = sumL L (fun i => pt c i * x) := by
        apply sumL_congr
        intro i _
        rw [pin,omegaIncoming_step]
    rw [expressed v b _ U E h,e,sumL_pt_mem (omegaSelectedChildArity_nodup b) hc (fun _ => x)]

theorem forced (c : TreeN) (hc : InL c L) :
    let r := free v b (pin c 𝟙) v
    ∀ x y : Word (Child (s b)), FinSum.sumC (s b)
        (fun i => matrix b r (i::x) (i::y)) = matrix b r x y := by
    apply (compatible_iff b _).mpr
    rw [one_pin v b c hc 𝟙 _ _ (response v b _),mul_one]

theorem signed (g U : N → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse (omegaSiblingTerminals v L) g U E)
    (c d : TreeN) (hc : InL c L) (hd : InL d L) :
    omegaOutFlux o v U c = omegaOutFlux o v U d ↔
        g (omegaStep o v c) = g (omegaStep o v d) := by
    rw [(omegaFiniteFreeResponse_finiteSiblings_unique v L
        (omegaSelectedChildArity_nodup b) (omegaSelectedChildArity_nonempty b) g U E h).1,
        omegaSiblingMeanPotential_flux_in _ _ (omegaSelectedChildArity_nodup b) _ c hc,
        omegaSiblingMeanPotential_flux_in _ _ (omegaSelectedChildArity_nodup b) _ d hd]
    constructor
    · intro he
      have hh := congrArg (fun y : QStar => -y) (CRing.add_left_cancel he)
      change -(-_) = -(-_) at hh
      rw [neg_neg,neg_neg] at hh
      exact hh
    · intro he
      rw [he]

theorem fixed_world (U : N → QStar) (E : QStar) (h : omegaEnergyBound o U E)
    (V : N → QStar) (M : QStar)
    (hV : OmegaFiniteFreeResponse (omegaSiblingTerminals v L) U V M) :
    (U v + -V v) * (U v + -V v) ≤ rho b * E := by
    have hm := omegaSiblingMeanDrop_normalizedEnergyBound v L
        (omegaSelectedChildArity_nonempty b) (omegaSelectedChildArity_nodup b) U E h
    rw [omegaSelectedChildArity_count] at hm
    rw [omegaFiniteFreeResponse_finiteSiblings_center_unique v L
        (omegaSelectedChildArity_nodup b) (omegaSelectedChildArity_nonempty b) U V M hV]
    exact hm

theorem recover (U : N → QStar) (E : QStar) (h : omegaEnergyBound o U E)
    (e : QStar) (he : 𝟘 < e) :
    ∃ k : TreeN, ∀ n : TreeN, (natCast k : QStar) ≤ natCast (s n) →
      ∀ p : N, (U p + -free p n U p) * (U p + -free p n U p) < e := by
    let k := s (archBound (inv e * E))
    have hk : inv e * E < natCast k := by
        apply lt_of_le_of_lt (le_archBound _)
        change natCast _ < 𝟙 + natCast _
        rw [add_comm]
        exact lt_add_of_pos_right zero_lt_one
    refine ⟨k,?_⟩
    intro n hn p
    have hs := mul_lt_mul_of_pos_left he (lt_of_lt_of_le hk hn)
    rw [← mul_assoc,LocalStar.mul_inv_self (LocalStar.ne_zero_of_pos he),one_mul] at hs
    have hh := mul_lt_mul_of_pos_left (positive n) hs
    rw [mul_left_comm (rho n),mul_comm (rho n) (natCast (s n)),show natCast (s n) * rho n = 𝟙 from critical n,mul_one] at hh
    exact lt_of_le_of_lt (fixed_world p n U E h _ _ (response p n U)) hh

end CNNA.CriticalFree
