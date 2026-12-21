import Phase3_0252.CRbb48f6c0EmissionBalance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation CNNA.EmissionBalance

namespace CNNA.MaterialTest

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion

def singleCollision (initial scattered escaped barrier binding : F) : Prop :=
    initial + -scattered = escaped + barrier + -binding

theorem gap (initial scattered escaped barrier binding : F)
    (h : singleCollision initial scattered escaped barrier binding)
    (hu : 𝟘 < barrier) (hb : binding ≤ 𝟘) :
    escaped < initial + -scattered := by
    have hg : escaped < escaped + barrier := by
        have he := TreeR.add_lt_add_right escaped hu
        rw [zero_add,add_comm barrier] at he
        exact he
    have hn := TreeR.add_le_add_right (-binding) hb
    rw [add_neg_cancel,zero_add] at hn
    have hh := TreeR.add_le_add_left (escaped + barrier) hn
    rw [add_zero] at hh
    rw [h]
    exact TreeR.lt_of_lt_of_le hg hh

theorem inferred (initial scattered escaped barrier binding : F)
    (h : singleCollision initial scattered escaped barrier binding) :
    binding = -initial + (escaped + scattered) + barrier := by
    have he := congrArg (fun t => t + scattered) h
    change initial + -scattered + scattered = escaped + barrier + -binding + scattered at he
    rw [add_assoc,neg_add_cancel,add_zero] at he
    rw [he]
    let i := PE.var o
    let j := PE.var (TreeN.succ o)
    let k := PE.var (TreeN.succ TreeN.one)
    let l := PE.var (TreeN.succ (TreeN.succ TreeN.one))
    exact polyCheck_sound (lookup [escaped,barrier,binding,scattered]) (show polyCheck
        k (-((i+j+ -k)+l)+(i+l)+j) = true from by decide +kernel)

variable (p : N) (c : Ports) (b : TreeN)

theorem conditional_budget (z : V p) (e : emptySlots p c z) (d : Bool)
    (scale escaped barrier binding : F)
    (h : singleCollision (scale * stock p c z)
        (scale * stock p c (applyOrder p c b d z)) escaped barrier binding) :
    scale * slot p c (applyOrder p c b d z) o = escaped + barrier + -binding := by
    let w := applyOrder p c b d z
    have hs : slot p c w o + stock p c w = stock p c z := one_round p c b d z e
    unfold singleCollision at h
    rw [← hs,left_distrib,add_assoc,add_neg_cancel,add_zero] at h
    exact h

theorem unresolved_order (z : V p) (e : emptySlots p c z)
    (scale escaped barrier binding : F) :
    singleCollision (scale * stock p c z) (scale * stock p c (run p c b z))
      escaped barrier binding ↔
    singleCollision (scale * stock p c z) (scale * stock p c (run p (swap c) b z))
      escaped barrier binding := by
    unfold stock
    rw [(forward p c b z e).2,(backward p c b z e).2]

end CNNA.MaterialTest
