import Phase3_0271.LagPulses
import Phase3_0271.LagWindows

/-!
Mask identities for the actual two-channel protocol.  The bounds on each binary
increment force adjacent cuts to be disjoint.  This is used together with the
spacing of nonadjacent cuts derived from the port, which is not a consequence of
binary increments alone.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge

namespace CNNA.PaperELagCoding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "num" => (TreeR.natR : TreeN → F)
local notation "A" => (fun k => num (pulse weight k))
local notation "B" => (fun k => num (pulse counterWeight k))

def high (k : TreeN) := bit (cut k)
def low (k : TreeN) := bit (dip k)

private theorem separate {p q : Bool} (h : bit p + bit q ≤ (𝟙 : F)) :
    bit p * bit q = 𝟘 := by
  cases p
  · exact zero_mul _
  cases q
  · exact mul_zero _
  have hx := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
  rw [zero_add] at hx
  exact False.elim (TreeR.not_lt_of_le h hx)

structure PairBlock (k : TreeN) : Prop where
  left : A k = low k + high (s k)
  right : B (s k) = high (s k) + low (s (s k))
  lh : low k * high (s k) = 𝟘
  hl : high (s k) * low (s (s k)) = 𝟘

theorem pair_block (n : TreeN) : PairBlock (n+n) := by
  refine ⟨even_pulse n,odd_pulse n,separate ?_,separate ?_⟩
  · rw [← even_pulse n]
    change num (pulse weight (n+n)) ≤ 𝟙
    rcases pulse_pair apparatus.out (n+n) with h|h
    · rw [h.1,TreeR.natR_one]
      exact TreeR.le_refl _
    · rw [h.1,show num o = 𝟘 from rfl]
      exact TreeR.le_of_lt TreeR.zero_lt_one
  · rw [← odd_pulse n]
    change num (pulse counterWeight (s (n+n))) ≤ 𝟙
    rcases pulse_pair apparatus.out (s (n+n)) with h|h
    · rw [h.2,show num o = 𝟘 from rfl]
      exact TreeR.le_of_lt TreeR.zero_lt_one
    · rw [h.2,TreeR.natR_one]
      exact TreeR.le_refl _

private theorem high_sep (i : TreeN) : high i * high (s (s i)) = 𝟘 := by
  rw [high,high]
  cases h : cut i with
  | false => exact zero_mul _
  | true => rw [(cut_spacing _ h).2.1,bit_zero,mul_zero]

private theorem low_sep (i : TreeN) : low i * low (s (s i)) = 𝟘 := by
  rw [low,low]
  cases h : dip i with
  | false => exact zero_mul _
  | true => rw [dip_spacing _ h,bit_zero,mul_zero]

private theorem high_sq (i : TreeN) : high i * high i = high i := by
  rw [high]
  cases cut i with
  | false => exact zero_mul _
  | true => exact one_mul _

private theorem low_sq (i : TreeN) : low i * low i = low i := by
  rw [low]
  cases dip i with
  | false => exact zero_mul _
  | true => exact one_mul _

theorem first_product (i : TreeN) (p : PairBlock i) :
    event u i + low (s (s i)) = B i := by
  have he : A i * B (s i) = high (s i) := by
    rw [p.left,p.right,right_distrib,left_distrib,left_distrib,p.lh,p.hl,low_sep,high_sq,
      add_zero,zero_add,add_zero]
  have hs : B i * B (s i) = low (s (s i)) := by
    have hh := congrArg (fun x : F => x*B (s i)) (pulse_sum i)
    change (A i + B i)*B (s i) = 𝟙*B (s i) at hh
    rw [right_distrib,he,one_mul] at hh
    exact add_left_cancel (hh.trans p.right)
  rw [← hs,event,TreeN.add_one]
  change B i*A (s i)+B i*B (s i)=B i
  rw [← left_distrib,pulse_sum,mul_one]

theorem second_product (i : TreeN) (p : PairBlock i) (q : PairBlock (s (s i))) :
    event u (s i) = low (s (s i)) := by
  rw [event,TreeN.add_one]
  change B (s i)*A (s (s i))=_
  rw [p.right,q.left,right_distrib,left_distrib,left_distrib,p.hl,q.lh,high_sep,low_sq,
    add_zero,zero_add,add_zero]

theorem lag_one (n : TreeN) :
    event u (n+n) + event u (s (n+n)) =
      𝟙 + -bit (dip (n+n)) + -bit (cut (s (n+n))) := by
  have p := pair_block n
  have q := pair_block (s n)
  rw [TreeN.succ_add,TreeN.add_succ] at q
  rw [second_product _ p q,first_product _ p,add_assoc,← neg_add]
  change B (n+n) = 𝟙 + -(low (n+n)+high (s (n+n)))
  rw [← p.left,← pulse_sum (n+n),add_right_comm,add_neg_cancel,zero_add]

theorem even_lag_two (i : TreeN) (p : PairBlock i) (q : PairBlock (s (s i))) :
    event TreeN.two i =
      low (s (s i)) + high (s (s (s i))) + -(low i * high (s (s (s i)))) := by
  have he : A i * A (s (s i)) = low i * high (s (s (s i))) := by
    rw [p.left,q.left,right_distrib,left_distrib,left_distrib,p.hl,high_sep,low_sep,
      zero_add,zero_add,add_zero]
  have hh := congrArg (fun x : F => x*A (s (s i))) (pulse_sum i)
  change (A i + B i)*A (s (s i)) = 𝟙*A (s (s i)) at hh
  rw [right_distrib,he,one_mul] at hh
  have ht : i+TreeN.two=s (s i) := by
    change i+s u = _
    rw [TreeN.add_succ,TreeN.add_one]
  rw [event,ht,← q.left,← hh,add_right_comm,add_neg_cancel,zero_add]

theorem odd_lag_two (i : TreeN) (p : PairBlock i) (q : PairBlock (s (s i))) :
    event TreeN.two (s i) =
      high (s i) + low (s (s i)) + -(high (s i) * low (s (s (s (s i))))) := by
  have he : B (s i) * B (s (s (s i))) = high (s i) * low (s (s (s (s i)))) := by
    rw [p.right,q.right,right_distrib,left_distrib,left_distrib,q.lh,high_sep,low_sep,
      zero_add,zero_add,add_zero]
  have ht : s i+TreeN.two=s (s (s i)) := by
    change s i+s u = _
    rw [TreeN.add_succ,TreeN.add_one]
  rw [event,ht,← p.right,← he]
  change B (s i)*A (s (s (s i))) = B (s i)+ -(B (s i)*B (s (s (s i))))
  apply add_right_cancel (c := B (s i)*B (s (s (s i))))
  rw [← left_distrib,pulse_sum,mul_one,add_assoc,neg_add_cancel,add_zero]

end CNNA.PaperELagCoding
