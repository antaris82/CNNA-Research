import MomentTail
import CollisionPhase

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.CollisionPhase
namespace CNNA.CollisionRead

local notation "F" => TreeR QStar

theorem normalized_relative {x y u v : Mode} (h : Match x y u v)
        (hx : valid x) (hy : valid y) (hu : valid u) (hv : valid v)
        (hn : orient u v≠orient x y) (hg : 𝟘<gram x y)
        (r t : F) (hr : gram x y*r=orient x y) (ht : gram u v*t=orient u v) :
        t= -r := by
    apply TreeR.mul_left_cancel_of_apart (Or.inr hg)
    rw [mul_neg,hr,← invariant h,ht,reflected h hx hy hu hv hn]

theorem normalized_shared_clock {x y u v : Mode} (h : Match x y u v)
        (hg : 𝟘<gram x y) (m r t : F)
        (hr : gram x y*r=m) (ht : gram u v*t=m) : r=t := by
    apply TreeR.mul_left_cancel_of_apart (Or.inr hg)
    rw [hr,← invariant h,ht]

def contactNumerator (negative : Bool) (g m : F) : F :=
    if negative then g+ -m else g+m

theorem weight_unique (o g m w z : F) (ho : 𝟘<o) (negative : Bool)
        (hw : (o+o)*w=contactNumerator negative g m)
        (hz : (o+o)*z=contactNumerator negative g m) : w=z := by
    have e := TreeR.add_le_add_left o (TreeR.le_of_lt ho)
    rw [add_zero] at e
    apply TreeR.mul_left_cancel_of_apart (Or.inr (TreeR.lt_of_lt_of_le ho e))
    rw [hw,hz]

theorem boundary_weight_difference (o g m w z : F)
        (hw : (o+o)*w=contactNumerator false g m)
        (hz : (o+o)*z=contactNumerator true g m) :
        (o+o)*(w+ -z)=m+m := by
    rw [left_distrib,mul_neg,hw,hz]
    change (g+m)+ -(g+ -m)=m+m
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]

end CNNA.CollisionRead
