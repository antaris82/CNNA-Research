import TreeAnalysis.RealOrderApartness
import TreeAnalysis.RationalOrder

open CSR CRing TField TOField
namespace CNNA.ClockBranch
local notation "F" => TreeR QStar

structure Read where
    trace : F
    centered : F

def reflected (x : Read) : Read := ⟨-x.trace,x.centered⟩
def onCircle (x : Read) : Prop := x.trace*x.trace+x.centered*x.centered=𝟙
def kinetic (gap : F) (x : Read) : F := x.centered+ -gap

theorem reflected_circle (x : Read) (h : onCircle x) :
        onCircle (reflected x) := by
    change -x.trace*(-x.trace)+x.centered*x.centered=𝟙
    rw [neg_mul,mul_neg,neg_neg]
    exact h

theorem no_trace_from_centered (x : Read) (hc : 𝟘 < x.trace) :
        x.trace ≠ (reflected x).trace := by
    intro he
    have hh := TreeR.add_lt_add_right (-x.trace) hc
    rw [zero_add,add_neg_cancel] at hh
    change x.trace = -x.trace at he
    rw [← he] at hh
    exact (TreeR.not_lt_of_le (TreeR.le_of_lt hc)) hh

theorem same_kinetic_different_trace (x : Read) (gap : F)
        (h : onCircle x) (hc : 𝟘 < x.trace) :
        onCircle (reflected x) ∧ kinetic gap (reflected x) = kinetic gap x ∧
        x.trace ≠ (reflected x).trace :=
    ⟨reflected_circle x h,rfl,no_trace_from_centered x hc⟩

theorem phase_clock_core (a k h v t : F) (hs : h*h=a*a+k*k)
        (hv : h*v=k) (ht : h*t=a) :
        h*(h+ -(k*v))=h*(a*t) := by
    rw [left_distrib,mul_neg,← mul_assoc h k v,mul_comm h k,mul_assoc k h v,hv,hs,
        add_assoc,add_neg_cancel,add_zero,← mul_assoc h a t,mul_comm h a,mul_assoc a h t,ht]

end CNNA.ClockBranch
