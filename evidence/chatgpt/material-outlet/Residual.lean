import Outlet
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_PeriodArithmetic
open CNNA.Occupation.GapCheck CNNA.Resonant
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.Residual
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
open Source (Live)
theorem trace (l : QStar) : level (ofQ l) = ofQ (r250TraceQ l) := by
    unfold level omegaRealTwo r250TraceQ
    rw [← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_mul,← ofQ_neg,← ofQ_add]
    apply congrArg TreeR.ofQ
    rw [right_distrib,one_mul,right_distrib,neg_add]
    rw [add_assoc,add_left_comm ((𝟙+𝟙)*l) (-𝟙),← add_assoc]
variable (p : N)
theorem scaleLive {x : H p} {z : F} (h : x ≠ Z p) (e : Live z) : S p z x ≠ Z p := by
    intro g
    apply h
    apply omegaHaarCompletion_pair_ext p
    intro u
    have a := congrArg (B p u) g
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right] at a
    rw [omegaHaarCompletion_pair_zero_right]
    exact TreeR.eq_zero_of_mul_eq_zero_of_apart e a
variable (b d : TreeN) (x : Child (r248Arity b)) (w : R248Word b)
local notation "i₀" => r249Base p b
local notation "j₀" => r249Deep p b d (x::w)
local notation "v₀" => r249Eta p b (x::w)
local notation "λ₀" => r249Lambda b d (Word.depth (x::w))
def residual (y : H p) := S p half (levelOp p i₀ j₀ y)
theorem factor (h : TreeN.PathLT b d) (r : F) :
    residual p b d x w (S p r v₀) = S p (half * (ofQ (r250TraceQ λ₀) * r)) v₀ := by
    have e := responseLevel p (r249_eta_angleMode p b d (TreeN.le_of_lt h) (x::w))
    unfold Sharp at e
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [residual,omegaHaarCompletion_pair_scale_right,← levelSelf,omegaHaarCompletion_pair_scale_right,
        levelSelf,e,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,trace,
        mul_assoc,mul_assoc,mul_left_comm r]
theorem neverEmpty (h : TreeN.PathLT b d) (n : TreeN) :
    UnaryPath.iterate (residual p b d x w) n v₀ ≠ Z p := by
    have a : Live half := .inr sorted.1
    have c : Live (ofQ (r250TraceQ λ₀)) := by
        left
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (r250_trace_gap b d h x w).2
    have f : ∃ r : F, Live r ∧ UnaryPath.iterate (residual p b d x w) n v₀ = S p r v₀ := by
        induction n with
        | nil => exact ⟨𝟙,Source.unity,(omegaHaarCompletion_scale_one p _).symm⟩
        | cons i n ih =>
            cases i
            obtain ⟨r,g,e⟩ := ih
            refine ⟨_,TreeR.apart_mul a (TreeR.apart_mul c g),?_⟩
            exact (congrArg (residual p b d x w) e).trans (factor p b d x w h r)
    obtain ⟨r,g,e⟩ := f
    rw [e]
    exact scaleLive p (r249_eta_nonzero p b x w) g
end CNNA.Residual
