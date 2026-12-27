import Phase3_0267.DetectorBoundary

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "N" => OmegaNode o

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "T" => trace p g f
local notation "G" => ffDRPRecordGain g f

def square (x : R) := x*x

theorem pair_square (z a b : R) : square (z*a) = square (-(z*b)) ↔ z*z*(a*a) = z*z*(b*b) := by
    have e (x : R) : z*x*(z*x) = z*z*(x*x) := by
        rw [mul_assoc,← mul_assoc x z,mul_comm x z,mul_assoc z x,← mul_assoc]
    rw [square,square,neg_mul,mul_neg,neg_neg,e,e]

theorem square_writes (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (he : a*a = b*b) (n : TreeN) :
    square (fresh p g f a b false n) = square (fresh p g f a b true n) := by
    obtain ⟨l₀,l₁,l₂,l₃,lt⟩ := all_writes p g f h hf a b false
    obtain ⟨r₀,r₁,r₂,r₃,rt⟩ := all_writes p g f h hf a b true
    match n with
    | [] => exact congrArg square (l₀.trans r₀.symm)
    | [_] => exact congrArg square (l₁.trans r₁.symm)
    | [_,_] =>
        refine (congrArg square l₂).trans (Eq.trans ?_ (congrArg square r₂).symm)
        exact (pair_square (c*c*c) a b).mpr (by rw [he])
    | [_,_,_] =>
        refine (congrArg square l₃).trans (Eq.trans ?_ (congrArg square r₃).symm)
        exact (pair_square (-c) a b).mpr (by rw [he])
    | _ :: _ :: _ :: _ :: k =>
        have r := (lt k).trans (rt k).symm
        rw [TreeN.succ_add,TreeN.succ_add,TreeN.two,TreeN.succ_add,TreeN.one_add] at r
        exact congrArg square r

def intensity (a b : R) (d : Bool) (n j : TreeN) := square (T a b d n j)

theorem square_trace (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (he : a*a = b*b) :
    intensity p g f a b false = intensity p g f a b true := by
    funext n j
    unfold intensity trace
    induction n generalizing j with
    | nil => exact congrArg square ((blank p g f h a b false j).trans (blank p g f h a b true j).symm)
    | cons i n ih =>
        cases i
        cases j with
        | nil =>
            refine (congrArg square (write p g f h a b false n)).trans (Eq.trans ?_ (congrArg square (write p g f h a b true n)).symm)
            exact square_writes p g f h hf a b he n
        | cons i j =>
            cases i
            refine (congrArg square (older p g f h a b false n j)).trans (Eq.trans ?_ (congrArg square (older p g f h a b true n j)).symm)
            exact ih j

theorem square_trace_iff (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (hg : G ≠ 𝟘) (a b : R) (n : TreeN) :
    intensity p g f a b false = intensity p g f a b true ↔
    ffDRPRecordE p g f a b n false = ffDRPRecordE p g f a b n true := by
    rw [energy_iff p g f h hf hg]
    refine ⟨?_,square_trace p g f h hf a b⟩
    intro he
    have e := congrFun (congrFun he four) o
    unfold intensity trace at e
    rw [snapshot p g f h hf,snapshot p g f h hf] at e
    have hn := minus_c_ne g f hg
    exact TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hn hn) ((pair_square (-c) a b).mp e)

theorem no_intensity_split (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a b : R) (he : a*a = b*b) (test : (TreeN → TreeN → R) → Prop) :
    ¬ FFDRPExactlyOne (test (intensity p g f a b false)) (test (intensity p g f a b true)) := by
    rw [square_trace p g f h hf a b he]
    intro hx
    rcases hx with hx | hx
    · exact hx.2 hx.1
    · exact hx.2 hx.1

end LocalStar.Rootless.PortBridge
