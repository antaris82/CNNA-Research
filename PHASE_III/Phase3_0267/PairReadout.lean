import Phase3_0267.IntensityHistory

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless.PortBridge

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "two" => omegaRealTwo

variable (p : N) (g : FFLateralSite) (f : TreeN)
local notation "c" => ffRecordSelfAmplitude g f
local notation "T" => trace p g f

theorem flip_input (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a : R) (n : TreeN) :
    fresh p g f a a false n = -(fresh p g f a a true n) := by
    obtain ⟨l₀,l₁,l₂,l₃,lt⟩ := all_writes p g f h hf a a false
    obtain ⟨r₀,r₁,r₂,r₃,rt⟩ := all_writes p g f h hf a a true
    match n with
    | [] => exact l₀.trans (neg_zero.symm.trans (congrArg Neg.neg r₀).symm)
    | [_] => exact l₁.trans (neg_zero.symm.trans (congrArg Neg.neg r₁).symm)
    | [_,_] => exact l₂.trans ((neg_neg (c*c*c*a)).symm.trans (congrArg Neg.neg r₂).symm)
    | [_,_,_] => exact l₃.trans ((neg_neg ((-c)*a)).symm.trans (congrArg Neg.neg r₃).symm)
    | _ :: _ :: _ :: _ :: k =>
        have r := (lt k).trans (neg_zero.symm.trans (congrArg Neg.neg (rt k)).symm)
        rw [TreeN.succ_add,TreeN.succ_add,TreeN.two,TreeN.succ_add,TreeN.one_add] at r
        exact r

theorem flip_trace (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (a : R) (n j : TreeN) : T a a false n j = -(T a a true n j) := by
    unfold trace
    induction n generalizing j with
    | nil =>
        exact (blank p g f h a a false j).trans
            (neg_zero.symm.trans (congrArg Neg.neg (blank p g f h a a true j)).symm)
    | cons i n ih =>
        cases i
        cases j with
        | nil =>
            exact (write p g f h a a false n).trans ((flip_input p g f h hf a n).trans
                (congrArg Neg.neg (write p g f h a a true n)).symm)
        | cons i j =>
            cases i
            exact (older p g f h a a false n j).trans ((ih j).trans
                (congrArg Neg.neg (older p g f h a a true n j)).symm)

theorem mixer (z a b : R) :
    two*(z*a) = z*(a+b)+z*(a + -b) ∧ two*(-(z*b)) = z*(a + -b) + -(z*(a+b)) := by
    let x := PE.var o
    let y := PE.var TreeN.one
    let w := PE.var TreeN.two
    let t := PE.one + PE.one
    have e : polyCheck (t*(x*y)) (x*(y+w)+x*(y + -w)) = true := by decide +kernel
    have j : polyCheck (t*(-(x*w))) (x*(y + -w) + -(x*(y+w))) = true := by decide +kernel
    exact ⟨polyCheck_sound (ρ := lookup [z,a,b]) e,polyCheck_sound (ρ := lookup [z,a,b]) j⟩

theorem paired_writes (h : g.arity = o) (hf : TreeN.PathLE g.arity f) (a b : R) :
    let u := ffDRPCalibratedMouth g f a b
    let t := ffDRPCalibratedTail g f a b
    let v := (match t with | x :: _ => x | _ => 𝟘)
    let w := (match t with | _ :: x :: _ => x | _ => 𝟘)
    let z := (match t with | _ :: _ :: x :: _ => x | _ => 𝟘)
    let m := ffDRPNext g f u 𝟘
    let n := ffDRPNext g f v m
    let r := ffDRPNext g f w n
    let e₀ := ffDRPEmit g f u 𝟘
    let e₁ := ffDRPEmit g f v m
    let e₂ := ffDRPEmit g f w n
    let e₃ := ffDRPEmit g f z r
    let A := fresh p g f a b false
    let B := fresh p g f a b true
    (two*A TreeN.two = e₀+e₁ ∧ two*B TreeN.two = e₁ + -e₀) ∧
    (two*A (s TreeN.two) = e₂+e₃ ∧ two*B (s TreeN.two) = e₃ + -e₂) := by
    obtain ⟨_,h₀,h₁,h₂,h₃⟩ := ff_drp_calibrated_recurrence g f a b
    obtain ⟨_,_,l₂,l₃,_⟩ := all_writes p g f h hf a b false
    obtain ⟨_,_,r₂,r₃,_⟩ := all_writes p g f h hf a b true
    dsimp only
    rw [l₂,r₂,l₃,r₃]
    have rule (u v z : R) (hu : u = z*(a+b)) (hv : v = z*(a + -b)) :
        two*(z*a) = u+v ∧ two*(-(z*b)) = v + -u := by
        rw [hu,hv]
        exact mixer z a b
    exact ⟨rule _ _ _ h₀ h₁,rule _ _ _ h₂ h₃⟩

end LocalStar.Rootless.PortBridge
