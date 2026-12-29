import CurrentRank

open CSR CRing TreeR
open LocalStar.PolyId
namespace CNNA.WeightedSectors
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxHeartbeats 600000


namespace Cut.Frame
variable {V : Type} {C : Cut V} (D : C.Frame) {P Q : V → V}

theorem onlyLine (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q)
        {l : F} (hl : l*D.m = D.d)
        (x : V) {r : F} (hr : 𝟘 < r) (hs : r < 𝟙)
        (hn : 𝟘 < C.B x x) (hx : P x = x) (he : P (Q x) = C.times r x) :
        r = l ∧ ∃ a : F, x = C.times a D.p := by
    obtain ⟨u,t,hu⟩ := D.part hp hq x
    have hz : ∀ v, C.small v → C.flux v = 𝟘 → C.B x v = 𝟘 := by
        intro v hv h0
        have h := hp.test (Q x) v (C.innerBalanced hv h0)
        rw [he,C.bt,hq.test x v ⟨C.inside hv,h0⟩] at h
        have e := TreeR.add_lt_add_right (-r) hs
        rw [add_neg_cancel] at e
        apply cancelPrice e
        rw [zero_mul,mul_comm (C.B x v),right_distrib,one_mul,neg_mul,h,add_neg_cancel]
    have line : ∀ y, r*C.B x y = t*(l*C.B D.p y) := by
        intro y
        obtain ⟨v,j,hv⟩ := D.part hp hq y
        have f := D.tested hp hq hu hv
        have g := D.tested hp hq hv hu
        rw [C.symm v x,hz _ hv.mem hv.zero,C.symm v u] at g
        rw [←g] at f
        rw [←C.bt,←he,←hx, C.adjoint hp _ y,hu.image,←C.adjoint hp D.h y,
            D.compression hp hl,C.bt,←C.adjoint hp u y,
            C.fixed hp (C.innerBalanced hu.mem hu.zero),f,zero_add]
    have p := line D.p
    rw [C.symm x D.p,hu.coeff,D.pp,←mul_assoc,←mul_assoc] at p
    have k := cancelPrice D.am p
    constructor
    · apply cancelPrice (mul_pos hr hn)
      have e := line x
      rw [e,←mul_assoc r t,k,mul_assoc,mul_left_comm l t]
    · refine ⟨t,C.separate _ _ ?_⟩
      intro y
      apply cancelPrice hr
      rw [C.bt,mul_comm _ r,line,←mul_assoc,←k,mul_assoc,mul_comm r]

end Cut.Frame
namespace Comparison

local notation "two" => ((𝟙 : F) + 𝟙)
local notation "three" => (two + 𝟙)
local notation "five" => (three + two)
local notation "six" => (three + three)

theorem checkRatio {r a b l q : F} (hr : 𝟘 < r) (ha : a = q*r)
        (hb : b = two*r) (he : l*(a+b) = b + -r) : l*(q+two) = 𝟙 := by
    apply cancelPrice hr
    rw [mul_assoc,right_distrib q,←ha,←hb,he,hb,right_distrib,one_mul,
        add_sub_cancel_right]

theorem unitCase {r a b l : F} (hr : 𝟘 < r) (ha : a = six*r)
        (hb : b = two*r) (he : l*(a+b) = b + -r) : l*(six+two) = 𝟙 :=
    checkRatio hr ha hb he

theorem changedCase {r a b l : F} (hr : 𝟘 < r) (ha : a = five*r)
        (hb : b = two*r) (he : l*(a+b) = b + -r) : l*(five+two) = 𝟙 :=
    checkRatio hr ha hb he
end Comparison
end CNNA.WeightedSectors
