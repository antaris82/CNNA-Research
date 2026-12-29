import CurrentAngle

open CSR CRing TreeR
open LocalStar.PolyId
namespace CNNA.WeightedSectors
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxHeartbeats 600000


namespace Cut
variable {V : Type} (C : Cut V)

def comm (P Q : V → V) (x : V) := C.diff (P (Q x)) (Q (P x))
def spans (p h : V) (T : V → V) : Prop :=
    (∀ y, (∃ x, T x = y) ↔ ∃ a b, C.mix a p b h = y) ∧
    ∀ a b c d, C.mix a p b h = C.mix c p d h → a = c ∧ b = d

end Cut
namespace Cut.Frame
variable {V : Type} {C : Cut V} (D : C.Frame) {P Q : V → V}

structure Part (P Q : V → V) (x u : V) (t : F) : Prop where
    mem : C.small u
    zero : C.flux u = 𝟘
    coeff : C.B D.p x = t * D.m
    image : ∀ y, C.B (Q (P x)) y = C.B u y + t*C.B D.h y

theorem part (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q) (x : V) :
        ∃ u t, D.Part P Q x u t := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := hp.lands x
    let t := C.flux b
    let u := C.diff b (C.times t D.f)
    have hu : C.small u := C.cb.lin hb (C.cb.lin D.hf.mem D.hf.mem _ _) _ _
    have hz : C.flux u = 𝟘 := by
        unfold u
        rw [C.chargeDiff,C.chargeTimes,D.hf.one,mul_one]
        exact add_neg_cancel _
    refine ⟨u,t,hu,hz,?_,?_⟩
    · rw [←C.fixed hp D.pn,C.adjoint hp,he]
      exact D.pf ha hb hab
    · intro y
      have hy := hq.lands y
      have h : C.B D.h y = C.B D.f (Q y) := by
          rw [←C.fixed hq D.hb,C.adjoint hq]
          unfold Frame.h
          rw [C.bd,D.hz.response _ hy.1,hy.2,zero_mul,neg_zero,add_zero]
      have r : C.B u y = C.B u (Q y) := by
          rw [←C.adjoint hq,C.fixed hq (show C.broad u from ⟨C.inside hu,hz⟩)]
      rw [C.adjoint hq,he,C.bp,C.disjoint ha hy.1,zero_add,h,r]
      unfold u
      rw [C.bd,C.bt,add_assoc,neg_add_cancel,add_zero]

theorem tested (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q)
        {x u : V} {t : F} (hx : D.Part P Q x u t)
        {y v : V} {r : F} (hy : D.Part P Q y v r) :
        C.B u y = C.B u v := by
    have hu := C.innerBalanced hx.mem hx.zero
    have hw : C.broad u := ⟨C.inside hx.mem,hx.zero⟩
    have h := hy.image u
    rw [C.adjoint hq,C.fixed hq hw,hp.test _ _ hu,D.hfPair hx.mem,hx.zero,
        zero_mul,mul_zero,add_zero,C.symm y u,C.symm v u] at h
    exact h

theorem skewForm (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q)
        {x u : V} {t : F} (hx : D.Part P Q x u t)
        {y v : V} {r : F} (hy : D.Part P Q y v r) :
        C.B (C.comm P Q x) y = r*C.B D.h x + -(t*C.B D.h y) := by
    unfold Cut.comm
    rw [C.bd,C.adjoint hp,C.adjoint hq x,C.symm x,hy.image,hx.image,
        D.tested hp hq hx hy,D.tested hp hq hy hx,C.symm v u,
        neg_add,add_add_add_comm,add_neg_cancel,zero_add]

theorem formula (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q)
        (x : V) {a b : F} (ha : a*D.m = C.B D.h x) (hb : b*D.m = -C.B D.p x) :
        C.comm P Q x = C.mix a D.p b D.h := by
    obtain ⟨u,t,hx⟩ := D.part hp hq x
    have k : b = -t := cancelPrice D.am (by rw [hb,hx.coeff,neg_mul])
    apply C.separate
    intro y
    obtain ⟨v,r,hy⟩ := D.part hp hq y
    rw [D.skewForm hp hq hx hy,C.pair,k,neg_mul,hy.coeff,←ha,mul_left_comm a r]

theorem pg : C.B D.p D.g = D.A := by
    unfold p A
    rw [C.bp,C.symm D.f D.g,C.disjoint D.hg.mem (C.inside D.hf.mem),add_zero]

theorem hgZero : C.B D.h D.g = 𝟘 := by
    rw [C.symm,C.disjoint D.hg.mem D.hb.1]

theorem pw {w : V} (hw : C.wide w) (he : ∀ x, C.small x → C.B w x = 𝟘) :
        C.B D.p w = 𝟘 := by
    unfold p
    rw [C.bp,C.disjoint D.hg.mem hw,C.symm D.f w,he _ D.hf.mem,zero_add]

theorem rankTwo (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q) :
        C.spans D.p D.h (C.comm P Q) := by
    obtain ⟨w,hw,h1,he⟩ := C.extra
    constructor
    · intro y
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨a,ha⟩ := solve D.am (C.B D.h x)
        obtain ⟨b,hb⟩ := solve D.am (-C.B D.p x)
        exact ⟨a,b,(D.formula hp hq x ha hb).symm⟩
      · rintro ⟨a,b,rfl⟩
        obtain ⟨i,hi⟩ := solve D.ag (-(b*D.m))
        obtain ⟨j,hj⟩ := solve D.az (-(a*D.m))
        refine ⟨C.mix i D.g j w,D.formula hp hq _ ?_ ?_⟩
        · rw [C.right,D.hgZero,mul_zero,zero_add,D.hw hw h1 he,mul_neg,hj,neg_neg]
        · rw [C.right,D.pg,D.pw hw he,mul_zero,add_zero,hi,neg_neg]
    · intro a b c d e
      have x := congrArg (fun v => C.B v D.g) e
      have y := congrArg (fun v => C.B v w) e
      change C.B (C.mix a D.p b D.h) D.g = C.B (C.mix c D.p d D.h) D.g at x
      change C.B (C.mix a D.p b D.h) w = C.B (C.mix c D.p d D.h) w at y
      rw [C.pair,C.pair,D.pg,D.hgZero,mul_zero,mul_zero,add_zero,add_zero] at x
      rw [C.pair,C.pair,D.pw hw he,D.hw hw h1 he,mul_zero,mul_zero,zero_add,zero_add,
          mul_neg,mul_neg] at y
      have z := congrArg (fun v => -v) y
      change - -(b*D.Rr) = - -(d*D.Rr) at z
      rw [neg_neg,neg_neg] at z
      exact ⟨cancelPrice D.ag x,cancelPrice D.az z⟩

end Cut.Frame
namespace Cut
variable {V : Type} (C : Cut V) {P Q : V → V}

theorem oneCurrent (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q) :
        ∃ (D : C.Frame) (l : F), C.spans D.p D.h (C.comm P Q) ∧
          𝟘 < l ∧ l < 𝟙 ∧ l*(D.A+D.Rq) = D.Rq + -D.Rr ∧
          P (Q (P D.p)) = C.times l D.p ∧
          (∀ x, C.outer x → C.flux x = 𝟙 → D.A ≤ C.B x x) ∧
          (∀ x, C.small x → C.flux x = 𝟙 → D.Rq ≤ C.B x x) ∧
          (∀ x, C.wide x → C.flux x = 𝟙 → D.Rr ≤ C.B x x) := by
    obtain ⟨g,f,z,hg,hf,hz⟩ := C.unitCurrents hp hq
    let D : C.Frame := ⟨g,f,z,hg,hf,hz⟩
    obtain ⟨l,h1,h2,h3,h4⟩ := D.angle hp hq
    exact ⟨D,l,D.rankTwo hp hq,h1,h2,h3,h4,
        fun _ => C.minimum D.hg,fun _ => C.minimum D.hf,fun _ => C.minimum D.hz⟩

end Cut
end CNNA.WeightedSectors
