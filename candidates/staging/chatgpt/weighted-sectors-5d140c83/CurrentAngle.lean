import CurrentMinima

open CSR CRing TreeR
open LocalStar.PolyId
namespace CNNA.WeightedSectors
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxHeartbeats 600000


namespace Cut
variable {V : Type} (C : Cut V)

variable {S : V → Prop} {T : V → V}

theorem adjoint (ht : C.Projects S T) (x y : V) : C.B (T x) y = C.B x (T y) := by
    rw [←ht.test x _ (ht.lands y),C.symm (T x) (T y),ht.test y _ (ht.lands x),C.symm]

theorem fixed (ht : C.Projects S T) {x : V} (hx : S x) : T x = x := by
    apply C.separate
    intro y
    rw [C.adjoint ht,C.symm,ht.test y _ hx,C.symm]

theorem identify (ht : C.Projects S T) {x y : V} (hy : S y)
        (h : ∀ u, S u → C.B x u = C.B y u) : T x = y := by
    apply C.separate
    intro w
    rw [C.adjoint ht,h _ (ht.lands w),←C.adjoint ht,C.fixed ht hy]

structure Frame where
    g : V
    f : V
    z : V
    hg : C.UnitCost C.outer g
    hf : C.UnitCost C.small f
    hz : C.UnitCost C.wide z

end Cut
namespace Cut.Frame
variable {V : Type} {C : Cut V} (D : C.Frame)

def p := C.plus D.g D.f
def h := C.diff D.f D.z
def A := C.B D.g D.g
def Rq := C.B D.f D.f
def Rr := C.B D.z D.z
def m := D.A + D.Rq
def d := D.Rq + -D.Rr

theorem ag : 𝟘 < D.A := C.nontrivial (Or.inl D.hg.mem) D.hg.one
theorem af : 𝟘 < D.Rq := C.nontrivial (Or.inr (C.inside D.hf.mem)) D.hf.one
theorem az : 𝟘 < D.Rr := C.nontrivial (Or.inr D.hz.mem) D.hz.one
theorem am : 𝟘 < D.m := priceSum D.ag D.af

theorem pn : C.narrow D.p :=
    ⟨D.g,D.f,D.hg.mem,D.hf.mem,D.hg.one.trans D.hf.one.symm,rfl⟩

theorem hb : C.broad D.h := by
    refine ⟨C.cd.lin (C.inside D.hf.mem) D.hz.mem _ _,?_⟩
    unfold h
    rw [C.chargeDiff,D.hf.one,D.hz.one,add_neg_cancel]

theorem pp : C.B D.p D.p = D.m := C.pricePair D.hg.mem D.hf.mem

theorem pf {a b : V} (ha : C.outer a) (hb : C.small b) (he : C.flux a = C.flux b) :
        C.B D.p (C.plus a b) = C.flux b*D.m := by
    unfold p m A Rq
    rw [C.bp,C.pr,C.pr,C.disjoint D.hg.mem (C.inside hb),add_zero,C.symm D.f a,
        C.disjoint ha (C.inside D.hf.mem),zero_add,D.hg.response _ ha,D.hf.response _ hb,he,left_distrib]

theorem hfPair {b : V} (hb : C.small b) : C.B D.h b = C.flux b*D.d := by
    unfold h d Rq Rr
    rw [C.bd,D.hf.response _ hb,D.hz.response _ (C.inside hb),left_distrib,mul_neg]

theorem hh : C.B D.h D.h = D.d := by
    have hu : C.B D.h D.z = 𝟘 := by
        rw [C.symm,D.hz.response _ D.hb.1,D.hb.2,zero_mul]
    change C.B D.h (C.diff D.f D.z) = _
    rw [C.dr,hu,neg_zero,add_zero,D.hfPair D.hf.mem,D.hf.one,one_mul]

theorem hw {w : V} (hw : C.wide w) (h1 : C.flux w = 𝟙)
        (he : ∀ x, C.small x → C.B w x = 𝟘) : C.B D.h w = -D.Rr := by
    unfold h Rr
    rw [C.bd,C.symm D.f w,he _ D.hf.mem,D.hz.response _ hw,h1,one_mul,zero_add]

theorem strictDrop : 𝟘 < D.d := by
    obtain ⟨w,hw,h1,he⟩ := C.extra
    rw [←D.hh]
    apply C.positiveTest _ w (C.nontrivial (Or.inr hw) h1)
    rw [D.hw hw h1 he,neg_mul_neg]
    exact mul_pos D.az D.az

theorem below : D.d < D.m := by
    have t := add_lt_add_right D.Rq (priceSum D.ag D.az)
    have u := add_lt_add_right (-D.Rr) t
    rw [zero_add,add_right_comm D.A,add_assoc,add_neg_cancel,add_zero] at u
    exact u

variable {P Q : V → V}

theorem qImage (hq : C.Projects C.broad Q) : Q D.p = D.h := by
    apply C.identify hq D.hb
    intro y hy
    unfold p h
    rw [C.bp,C.disjoint D.hg.mem hy.1,zero_add,C.bd,D.hz.response _ hy.1,hy.2,
        zero_mul,neg_zero,add_zero]

theorem compression (hp : C.Projects C.narrow P) {l : F} (hl : l*D.m = D.d) :
        P D.h = C.times l D.p := by
    obtain ⟨a,b,ha,hb,hab,he⟩ := D.pn
    apply C.identify hp
    · refine ⟨C.times l a,C.times l b,C.ca.lin ha ha _ _,C.cb.lin hb hb _ _,?_,?_⟩
      · rw [C.chargeTimes,C.chargeTimes,hab]
      · apply C.separate
        intro y
        rw [C.bt,he,C.bp,C.bp,C.bt,C.bt,left_distrib]
    · rintro _ ⟨u,v,hu,hv,huv,rfl⟩
      rw [C.pr,C.symm D.h u,C.disjoint hu D.hb.1,zero_add,D.hfPair hv,C.bt,
          D.pf hu hv huv,mul_left_comm,hl]

theorem angle (hp : C.Projects C.narrow P) (hq : C.Projects C.broad Q) :
        ∃ l : F, 𝟘 < l ∧ l < 𝟙 ∧ l*D.m = D.d ∧ P (Q (P D.p)) = C.times l D.p := by
    obtain ⟨l,hl⟩ := solve D.am D.d
    have lo := posFromProduct D.am (show 𝟘 < l*D.m by rw [hl]; exact D.strictDrop)
    have hh : 𝟘 < (𝟙 + -l)*D.m := by
        rw [right_distrib,one_mul,neg_mul,hl]
        have h := add_lt_add_right (-D.d) D.below
        rwa [add_neg_cancel] at h
    have hi := add_lt_add_right l (posFromProduct D.am hh)
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hi
    refine ⟨l,lo,hi,hl,?_⟩
    rw [C.fixed hp D.pn,D.qImage hq,D.compression hp hl]

end Cut.Frame
end CNNA.WeightedSectors
