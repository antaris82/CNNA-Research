import Phase3_0256.CR91d2748cTurnDomain
import Phase3_0256.CR91d2748cQuarterTest

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.TurnDomain CNNA.PhasePackets CNNA.LoopCharacters

namespace CNNA.CircularDomain

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "C" => r173RotationCoord
local notation "i" => ((𝟘,𝟙) : C)
local notation "h2" => (TreeR.ofQ omegaHalfQ)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "D" => Domain p c b t weak
local notation "Y" => Graph p c b t weak
local notation "J" => Graph p c b t weak i
local notation "F" => MemoryLaw.drive p c b t weak
local notation "G" => MemoryLaw.inverse p c b t weak
local notation "neg" => S p (-𝟙)

def Hand (d : Bool) (x : Space p) :=
    D x.1 ∧ D x.2 ∧ J x.1 (if d then x.2 else neg x.2) ∧ J x.2 (if d then neg x.1 else x.1)
local notation "H" => Hand p c b t weak

theorem exists_iff (ht : (𝟙+r)*t=𝟙) (x : V p) :
    D x ↔ MovingSupport.Joint p c b t weak x ∧ ∃ y, J x y := by
    refine ⟨fun h => ⟨h.1,h.2 _ QuarterTest.unit⟩,?_⟩
    rintro ⟨hx,y,h⟩
    exact ⟨hx,fun q hq => ⟨_,QuarterTest.quarter p c b t weak ht hx h q hq⟩⟩

theorem character (ht : (𝟙+r)*t=𝟙) {d : Bool} {x : Space p} (h : H d x)
    (q : C) (hq : r173RotationUnit q) :
    let a := mulC p (PortHolonomy.orient d q) x
    Y q x.1 a.1 ∧ Y q x.2 a.2 := by
    have hu := QuarterTest.quarter p c b t weak ht h.1.1 h.2.2.1 q hq
    have hv := QuarterTest.quarter p c b t weak ht h.2.1.1 h.2.2.2 q hq
    cases d <;>
      simp only [mulC,PortHolonomy.orient,Bool.false_eq_true,ite_true,ite_false,r173RotationInv,
        omegaHaarCompletion_scale_mul,mul_neg,mul_one,neg_neg] at hu hv ⊢ <;>
      exact ⟨hu,(omegaHaarCompletion_add_comm p _ _) ▸ hv⟩

theorem orthogonal (ht : (𝟙+r)*t=𝟙) {x y : Space p} (hx : H false x) (hy : H true y) :
    TurnPackets.hermitian p x y = (𝟘,𝟘) := by
    have h := (linear p c b t weak ht i QuarterTest.unit hx.2.2.1 hy.2.2.1 𝟙).2.2
    have g := (linear p c b t weak ht i QuarterTest.unit hx.2.2.1 hy.2.2.2 𝟙).2.2
    simp only [Bool.false_eq_true,ite_true,ite_false,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,neg_neg] at h g
    rw [TurnPackets.hermitian,← h,← g,neg_add_cancel,add_neg_cancel]

theorem time (ht : (𝟙+r)*t=𝟙) {d : Bool} {x : Space p} (h : H d x) :
    H d (F x.1,F x.2) ∧ H d (G x.1,G x.2) := by
    have hh := TurnDomain.time p c b t weak ht i QuarterTest.unit h.1.1 h.2.2.1
    have hg := TurnDomain.time p c b t weak ht i QuarterTest.unit h.2.1.1 h.2.2.2
    have ha := motion p c b t weak ht h.1
    have hb := motion p c b t weak ht h.2.1
    cases d <;> simp only [Hand,Bool.false_eq_true,ite_true,ite_false,MemoryLaw.linear_scale,
        OrbitShift.backwards_scale p c b t weak ht] at hh hg ⊢ <;>
      exact ⟨⟨ha.1,hb.1,hh.1,hg.1⟩,⟨ha.2,hb.2,hh.2,hg.2⟩⟩

def halfSum (x y : V p) := S p h2 (A p x y)
local notation "W" => halfSum p

theorem avg {x y u v : V p} (ht : (𝟙+r)*t=𝟙) (h : J x y) (g : J u v) :
    J (W x u) (W y v) := by
    have hh := (linear p c b t weak ht i QuarterTest.unit h g h2).1
    exact (linear p c b t weak ht i QuarterTest.unit hh hh h2).2.1

theorem negated {x y : V p} (ht : (𝟙+r)*t=𝟙) (h : J x y) : J (neg x) (neg y) :=
    (linear p c b t weak ht i QuarterTest.unit h h (-𝟙)).2.1

theorem combine (x y : V p) : A p (W x y) (W x (neg y)) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [halfSum,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,one_mul]
    rw [← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,half_double]

theorem twice (x : V p) : neg (neg x) = x := by
    rw [omegaHaarCompletion_scale_mul,neg_mul_neg,mul_one,omegaHaarCompletion_scale_one]

theorem decomposition (ht : (𝟙+r)*t=𝟙) (x y : V p) (hx : D x) (hy : D y) :
    ∃ a b, H false a ∧ H true b ∧ plus p a b = (x,y) ∧
        TurnPackets.hermitian p a b = (𝟘,𝟘) := by
    obtain ⟨u,hu⟩ := hx.2 _ QuarterTest.unit
    obtain ⟨v,hv⟩ := hy.2 _ QuarterTest.unit
    have du := invariant p c b t weak ht _ QuarterTest.unit hx hu
    have dv := invariant p c b t weak ht _ QuarterTest.unit hy hv
    have su : J u (neg x) := QuarterTest.square p c b t weak ht hx.1 hu
    have sv : J v (neg y) := QuarterTest.square p c b t weak ht hy.1 hv
    have hW {w z : V p} (hw : D w) (hz : D z) : D (W w z) := by
        have h := (subspace p c b t weak ht hw hz h2).1
        exact (subspace p c b t weak ht h h h2).2
    have dn {z : V p} (hz : D z) : D (neg z) := (subspace p c b t weak ht hz hz (-𝟙)).2
    have en (w z : V p) : W w (neg z) = neg (W z (neg w)) := by
        apply omegaHaarCompletion_pair_ext p
        intro a
        simp only [halfSum,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
            neg_mul,one_mul,mul_neg,neg_neg,left_distrib]
        rw [add_comm]
    have hn (w z : V p) : W w z = W z w := by rw [halfSum,halfSum,omegaHaarCompletion_add_comm]
    have ha : H false (W x v,W y (neg u)) := by
        refine ⟨hW hx dv,hW hy (dn du),?_,?_⟩
        · change J _ (neg (W y (neg u)))
          rw [← en]
          exact avg p c b t weak ht hu sv
        · have e := negated p c b t weak ht su
          rw [twice] at e
          change J _ (W x v)
          rw [hn x v]
          exact avg p c b t weak ht hv e
    have hb : H true (W x (neg v),W y u) := by
        refine ⟨hW hx (dn dv),hW hy du,?_,?_⟩
        · have e := negated p c b t weak ht sv
          rw [twice] at e
          change J _ (W y u)
          rw [hn y u]
          exact avg p c b t weak ht hu e
        · change J _ (neg (W x (neg v)))
          rw [← en]
          exact avg p c b t weak ht hv su
    exact ⟨_,_,ha,hb,Prod.ext (combine p x v)
        ((omegaHaarCompletion_add_comm p _ _).trans (combine p y u)),orthogonal p c b t weak ht ha hb⟩

theorem recover (x y : V p) : W (A p x y) (A p x (neg y)) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [halfSum,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        neg_mul,one_mul]
    rw [add_add_add_comm,add_neg_cancel,add_zero,half_double]

theorem unique_split (ht : (𝟙+r)*t=𝟙) {x y u v : Space p}
    (hx : H false x) (hy : H true y) (hu : H false u) (hv : H true v)
    (e : plus p x y = plus p u v) : x = u ∧ y = v := by
    have e₁ : A p x.1 y.1 = A p u.1 v.1 := congrArg Prod.fst e
    have e₂ : A p x.2 y.2 = A p u.2 v.2 := congrArg Prod.snd e
    have h₁ := (linear p c b t weak ht i QuarterTest.unit hx.2.2.2 hy.2.2.2 𝟙).1
    have h₂ := (linear p c b t weak ht i QuarterTest.unit hx.2.2.1 hy.2.2.1 𝟙).1
    rw [e₂] at h₁
    rw [e₁] at h₂
    have f₁ : A p x.1 (neg y.1) = A p u.1 (neg v.1) :=
        TurnDomain.unique p c b t weak h₁
          (linear p c b t weak ht i QuarterTest.unit hu.2.2.2 hv.2.2.2 𝟙).1
    have f₂ : A p (neg x.2) y.2 = A p (neg u.2) v.2 :=
        TurnDomain.unique p c b t weak h₂
          (linear p c b t weak ht i QuarterTest.unit hu.2.2.1 hv.2.2.1 𝟙).1
    have a₁ : x.1 = u.1 := by
        rw [← recover p x.1 y.1,e₁,f₁,recover]
    have b₂ : y.2 = v.2 := by
        rw [← recover p y.2 x.2,omegaHaarCompletion_add_comm p y.2 x.2,
            omegaHaarCompletion_add_comm p y.2 (neg x.2),e₂,f₂,
            omegaHaarCompletion_add_comm p u.2 v.2,omegaHaarCompletion_add_comm p (neg u.2) v.2,recover]
    have b₁ : y.1 = v.1 := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h := congrArg (B p z) e₁
        rw [a₁,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h
        exact add_left_cancel h
    have a₂ : x.2 = u.2 := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h := congrArg (B p z) e₂
        rw [b₂,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at h
        exact add_right_cancel h
    exact ⟨Prod.ext a₁ a₂,Prod.ext b₁ b₂⟩

end CNNA.CircularDomain
