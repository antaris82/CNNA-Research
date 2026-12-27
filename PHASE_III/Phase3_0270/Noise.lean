import Phase3_0270.SingleArm
import Phase3_0270.TinyBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype.SingleArm CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperEPrototype.Noise

local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "Z" => ofQ r162SevenQ

def Perturbed (x y : Triple) (e : F) : Prop :=
  Tiny (x.1 + -y.1) e ∧ Tiny (x.2.1 + -y.2.1) e ∧ Tiny (x.2.2 + -y.2.2) e

def pair (x : Triple) : C := (x.1,x.2.1)
def eighteen (e : F) := eight e + (e+e) + eight e
def ten (e : F) := e + (SingleArm.four e + e) + SingleArm.four e

private theorem difference (a b c d : F) :
    (a+b) + -(c+d) = (a+ -c) + (b+ -d) := by
  rw [neg_add,add_add_add_comm]

private theorem minus (a b : F) : -a + - -b = -(a + -b) := (neg_add _ _).symm

private theorem spread (a b : F) : SingleArm.four a + -SingleArm.four b = SingleArm.four (a + -b) := by
  rw [SingleArm.four,SingleArm.four,difference,difference]
  rfl

private theorem twice (a b : F) : eight a + -eight b = eight (a + -b) := by
  rw [eight,eight,difference,spread]
  rfl

private theorem cancel (a b : F) : Z*(seventh*a + -(seventh*b)) = a + -b := by
  rw [← mul_neg,← left_distrib,mul_left_comm,cancel_seven]

theorem differences (x y : Triple) :
    let a := x.1 + -y.1
    let b := x.2.1 + -y.2.1
    let c := x.2.2 + -y.2.2
    Z*(calibrate x + -calibrate y) = eight a + -(b+b) + eight c ∧
    Z*(first x + -first y) = a + -(SingleArm.four b+b) + SingleArm.four c ∧
    Z*(following (pair x) + -following (pair y)) = SingleArm.four (a + -b) := by
  dsimp only [calibrate,first,following,pair]
  refine ⟨?_,?_,?_⟩
  · rw [cancel,difference,difference,twice,twice,minus,difference]
  · rw [cancel,difference,difference,spread,minus,difference (SingleArm.four x.2.1),spread]
  · rw [cancel,spread,difference,minus]

private theorem fourfold {x r : F} (h : Tiny x r) : Tiny (SingleArm.four x) (SingleArm.four r) :=
  (h.plus h).plus (h.plus h)

private theorem eightfold {x r : F} (h : Tiny x r) : Tiny (eight x) (eight r) :=
  (fourfold h).plus (fourfold h)

theorem errors {x y : Triple} {e : F} (h : Perturbed x y e) :
    Tiny (Z*(calibrate x + -calibrate y)) (eighteen e) ∧
    Tiny (Z*(first x + -first y)) (ten e) ∧
    Tiny (Z*(following (pair x) + -following (pair y))) (eight e) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := differences x y
  rw [h₁,h₂,h₃]
  exact ⟨((eightfold ha).minus (hb.plus hb)).plus (eightfold hc),
    (ha.minus ((fourfold hb).plus hb)).plus (fourfold hc),
    fourfold (ha.minus hb)⟩

theorem window_errors (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN)
    (x : Triple) (e : F) (h : Perturbed x (window p q i hold k) e) :
    Tiny (Z*(calibrate x + -capacity q)) (eighteen e) ∧
    Tiny (Z*(first x + -valueAt i q k)) (ten e) ∧
    Tiny (Z*(following (pair x) + -valueAt i q (s k))) (eight e) := by
  rw [← calibrated p q i hold k,← first_eq p q i hold k,← following_eq p q i hold k]
  exact errors h


def alternate (y : Triple) (e : F) : Triple := (e+y.1,-e+y.2.1,e+y.2.2)

theorem sharp (y : Triple) (e : F) (he : 𝟘 ≤ e) :
    let x := alternate y e
    Perturbed x y e ∧
    Z*(calibrate x + -calibrate y) = eighteen e ∧
    Z*(first x + -first y) = ten e ∧
    Z*(following (pair x) + -following (pair y)) = eight e := by
  have ht : Tiny e e := by
    have hh := ReturnStep.flip he
    rw [neg_zero] at hh
    exact ⟨TreeR.le_trans hh he,TreeR.le_refl e⟩
  have h (a b : F) : a+b+ -b = a := by rw [add_assoc,add_neg_cancel,add_zero]
  have hq : SingleArm.four (-e) = -SingleArm.four e := by
    simp only [SingleArm.four,neg_add]
  obtain ⟨h₁,h₂,h₃⟩ := differences (alternate y e) y
  dsimp only
  rw [h₁,h₂,h₃]
  dsimp only [Perturbed,alternate]
  simp only [h,hq,neg_add,neg_neg]
  exact ⟨⟨ht,ht.negate,ht⟩,rfl,rfl,rfl⟩

theorem window_sharp (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN)
    (e : F) (he : 𝟘 ≤ e) :
    let x := alternate (window p q i hold k) e
    Perturbed x (window p q i hold k) e ∧
    Z*(calibrate x + -capacity q) = eighteen e ∧
    Z*(first x + -valueAt i q k) = ten e ∧
    Z*(following (pair x) + -valueAt i q (s k)) = eight e := by
  rw [← calibrated p q i hold k,← first_eq p q i hold k,← following_eq p q i hold k]
  exact sharp _ e he

end CNNA.PaperEPrototype.Noise
