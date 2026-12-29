import TreeAnalysis.Instances
import LocalStar.PolyIdentity

open CSR CRing TreeR
open LocalStar.PolyId
namespace CNNA.WeightedSectors
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxHeartbeats 600000

theorem positiveInverse {a : F} (h : 𝟘 < a) : ∃ t : F, a*t = 𝟙 :=
    exists_inv_of_apart (Or.inr h)

theorem solve {a : F} (h : 𝟘 < a) (b : F) : ∃ t : F, t*a = b := by
    obtain ⟨k,hk⟩ := positiveInverse h
    exact ⟨b*k,by rw [mul_assoc, mul_comm k, hk, mul_one]⟩

theorem cancelPrice {a b c : F} (h : 𝟘 < a) (e : b*a = c*a) : b = c := by
    obtain ⟨k,hk⟩ := positiveInverse h
    have d := congrArg (fun x => x*k) e
    change b*a*k = c*a*k at d
    rwa [mul_assoc, mul_assoc c, hk, mul_one, mul_one] at d

theorem posFromProduct {a b : F} (ha : 𝟘 < a) (h : 𝟘 < b*a) : 𝟘 < b := by
    obtain ⟨k,hk⟩ := positiveInverse ha
    have e : RApart k 𝟘 := apart_of_mul_eq_one ((mul_comm k a).trans hk)
    rcases e with neg | pos
    · have l := mul_lt_mul_of_pos_left ha neg
      rw [hk,mul_zero] at l
      exact False.elim (lt_irrefl _ (lt_trans zero_lt_one l))
    · have t := mul_pos h pos
      rwa [mul_assoc,hk,mul_one] at t

structure Energy (V : Type) where
    B : V → V → F
    nil : V
    mix : F → V → F → V → V
    symm : ∀ x y, B x y = B y x
    pair0 : ∀ z, B nil z = 𝟘
    pair : ∀ a x b y z, B (mix a x b y) z = a*B x z + b*B y z
    nn : ∀ x, 𝟘 ≤ B x x
    separate : ∀ x y, (∀ z, B x z = B y z) → x = y

namespace Energy
variable {V : Type} (G : Energy V)
def plus (x y : V) := G.mix 𝟙 x 𝟙 y
def diff (x y : V) := G.mix 𝟙 x (-𝟙) y
def times (t : F) (x : V) := G.mix t x 𝟘 x

theorem right (a : F) (x : V) (b : F) (y z : V) :
    G.B z (G.mix a x b y) = a*G.B z x + b*G.B z y := by
    rw [G.symm, G.pair,G.symm x z,G.symm y z]

theorem bp (x y z : V) : G.B (G.plus x y) z = G.B x z + G.B y z := by
    unfold plus
    rw [G.pair,one_mul,one_mul]

theorem bd (x y z : V) : G.B (G.diff x y) z = G.B x z + -G.B y z := by
    unfold diff
    rw [G.pair,one_mul,neg_mul,one_mul]

theorem bt (a : F) (x y : V) : G.B (G.times a x) y = a*G.B x y := by
    unfold times
    rw [G.pair,zero_mul,add_zero]

theorem pr (x y z : V) : G.B z (G.plus x y) = G.B z x + G.B z y := by
    rw [G.symm,G.bp,G.symm x z,G.symm y z]

theorem dr (x y z : V) : G.B z (G.diff x y) = G.B z x + -G.B z y := by
    rw [G.symm,G.bd,G.symm x z,G.symm y z]

theorem tr (a : F) (x y : V) : G.B y (G.times a x) = a*G.B y x := by
    rw [G.symm,G.bt,G.symm x y]

theorem cauchy (x y : V) (hy : 𝟘 < G.B y y) :
    G.B x y * G.B x y ≤ G.B x x * G.B y y := by
    obtain ⟨t,ht⟩ := solve hy (G.B x y)
    have h := G.nn (G.diff x (G.times t y))
    rw [G.bd,G.bt,G.dr,G.tr,G.dr,G.tr,G.symm y x,ht,add_neg_cancel,mul_zero,
        neg_zero,add_zero] at h
    have k := add_le_add_right (t*G.B x y) h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at k
    have b := mul_le_mul_of_nonneg_left (le_of_lt hy) k
    rwa [mul_comm _ (t*_ ),mul_right_comm,ht,mul_comm (G.B y y)] at b

theorem positiveTest (x y : V) (hy : 𝟘 < G.B y y) (ht : 𝟘 < G.B x y * G.B x y) :
    𝟘 < G.B x x :=
    posFromProduct hy (lt_of_lt_of_le ht (G.cauchy x y hy))

end Energy

structure Closed {V : Type} (G : Energy V) (M : V → Prop) : Prop where
    zero : M G.nil
    lin : ∀ {x y}, M x → M y → ∀ a b, M (G.mix a x b y)

structure Cut (V : Type) extends Energy V where
    outer : V → Prop
    small : V → Prop
    wide : V → Prop
    flux : V → F
    ca : Closed toEnergy outer
    cb : Closed toEnergy small
    cd : Closed toEnergy wide
    charge : ∀ a x b y, flux (mix a x b y) = a*flux x+b*flux y
    empty : flux nil = 𝟘
    inside : ∀ {x}, small x → wide x
    disjoint : ∀ {x y}, outer x → wide y → B x y = 𝟘
    nontrivial : ∀ {x}, outer x ∨ wide x → flux x = 𝟙 → 𝟘 < B x x
    upstream : ∃ g, outer g ∧ flux g = 𝟙
    downstream : ∃ f, small f ∧ flux f = 𝟙
    extra : ∃ w, wide w ∧ flux w = 𝟙 ∧ ∀ x, small x → B w x = 𝟘

namespace Cut
variable {V : Type} (C : Cut V)
def narrow (x : V) : Prop :=
    ∃ a b, C.outer a ∧ C.small b ∧ C.flux a = C.flux b ∧ x = C.plus a b

def broad (x : V) : Prop := C.wide x ∧ C.flux x = 𝟘

structure Projects (S : V → Prop) (T : V → V) : Prop where
    lands : ∀ x, S (T x)
    test : ∀ x y, S y → C.B (T x) y = C.B x y

structure UnitCost (M : V → Prop) (x : V) : Prop where
    mem : M x
    one : C.flux x = 𝟙
    response : ∀ y, M y → C.B x y = C.flux y*C.B x x

theorem unitOfBalanced (M : V → Prop) (L : Closed C.toEnergy M) (x : V)
        (hx : M x) (h1 : C.flux x = 𝟙)
        (h : ∀ y, M y → C.flux y = 𝟘 → C.B x y = 𝟘) : C.UnitCost M x := by
    refine ⟨hx,h1,?_⟩
    intro y hy
    have z := h _ (L.lin hy hx 𝟙 (-C.flux y)) (by
        rw [C.charge,one_mul,h1,mul_one,add_neg_cancel])
    rw [C.right,one_mul,neg_mul] at z
    exact eq_of_add_neg_eq_zero z

theorem minimum {M : V → Prop} {x : V} (hx : C.UnitCost M x)
        {y : V} (hy : M y) (h1 : C.flux y = 𝟙) : C.B x x ≤ C.B y y := by
    have t := hx.response y hy
    rw [h1,one_mul] at t
    have h := C.nn (C.diff y x)
    rw [C.bd,C.dr,C.dr,C.symm y x,t,add_neg_cancel,neg_zero,add_zero] at h
    have hh := add_le_add_right (C.B x x) h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
end Cut
end CNNA.WeightedSectors
