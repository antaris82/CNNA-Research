import Phase3_0212.NativeRingCertificate
import Foundation.Algebra
import DimensionFoundation.FiniteChildModule
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeCompositionCore.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeCompositionCore.

namespace LocalStar.CNNA27

private abbrev clCertZero : PolyId.PE := PolyId.PE.zero
private abbrev clCertOne : PolyId.PE := PolyId.PE.one
private abbrev clCertA : PolyId.PE := PolyId.PE.var (TreeN.zero)
private abbrev clCertB : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.zero))
private abbrev clCertC : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
private abbrev clCertD : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
open CSR CRing TField

set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

abbrev Z (n : TreeN) := Child.zeroC UnitChild.only n
abbrev S {n : TreeN} (i : Child n) := Child.shift UnitChild.only i
abbrev E (n : TreeN) : TreeN := UnitChild.only :: n
theorem s_ne_z {n : TreeN} (i : Child n) : S i ≠ Z n := Child.shift_ne_zeroC _ i
theorem s_inj {n : TreeN} (i j : Child n) : (S i = S j) ↔ i = j :=
  ⟨Child.shift_injective, congrArg S⟩


abbrev basisF {n : TreeN} (i : Child n) : Child n → QStar := FinSum.delta i 𝟙

theorem basisF_apply {n : TreeN} (i j : Child n) :
    basisF i j = if j = i then 𝟙 else 𝟘 := by
  change FinSum.delta i (𝟙 : QStar) j = _
  by_cases h : j = i
  · rw [FinSum.delta_eq 𝟙 h, ite_eq_left h]
  · rw [FinSum.delta_ne 𝟙 h, ite_eq_right h]

theorem dot_basis {n : TreeN} (x : Child n → QStar) (i : Child n) :
    ChildModule.dot x (basisF i) = x i := LocalStar.sumC_mul_delta i x

def B {n : TreeN} (p : QStar) (x y : Child (E n) → QStar) : QStar :=
  x (Z n)*y (Z n) + p*ChildModule.dot (fun i => x (S i)) (fun i => y (S i))

def Q {n : TreeN} (p : QStar) (x : Child (E n) → QStar) : QStar := B p x x

private theorem bsymm {n} (p : QStar) (x y : Child (E n) → QStar) : B p x y = B p y x := by
  unfold B
  rw [ChildModule.dot_comm (fun _i => x (S _i)),mul_comm (x (Z n))]

private theorem badd {n} (p : QStar) (x y z : Child (E n) → QStar) :
    B p x (fun i => y i+z i) = B p x y + B p x z := by
  unfold B ChildModule.dot
  simp only [left_distrib,FinSum.sumC_add]
  exact (fun a b c d : QStar => show (a+b)+(c+d) = (a+c)+(b+d) by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [a, b, c, d]) (show PolyId.polyCheck ((clCertA + clCertB) + (clCertC + clCertD)) ((clCertA + clCertC) + (clCertB + clCertD)) = true from by decide +kernel))) _ _ _ _

private theorem polar {n} (p : QStar) (x y : Child (E n) → QStar) :
    Q p (fun i => x i + y i) = Q p x + Q p y + (𝟙+𝟙)*B p x y := by
  unfold Q
  rw [badd,bsymm p (fun i => x i+y i) x,bsymm p (fun i => x i+y i) y,badd,badd,bsymm p y x]
  exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [B p x x, B p x y, B p y y]) (show PolyId.polyCheck ((clCertA + clCertB) + (clCertB + clCertC)) ((clCertA + clCertC) + ((clCertOne + clCertOne) * clCertB)) = true from by decide +kernel))

structure Composition (n : TreeN) (p : QStar) where
  mul : (Child (E n) → QStar) → (Child (E n) → QStar) → Child (E n) → QStar
  oneLeft : ∀ x, mul (basisF (Z _)) x = x
  oneRight : ∀ x, mul x (basisF (Z _)) = x
  addLeft : ∀ x y z, mul (fun i => x i+y i) z = fun i => mul x z i+mul y z i
  addRight : ∀ x y z, mul x (fun i => y i+z i) = fun i => mul x y i+mul x z i
  multi : ∀ x y, Q p (mul x y) = Q p x * Q p y

private theorem bunit {n : TreeN} (p : QStar) (x : Child (E n) → QStar) :
    B p x (basisF (Z _)) = x (Z n) := by
  unfold B ChildModule.dot
  simp only [basisF_apply,s_ne_z,ite_true,ite_false,mul_one,mul_zero,FinSum.sumC_zero,add_zero]

private theorem bmode {n : TreeN} (p : QStar) (x : Child (E n) → QStar) (i : Child n) :
    B p x (basisF (S i)) = p * x (S i) := by
  unfold B
  have he : (fun j : Child n => basisF (S i) (S j)) = basisF i := by
    funext j
    simp only [basisF_apply,s_inj]
  rw [he,dot_basis]
  have h : Z n ≠ S i := Ne.symm (s_ne_z i)
  simp only [basisF_apply,ite_eq_right h,mul_zero,zero_add]

abbrev uF {n : TreeN} : Child (E (E n)) → QStar := basisF (S (Z n))

private theorem qOne {n} (p : QStar) : Q p (basisF (Z n)) = 𝟙 := bunit p _

private theorem qU {n} (p : QStar) : Q p (uF (n := n)) = p := by
  unfold Q
  rw [show uF (n := n) = basisF (S (Z n)) from rfl,bmode]
  exact mul_one _

private theorem qOneU {n} (p : QStar) :
    Q p (fun i => basisF (Z _) i + uF (n := n) i) = 𝟙+p := by
  rw [polar,qOne,qU,bsymm,bunit]
  change 𝟙+p+(𝟙+𝟙)*(if Z (E n)=S (Z n) then 𝟙 else 𝟘) = _
  rw [ite_eq_right (Ne.symm (s_ne_z _)),mul_zero,add_zero]

private theorem twice_cancel {a b : QStar} (h : (𝟙+𝟙)*a = (𝟙+𝟙)*b) : a=b :=
  TField.mul_left_cancel' LocalStar.two_ne_zero' h

private theorem skew_d {n} {p : QStar} (c : Composition (E n) p) (x : Child (E (E n)) → QStar) :
    B p x (c.mul uF x) = 𝟘 := by
  have h := c.multi (fun i => basisF (Z _) i + uF i) x
  rw [c.addLeft,c.oneLeft,qOneU,polar,c.multi,qU] at h
  apply twice_cancel
  calc
    _ = (Q p x + p*Q p x + (𝟙+𝟙)*B p x (c.mul uF x)) + -(Q p x+p*Q p x) := by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [B p x (c.mul uF x), Q p x, p]) (show PolyId.polyCheck ((clCertOne + clCertOne) * clCertA) (((clCertB + (clCertC * clCertB)) + ((clCertOne + clCertOne) * clCertA)) + (-(clCertB + (clCertC * clCertB)))) = true from by decide +kernel))
    _ = (𝟙+p)*Q p x + -(Q p x+p*Q p x) := by rw [h]
    _ = _ := by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [p, Q p x]) (show PolyId.polyCheck (((clCertOne + clCertA) * clCertB) + (-(clCertB + (clCertA * clCertB)))) ((clCertOne + clCertOne) * clCertZero) = true from by decide +kernel))

theorem skew_mul {n} {p : QStar} (c : Composition (E n) p) (x y : Child (E (E n)) → QStar) :
    B p x (c.mul uF y) = -B p y (c.mul uF x) := by
  have h := skew_d c (fun i => x i+y i)
  rw [c.addRight,badd,bsymm p (fun i => x i+y i) (c.mul uF x),
      bsymm p (fun i => x i+y i) (c.mul uF y),badd,badd,
      bsymm p (c.mul uF x) x,bsymm p (c.mul uF x) y,
      bsymm p (c.mul uF y) x,bsymm p (c.mul uF y) y,skew_d,skew_d] at h
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  simpa only [zero_add,add_zero] using h

theorem scaled_mul {n} {p : QStar} (c : Composition (E n) p) (x y : Child (E (E n)) → QStar) :
    B p (c.mul uF x) (c.mul uF y) = p*B p x y := by
  have h := c.multi uF (fun i => x i+y i)
  rw [c.addRight,qU,polar,polar,c.multi,c.multi,qU] at h
  apply twice_cancel
  calc
    _ = (p*Q p x+p*Q p y+(𝟙+𝟙)*B p (c.mul uF x) (c.mul uF y)) +
      -(p*Q p x+p*Q p y) := by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [B p (c.mul uF x) (c.mul uF y), p, Q p x, Q p y]) (show PolyId.polyCheck ((clCertOne + clCertOne) * clCertA) ((((clCertB * clCertC) + (clCertB * clCertD)) + ((clCertOne + clCertOne) * clCertA)) + (-((clCertB * clCertC) + (clCertB * clCertD)))) = true from by decide +kernel))
    _ = p*(Q p x+Q p y+(𝟙+𝟙)*B p x y) + -(p*Q p x+p*Q p y) := by rw [h]
    _ = _ := by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [p, Q p x, Q p y, B p x y]) (show PolyId.polyCheck ((clCertA * ((clCertB + clCertC) + ((clCertOne + clCertOne) * clCertD))) + (-((clCertA * clCertB) + (clCertA * clCertC)))) ((clCertOne + clCertOne) * (clCertA * clCertD)) = true from by decide +kernel))

abbrev rest {n} (i : Child n) : Child (E (E n)) := S (S i)

def A {n} {p : QStar} (c : Composition (E n) p) (i j : Child n) : QStar :=
  c.mul uF (basisF (rest j)) (rest i)

private theorem colsZero {n} {p : QStar} (c : Composition (E n) p) (j : Child n) :
    c.mul uF (basisF (rest j)) (Z (E n)) = 𝟘 := by
  have h := skew_mul c (basisF (Z _)) (basisF (rest j))
  rw [c.oneRight,bsymm p (basisF (Z _)),bunit] at h
  dsimp only [uF] at h
  rw [bmode] at h
  have hj : S (Z n) ≠ rest j := fun z => s_ne_z j (((s_inj _ _).mp z).symm)
  simp only [basisF_apply,ite_eq_right hj,mul_zero,neg_zero] at h
  exact h

private theorem colsOne {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (E n) p) (j : Child n) :
    c.mul uF (basisF (rest j)) (S (Z n)) = 𝟘 := by
  have h := scaled_mul c (basisF (rest j)) (basisF (Z _))
  rw [c.oneRight] at h
  dsimp only [uF] at h
  rw [bmode,bunit] at h
  have hj : Z (E n) ≠ rest j := Ne.symm (s_ne_z _)
  simp only [basisF_apply,ite_eq_right hj] at h
  exact mul_left_cancel' hp h

theorem a_skew {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (E n) p) (i j : Child n) :
    A c i j = -A c j i := by
  have h := skew_mul c (basisF (rest i)) (basisF (rest j))
  rw [bsymm p (basisF (rest i)),bsymm p (basisF (rest j))] at h
  dsimp only [rest] at h
  rw [bmode,bmode,← mul_neg] at h
  exact mul_left_cancel' hp h

theorem a_gram {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (E n) p) (i j : Child n) :
    ChildModule.dot (fun k => A c k i) (fun k => A c k j) = if i=j then p else 𝟘 := by
  have h := scaled_mul c (basisF (rest i)) (basisF (rest j))
  dsimp only [rest] at h
  rw [bmode] at h
  unfold B ChildModule.dot at h
  rw [FinSum.sumC_first] at h
  rw [colsZero c i,colsZero c j] at h
  change 𝟘*𝟘 + p*(c.mul uF (basisF (rest i)) (S (Z n)) *
    c.mul uF (basisF (rest j)) (S (Z n)) +
    FinSum.sumC n (fun k => A c k i*A c k j)) = p*(p*basisF (rest i) (rest j)) at h
  rw [colsOne hp c i,colsOne hp c j] at h
  simp only [zero_mul,zero_add,basisF_apply,rest,s_inj] at h
  apply mul_left_cancel' hp
  refine h.trans ?_
  by_cases e : i=j
  · rw [ite_eq_left e.symm,ite_eq_left e,mul_one]
  · simp only [ite_eq_right (Ne.symm e),ite_eq_right e,mul_zero]

end LocalStar.CNNA27
