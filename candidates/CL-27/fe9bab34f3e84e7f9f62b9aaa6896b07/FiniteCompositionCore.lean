import NativeRingTactic

namespace LocalStar.CNNA27
open CSR CRing TField

set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

def sumF {K : Type} [CSR K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟘
  | n+1, f => f 0 + sumF n (fun i => f i.succ)

theorem sum_add {K : Type} [CRing K] : ∀ {n} (f g : Fin n → K),
    sumF n (fun i => f i + g i) = sumF n f + sumF n g
  | 0, _, _ => (zero_add _).symm
  | n+1, f,g => by
    change (f 0+g 0)+sumF n (fun i => f i.succ+g i.succ) =
      (f 0+sumF n (fun i => f i.succ))+(g 0+sumF n (fun i => g i.succ))
    rw [sum_add]
    cnna27_ring

theorem sum_mul {K : Type} [CRing K] (a : K) : ∀ {n} (f : Fin n → K),
    sumF n (fun i => a*f i) = a*sumF n f
  | 0, _ => (mul_zero a).symm
  | n+1, f => by
    change a*f 0 + sumF n (fun i => a*f i.succ) = a*(f 0+sumF n (fun i => f i.succ))
    rw [sum_mul, left_distrib]

theorem sum_zero {K : Type} [CSR K] : ∀ n, sumF n (fun _ => (𝟘 : K)) = 𝟘
  | 0 => rfl
  | n+1 => by
    change 𝟘 + sumF n (fun _ => 𝟘) = 𝟘
    rw [zero_add,sum_zero]

theorem sum_delta {K : Type} [CSR K] : ∀ {n} (i : Fin n) (a : K),
    sumF n (fun j => if j = i then a else 𝟘) = a
  | 0, i, _ => Fin.elim0 i
  | n+1, i, a => Fin.cases
    (by change (if (0:Fin (n+1)) = 0 then a else 𝟘) +
            sumF n (fun j => if j.succ = 0 then a else 𝟘) = a
        simp only [Fin.succ_ne_zero,ite_true,ite_false,sum_zero,add_zero])
    (fun k => by
      change (if (0:Fin (n+1)) = k.succ then a else 𝟘) +
               sumF n (fun j => if j.succ = k.succ then a else 𝟘) = a
      simp only [Ne.symm (Fin.succ_ne_zero k), Fin.succ_inj, ite_false,zero_add,sum_delta]) i

def dotF {n : Nat} (x y : Fin n → QStar) : QStar := sumF n (fun i => x i*y i)

def basisF {n : Nat} (i : Fin n) : Fin n → QStar := fun j => if j=i then 𝟙 else 𝟘

theorem dot_basis {n : Nat} (x : Fin n → QStar) (i : Fin n) :
    dotF x (basisF i) = x i := by
  unfold dotF basisF
  rw [← sum_delta i (x i)]
  congr 1
  funext j
  by_cases h : j=i
  · simp only [h,ite_true,mul_one]
  · simp only [ite_eq_right h,mul_zero]

def B {n : Nat} (p : QStar) (x y : Fin (n+1) → QStar) : QStar :=
  x 0*y 0 + p*dotF (fun i => x i.succ) (fun i => y i.succ)

def Q {n : Nat} (p : QStar) (x : Fin (n+1) → QStar) : QStar := B p x x

private theorem dot_symm {n} (x y : Fin n → QStar) : dotF x y = dotF y x :=
  congrArg (sumF n) (funext fun i => mul_comm (x i) (y i))

private theorem bsymm {n} (p : QStar) (x y : Fin (n+1) → QStar) : B p x y = B p y x := by
  unfold B
  rw [dot_symm (fun _i => x (Fin.succ _i)),mul_comm (x 0)]

private theorem badd {n} (p : QStar) (x y z : Fin (n+1) → QStar) :
    B p x (fun i => y i+z i) = B p x y + B p x z := by
  unfold B dotF
  simp only [left_distrib,sum_add]
  exact (fun a b c d : QStar => show (a+b)+(c+d) = (a+c)+(b+d) by cnna27_ring) _ _ _ _

private theorem polar {n} (p : QStar) (x y : Fin (n+1) → QStar) :
    Q p (fun i => x i + y i) = Q p x + Q p y + (𝟙+𝟙)*B p x y := by
  unfold Q
  rw [badd,bsymm p (fun i => x i+y i) x,bsymm p (fun i => x i+y i) y,badd,badd,bsymm p y x]
  cnna27_ring

structure Composition (n : Nat) (p : QStar) where
  mul : (Fin (n+1) → QStar) → (Fin (n+1) → QStar) → Fin (n+1) → QStar
  oneLeft : ∀ x, mul (basisF 0) x = x
  oneRight : ∀ x, mul x (basisF 0) = x
  addLeft : ∀ x y z, mul (fun i => x i+y i) z = fun i => mul x z i+mul y z i
  addRight : ∀ x y z, mul x (fun i => y i+z i) = fun i => mul x y i+mul x z i
  multi : ∀ x y, Q p (mul x y) = Q p x * Q p y

private theorem bunit {n : Nat} (p : QStar) (x : Fin (n+1) → QStar) :
    B p x (basisF 0) = x 0 := by
  unfold B dotF basisF
  simp only [Fin.succ_ne_zero,ite_true,ite_false,mul_one,mul_zero,sum_zero,add_zero]

private theorem bmode {n : Nat} (p : QStar) (x : Fin (n+1) → QStar) (i : Fin n) :
    B p x (basisF i.succ) = p * x i.succ := by
  unfold B
  have he : (fun j : Fin n => basisF i.succ j.succ) = basisF i := by
    funext j
    simp only [basisF,Fin.succ_inj]
  rw [he,dot_basis]
  have h : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  simp only [basisF,ite_eq_right h,mul_zero,zero_add]

abbrev uF {n : Nat} : Fin ((n+1)+1) → QStar := basisF ((0 : Fin (n+1)).succ)

private theorem qOne {n} (p : QStar) : Q p (basisF (0 : Fin (n+1))) = 𝟙 := bunit p _

private theorem qU {n} (p : QStar) : Q p (uF (n := n)) = p := by
  unfold Q
  rw [bmode]
  exact mul_one _

private theorem qOneU {n} (p : QStar) :
    Q p (fun i => basisF 0 i + uF (n := n) i) = 𝟙+p := by
  rw [polar,qOne,qU,bsymm,bunit]
  change 𝟙+p+(𝟙+𝟙)*(if (0:Fin (n+2))=(0:Fin (n+1)).succ then 𝟙 else 𝟘) = _
  rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero _)),mul_zero,add_zero]

private theorem twice_cancel {a b : QStar} (h : (𝟙+𝟙)*a = (𝟙+𝟙)*b) : a=b :=
  TField.mul_left_cancel' LocalStar.two_ne_zero' h

private theorem skew_d {n} {p : QStar} (c : Composition (n+1) p) (x : Fin (n+2) → QStar) :
    B p x (c.mul uF x) = 𝟘 := by
  have h := c.multi (fun i => basisF 0 i + uF i) x
  rw [c.addLeft,c.oneLeft,qOneU,polar,c.multi,qU] at h
  apply twice_cancel
  calc
    _ = (Q p x + p*Q p x + (𝟙+𝟙)*B p x (c.mul uF x)) + -(Q p x+p*Q p x) := by cnna27_ring
    _ = (𝟙+p)*Q p x + -(Q p x+p*Q p x) := by rw [h]
    _ = _ := by cnna27_ring

theorem skew_mul {n} {p : QStar} (c : Composition (n+1) p) (x y : Fin (n+2) → QStar) :
    B p x (c.mul uF y) = -B p y (c.mul uF x) := by
  have h := skew_d c (fun i => x i+y i)
  rw [c.addRight,badd,bsymm p (fun i => x i+y i) (c.mul uF x),
      bsymm p (fun i => x i+y i) (c.mul uF y),badd,badd,
      bsymm p (c.mul uF x) x,bsymm p (c.mul uF x) y,
      bsymm p (c.mul uF y) x,bsymm p (c.mul uF y) y,skew_d,skew_d] at h
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  simpa only [zero_add,add_zero] using h

theorem scaled_mul {n} {p : QStar} (c : Composition (n+1) p) (x y : Fin (n+2) → QStar) :
    B p (c.mul uF x) (c.mul uF y) = p*B p x y := by
  have h := c.multi uF (fun i => x i+y i)
  rw [c.addRight,qU,polar,polar,c.multi,c.multi,qU] at h
  apply twice_cancel
  calc
    _ = (p*Q p x+p*Q p y+(𝟙+𝟙)*B p (c.mul uF x) (c.mul uF y)) +
      -(p*Q p x+p*Q p y) := by cnna27_ring
    _ = p*(Q p x+Q p y+(𝟙+𝟙)*B p x y) + -(p*Q p x+p*Q p y) := by rw [h]
    _ = _ := by cnna27_ring

abbrev rest {n} (i : Fin n) : Fin (n+2) := i.succ.succ

def A {n} {p : QStar} (c : Composition (n+1) p) (i j : Fin n) : QStar :=
  c.mul uF (basisF (rest j)) (rest i)

private theorem colsZero {n} {p : QStar} (c : Composition (n+1) p) (j : Fin n) :
    c.mul uF (basisF (rest j)) 0 = 𝟘 := by
  have h := skew_mul c (basisF 0) (basisF (rest j))
  rw [c.oneRight,bsymm p (basisF 0),bunit,bmode] at h
  have hj : (0 : Fin (n+1)).succ ≠ rest j := fun z => Fin.succ_ne_zero j ((Fin.succ_inj.mp z).symm)
  simp only [basisF,ite_eq_right hj,mul_zero,neg_zero] at h
  exact h

private theorem colsOne {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (n+1) p) (j : Fin n) :
    c.mul uF (basisF (rest j)) ((0 : Fin (n+1)).succ) = 𝟘 := by
  have h := scaled_mul c (basisF (rest j)) (basisF 0)
  rw [c.oneRight,bmode,bunit] at h
  have hj : (0 : Fin (n+2)) ≠ rest j := Ne.symm (Fin.succ_ne_zero _)
  simp only [basisF,ite_eq_right hj] at h
  exact mul_left_cancel' hp h

theorem a_skew {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (n+1) p) (i j : Fin n) :
    A c i j = -A c j i := by
  have h := skew_mul c (basisF (rest i)) (basisF (rest j))
  rw [bsymm p (basisF (rest i)),bsymm p (basisF (rest j)),bmode,bmode,← mul_neg] at h
  exact mul_left_cancel' hp h

theorem a_gram {n} {p : QStar} (hp : p ≠ 𝟘) (c : Composition (n+1) p) (i j : Fin n) :
    dotF (fun k => A c k i) (fun k => A c k j) = if i=j then p else 𝟘 := by
  have h := scaled_mul c (basisF (rest i)) (basisF (rest j))
  rw [bmode] at h
  unfold B dotF at h
  dsimp only [sumF] at h
  rw [colsZero c i,colsZero c j,colsOne hp c i,colsOne hp c j] at h
  simp only [zero_mul,zero_add,basisF,rest,Fin.succ_inj] at h
  apply mul_left_cancel' hp
  refine h.trans ?_
  by_cases e : i=j
  · rw [ite_eq_left e.symm,ite_eq_left e,mul_one]
  · simp only [ite_eq_right (Ne.symm e),ite_eq_right e,mul_zero]

end LocalStar.CNNA27
