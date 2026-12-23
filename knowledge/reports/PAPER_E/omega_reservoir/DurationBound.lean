import WeakTrain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_unit denominator recip recip_spec)
open CNNA.SixArm (Site)
open CNNA.LoadedContact CNNA.WeakTrain

namespace CNNA.DurationBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "E" => omegaHaarCompletion_energy
local notation "I" => (natR (K := QStar))
local infix:50 " ≤ₚ " => TreeN.PathLE

def four : F := (𝟙+𝟙)+(𝟙+𝟙)

def gap (z w : C) : C := (z.1 + -w.1,z.2 + -w.2)

private def plus (z w : C) : C := (z.1+w.1,z.2+w.2)

private def cross (z w : C) : F :=
    (z.1*w.1 + z.1*w.1) + (z.2*w.2 + z.2*w.2)

private theorem nn (z : C) : 𝟘 ≤ D z := by
    have hu := TreeR.add_le_add (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)
    rwa [zero_add] at hu

private theorem double (x y : F) : x*y+x*y ≤ x*x+y*y := by
    have h := TreeR.add_le_add_left (x*y+x*y) (omegaReal_square_nonneg (x + -y))
    have he : x*y+x*y + (x + -y)*(x + -y) = x*x+y*y := by
        let a := PE.var o
        let b := PE.var (s o)
        exact polyCheck_sound (lookup [x,y]) (show polyCheck
            (a*b+a*b+(a+ -b)*(a+ -b)) (a*a+b*b) = true from by decide +kernel)
    rwa [add_zero,he] at h

private theorem young (z w : C) : cross z w ≤ D z + D w := by
    have h := TreeR.add_le_add (double z.1 w.1) (double z.2 w.2)
    rw [add_add_add_comm (z.1*z.1)] at h
    exact h

private theorem cross_plus (z w v : C) :
        cross (plus z w) v = cross z v + cross w v := by
    unfold cross plus
    simp only [right_distrib,add_assoc,add_comm,add_left_comm]

private theorem norm_plus (z w : C) :
        D (plus z w) = D z + D w + cross z w := by
    unfold r173RotationNorm plus cross
    simp only [left_distrib,mul_comm,add_assoc,add_comm,add_left_comm]

private theorem chord_identity (z : C) (h : r173RotationUnit z) :
        D (gap z U) = (𝟙 + -z.1) + (𝟙 + -z.1) := by
    let x := PE.var o
    let y := PE.var (s o)
    have hh : D (gap z U) = (D z + -z.1) + (𝟙 + -z.1) :=
        polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
            ((x+ -PE.one)*(x+ -PE.one)+(y+ -PE.zero)*(y+ -PE.zero))
            ((x*x+y*y+ -x)+(PE.one+ -x)) = true from by decide +kernel)
    rw [hh,show D z = 𝟙 from h]

theorem chord_exact (a : F) :
        D (gap (turn a) U) * (𝟙+a*a) = four * (a*a) := by
    have hd : (𝟙 + -(turn a).1) * (𝟙+a*a) = a*a + a*a := by
        change (𝟙 + -((𝟙 + -(a*a))*recip a)) * denominator a = _
        rw [right_distrib,one_mul,neg_mul,mul_assoc,mul_comm (recip a),recip_spec,mul_one,
            denominator,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
    rw [chord_identity _ (turn_unit a),right_distrib,hd,four,right_distrib,right_distrib,one_mul]

private theorem translate (u z : C) : gap (M u z) z = M (gap u U) z := by
    unfold gap r173RotationMul r173RotationOne
    simp only [neg_zero,add_zero,right_distrib,neg_mul,one_mul,add_assoc,add_comm,add_left_comm]

theorem chord (a : F) (z : C) (h : r173RotationUnit z) :
        D (gap (M (turn a) z) z) ≤ four * (a*a) := by
    rw [translate,r173Rotation_norm_mul,show D z = 𝟙 from h,mul_one,← chord_exact]
    let d := D (gap (turn a) U)
    have he := TreeR.mul_le_mul_of_nonneg_left (nn (gap (turn a) U)) (omegaReal_square_nonneg a)
    have hh := TreeR.add_le_add_left d he
    rw [left_distrib,mul_one]
    rwa [mul_zero,add_zero] at hh

private def Estimate (z : C) (t q : F) : Prop :=
    D z ≤ t*q ∧ ∀ w : C, cross z w ≤ q + t*D w

private theorem extend (z v : C) (t q r : F) (ht : 𝟘 ≤ t)
        (h : Estimate z t q) (hv : D v ≤ r) :
        Estimate (plus z v) (𝟙+t) (r+q) := by
    constructor
    · have h₀ := TreeR.le_trans (h.2 v)
          (TreeR.add_le_add_left q (TreeR.mul_le_mul_of_nonneg_left ht hv))
      have hh := TreeR.add_le_add (TreeR.add_le_add h.1 hv) h₀
      rw [norm_plus]
      apply TreeR.le_trans hh
      have he : t*q+r+(q+t*r) = (𝟙+t)*(r+q) := by
          simp only [right_distrib,left_distrib,one_mul,add_assoc,add_comm,add_left_comm]
      rw [he]
      exact TreeR.le_refl _
    · intro w
      have h₀ := TreeR.le_trans (young v w) (TreeR.add_le_add_right _ hv)
      have hh := TreeR.add_le_add (h.2 w) h₀
      rw [cross_plus]
      apply TreeR.le_trans hh
      rw [add_add_add_comm,add_comm q r,add_comm (t*D w),right_distrib,one_mul]
      exact TreeR.le_refl _

private theorem shift (x y : C) :
        gap y U = plus (gap x U) (gap y x) := by
    have h (u v w : F) : v + -w = (u + -w) + (v + -u) := by
        rw [add_comm u,add_assoc,add_left_comm u,add_neg_cancel,add_zero,add_comm]
    exact Prod.ext (h x.1 y.1 U.1) (h x.2 y.2 U.2)

variable (p : N) (c : Site) (b d : TreeN) (f : TreeN → F) (n : TreeN)

def state (j : TreeN) : C :=
    meter p c (orbit p c b (start p c 𝟙 d f n) (s (d+j)))

local notation "z" => state p c b d f n
local notation "priceOf" => (fun j => E p (train p c d f j))

theorem state_zero : z o = U := by
    unfold state
    rw [TreeN.add_zero,waiting p c b d f 𝟙 n _ (TreeN.le_refl _)]
    rfl

theorem state_step (j : TreeN) (hj : TreeN.PathLT j n) :
        z (s j) = M (turn (f j)) (z j) := by
    unfold state
    rw [TreeN.add_succ,history,(WeakTrain.init p c d f 𝟙 n).2.1,one_mul,WeakTrain.incoming,
        inside p c d f n j hj]

private theorem partial_bound (m : TreeN) (hm : m ≤ₚ n) :
        r173RotationUnit (z m) ∧ Estimate (gap (z m) U) (I m) (four * priceOf m) := by
    induction m with
    | nil =>
        change r173RotationUnit (z o) ∧ Estimate (gap (z o) U) (I o)
            (four * E p (omegaHaarCompletion_zero p))
        rw [state_zero,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,mul_zero]
        refine ⟨r173Rotation_one_unit,?_,?_⟩
        · simp only [gap,r173RotationNorm,add_neg_cancel,zero_add,mul_zero]
          exact TreeR.le_refl _
        · intro w
          have h : I o = 𝟘 := ofQ_zero
          simp only [gap,cross,add_neg_cancel,zero_mul,zero_add,h]
          exact TreeR.le_refl _
    | cons j m ih =>
        cases j
        have hlt : TreeN.PathLT m n := TreeN.lt_of_succ_le hm
        obtain ⟨hu,he⟩ := ih (TreeN.le_of_lt hlt)
        change r173RotationUnit (z (s m)) ∧ Estimate (gap (z (s m)) U) (I (s m))
            (four * E p (train p c d f (s m)))
        have hN : I (s m) = 𝟙 + I m := by
            change ofQ ((𝟙 : QStar) + natCast m) = _
            rw [ofQ_add,ofQ_one]
            rfl
        have hv : D (gap (z (s m)) (z m)) ≤ four * (f m*f m) := by
            rw [state_step p c b d f n m hlt]
            exact chord _ _ hu
        constructor
        · rw [state_step p c b d f n m hlt]
          exact r173Rotation_mul_unit _ _ (turn_unit _) hu
        · rw [shift (z m) (z (s m)),hN,price,left_distrib]
          exact extend _ _ _ _ _ (TreeR.ofQ_le_ofQ (natCast_nonneg m)) he hv

theorem displacement :
        D (gap (z n) U) ≤ four * I n * E p (train p c d f n) := by
    have h := (partial_bound p c b d f n n (TreeN.le_refl _)).2.1
    rw [mul_comm four,mul_assoc]
    exact h

theorem complete (h : (z n).2*(z n).2 = 𝟙) :
        (𝟙:F)+𝟙 ≤ four * I n * E p (train p c d f n) := by
    have hu : D (z n) = 𝟙 := (partial_bound p c b d f n n (TreeN.le_refl _)).1
    unfold r173RotationNorm at hu
    rw [h] at hu
    have he : (z n).1*(z n).1 = 𝟘 := add_right_cancel (hu.trans (zero_add _).symm)
    have hx : (z n).1 = 𝟘 := TreeR.eq_of_not_not_eq fun hne => TreeR.mul_ne_zero' hne hne he
    have hd := displacement p c b d f n
    rwa [chord_identity _ (partial_bound p c b d f n n (TreeN.le_refl _)).1,hx,neg_zero,add_zero] at hd

theorem positive (h : (z n).2 = 𝟙) :
        (𝟙:F)+𝟙 ≤ four * I n * E p (train p c d f n) := by
    apply complete p c b d f n
    rw [h,one_mul]

end CNNA.DurationBound
