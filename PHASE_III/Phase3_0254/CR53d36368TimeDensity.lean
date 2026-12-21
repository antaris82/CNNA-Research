import Phase3_0254.CR53d36368BankEigen
import Phase3_0254.CR53d36368OrbitPoisson

open LocalStar.SComplex
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFO6Concurrent
open CNNA.MemoryLaw CNNA.OrbitPoisson CNNA.LoopCharacters
namespace CNNA.TimeDensity

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "E" => r173RotationOne
local notation "P" => r240Powers
local notation "R" => r173RotationNorm
local notation "bar" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "I" => cnnaMemory_iter
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (p : N) (c : Ports) (b : TreeN) (t : K)
local notation "r" => nativeOutletSurvival b
local notation "X" => BankEigen.axis p c b t
local notation "F" => MemoryLaw.drive p c b t
local notation "G" => MemoryLaw.inverse p c b t

def corr (weak : Bool) (x y : V p) (z : C) (n : TreeN) : K :=
    let L := omegaChildPrefix n
    sumRL L (fun k => B p x (I p (F weak) k y) * (P z k).1) +
    sumRL L (fun k => B p x (I p (G weak) k y) * (P (bar z) k).1) + -(B p x y)

theorem powers_bar (z : C) (k : TreeN) : P (bar z) k = bar (P z k) := by
    induction k with
    | nil =>
      change E = bar E
      simp only [r173RotationInv,r173RotationOne,neg_zero]
    | cons h n ih =>
      cases h
      change M (bar z) (P (bar z) n) = bar (M z (P z n))
      rw [ih,conjugate_product]

theorem signed_term (weak minus : Bool) (z : C) (k : TreeN) :
    (P (WeightedPair.ratio b (phase (weak && minus) z)) k).1 =
      cl104Pow (BankEigen.rate b weak minus) k * (P z k).1 := by
    rw [signed_ratio,power_mul,power_real,creal_scale]
    rfl

theorem finite_corr (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (n : TreeN) :
    corr p c b t weak (X minus) (X minus) z n =
        B p (X minus) (X minus) * series b (weak && minus) z n := by
    let x := X minus
    let q := WeightedPair.ratio b (phase (weak && minus) z)
    have h (L : List TreeN) :
        sumRL L (fun k => B p x (I p (F weak) k x) * (P z k).1) =
            B p x x * (csum L (P q)).1 ∧
        sumRL L (fun k => B p x (I p (G weak) k x) * (P (bar z) k).1) =
            B p x x * (csum L (P q)).1 := by
      induction L with
      | nil =>
        change (𝟘 : K) = B p x x * 𝟘 ∧ (𝟘 : K) = B p x x * 𝟘
        rw [mul_zero]
        exact ⟨rfl,rfl⟩
      | cons k L ih =>
        rw [csum_cons]
        change _ + sumRL L _ = B p x x * ((P q k).1 + (csum L (P q)).1) ∧
          _ + sumRL L _ = B p x x * ((P q k).1 + (csum L (P q)).1)
        rw [ih.1,ih.2,left_distrib]
        dsimp only
        rw [powers_bar]
        unfold x q
        rw [BankEigen.forward p c b t ht,BankEigen.backward p c b t ht,signed_term,
            mul_comm (cl104Pow _ _) _,mul_assoc]
        exact ⟨rfl,congrArg (fun y => y + _) (mul_assoc _ _ (P z k).1)⟩
    unfold corr
    dsimp only
    rw [(h (omegaChildPrefix n)).1,(h (omegaChildPrefix n)).2]
    unfold series
    dsimp only
    rw [left_distrib,mul_neg,mul_one,left_distrib]
    rfl

theorem mixed (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (n : TreeN) :
    corr p c b t weak (X minus) (X (!minus)) z n = 𝟘 := by
    have h (L : List TreeN) :
        sumRL L (fun k => B p (X minus) (I p (F weak) k (X (!minus))) * (P z k).1) = 𝟘 ∧
        sumRL L (fun k => B p (X minus) (I p (G weak) k (X (!minus))) * (P (bar z) k).1) = 𝟘 := by
      induction L with
      | nil => exact ⟨rfl,rfl⟩
      | cons k L ih =>
        rw [sumRL,sumRL,ih.1,ih.2]
        simp only [BankEigen.orthogonal_forward p c b t ht,BankEigen.orthogonal_backward p c b t ht,
                   zero_mul,zero_add,and_self]
    unfold corr
    dsimp only
    rw [(h (omegaChildPrefix n)).1,(h (omegaChildPrefix n)).2,
        BankEigen.orthogonal p c b t ht,neg_zero,add_zero,add_zero]

def Density (weak minus : Bool) (z : C) (v : K) : Prop :=
    ConvergesTo (corr p c b t weak (X minus) (X minus) z)
      (B p (X minus) (X minus) * v)

theorem exists_positive (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (hz : r173RotationUnit z) :
    ∃ v, Density p c b t weak minus z v ∧ Law b (weak && minus) z v ∧
      𝟘 < v ∧ 𝟘 < B p (X minus) (X minus) * v := by
    obtain ⟨v,hv,hl,hp⟩ := series_limit b (weak && minus) z hz
    refine ⟨v,?_,hl,hp,TreeR.mul_pos (BankEigen.positive p c b t ht _) hp⟩
    unfold Density
    rw [funext (finite_corr p c b t ht weak minus z)]
    exact TreeR.converges_mul (omegaRealConverges_constant _) hv

theorem unique (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (v w : K)
    (hv : Density p c b t weak minus z v) (hw : Density p c b t weak minus z w) :
    v = w :=
    TreeR.mul_left_cancel_of_apart (Or.inr (BankEigen.positive p c b t ht minus))
      (TreeR.limit_unique hv hw)

theorem identify (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (hz : r173RotationUnit z) (v : K) :
    Density p c b t weak minus z v ↔ Law b (weak && minus) z v := by
    obtain ⟨w,hw,hl,_⟩ := exists_positive p c b t ht weak minus z hz
    constructor
    · intro hv
      rw [unique p c b t ht weak minus z v w hv hw]
      exact hl
    · intro hv
      have hh := TreeR.mul_left_cancel_of_apart (Or.inr (denom_positive b (weak && minus) z hz))
          (Eq.trans hv (Eq.symm hl))
      rw [hh]
      exact hw

theorem same_time_sign (ht : (𝟙+r)*t=𝟙) (weak minus : Bool) (z : C) (hz : r173RotationUnit z) (v : K) :
    Density p c b t weak minus (bar z) v ↔ Density p c b t weak minus z v := by
    rw [identify p c b t ht weak minus _ (r173Rotation_inv_unit z hz),identify p c b t ht weak minus z hz]
    rfl

theorem double_zero (x : K) (h : x = -x) : x = 𝟘 := by
    have e : x+x=𝟘 := (congrArg (fun y => x+y) h).trans (add_neg_cancel x)
    exact (half_double x).symm.trans (by rw [e,mul_zero])

theorem equal_iff (ht : (𝟙+r)*t=𝟙) (z : C) (hz : r173RotationUnit z) (v w : K)
    (hv : Density p c b t true false z v) (hw : Density p c b t true true z w) :
    v = w ↔ z.1 = 𝟘 := by
    have ha := (identify p c b t ht true false z hz v).mp hv
    have hb := (identify p c b t ht true true z hz w).mp hw
    unfold Law at ha hb
    constructor
    · intro he
      subst w
      obtain ⟨u,hu,_,hp,_⟩ := exists_positive p c b t ht true false z hz
      have e := unique p c b t ht _ _ _ _ _ hv hu
      subst u
      rw [mul_comm] at ha hb
      have hd := TreeR.mul_left_cancel_of_apart (Or.inr hp) (ha.trans hb.symm)
      change 𝟙 + r*r + -(r*z.1 + r*z.1) = 𝟙 + r*r + -((-r)*z.1 + (-r)*z.1) at hd
      rw [neg_mul,← neg_add,neg_neg] at hd
      have h₂ := double_zero (r*z.1 + r*z.1) (add_left_cancel hd).symm
      have h₁ := double_zero (r*z.1) (add_eq_zero_iff_eq_neg h₂)
      exact TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr (native_outlet_survival_interval b).1) h₁
    · intro he
      have hd : denom b (true && true) z = denom b (true && false) z := by
        unfold denom
        rw [he,mul_zero,mul_zero]
      rw [hd] at hb
      exact TreeR.mul_left_cancel_of_apart (Or.inr (denom_positive b _ z hz)) (ha.trans hb.symm)

end CNNA.TimeDensity
