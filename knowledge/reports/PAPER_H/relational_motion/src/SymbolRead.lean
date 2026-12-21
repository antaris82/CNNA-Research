import RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.ModeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "D" => r173RotationNorm
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "a" => cl104A

def leftIn (q : C) (y : F) : C := M q (𝟘,y)
def rightAmp (b : TreeN) (q x : C) : C :=
    M (I q) (cadd (creal (a b*x.1)) (cneg (M (creal (gap b)) (leftIn q x.2))))
def leftAmp (b : TreeN) (q x : C) : C :=
    M q (cadd (creal (gap b*x.1)) (M (creal (a b)) (leftIn q x.2)))
def quadrature (q z : C) : C := ((M (I q) z).2,-(M (I q) z).1)

theorem right_symbol (b : TreeN) (q x : C) (h : G q) :
        rightAmp b q x = (traceHalf b q*x.1,-(central (shift b q) (gap b) x).1) := by
    have hh : M (I q) (M (creal (gap b)) (leftIn q x.2)) = M (creal (gap b)) (𝟘,x.2) := by
        rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (I q),r173Rotation_mul_assoc,
            leftIn,JointStep.cancel_back q h]
    rw [rightAmp,cmul_add,cmul_neg,hh,r173Rotation_mul_comm (I q),creal_scale,creal_scale]
    unfold r173RotationInv r179ComplexScale cadd c106Add cneg shift traceHalf central
    dsimp only
    rw [mul_zero,neg_zero,add_zero,mul_neg,neg_add]
    simp only [mul_assoc,mul_comm x.1 q.1,mul_comm x.1 q.2]

theorem left_symbol (b : TreeN) (q x : C) (h : G q) :
        quadrature q (leftAmp b q x) = (traceHalf b q*x.2,-(central (shift b q) (gap b) x).2) := by
    unfold quadrature leftAmp
    rw [JointStep.cancel_back q h,creal_scale]
    unfold leftIn r173RotationMul cadd c106Add creal r179ComplexScale traceHalf shift central
    dsimp only
    simp only [mul_zero,zero_add,mul_neg,mul_assoc]

theorem local_eigen (b : TreeN) (q x : C) (e : F) (h : G q) :
        (rightAmp b q x = (traceHalf b q*x.1,-(e*x.1)) ∧
         quadrature q (leftAmp b q x) = (traceHalf b q*x.2,-(e*x.2))) ↔
         eigen (shift b q) (gap b) e x := by
    rw [right_symbol b q x h,left_symbol b q x h]
    constructor
    · intro he
      apply Prod.ext
      · have ht := congrArg (fun z : C => -z.2) he.1
        dsimp only at ht
        rw [neg_neg,neg_neg] at ht
        exact ht
      · have ht := congrArg (fun z : C => -z.2) he.2
        dsimp only at ht
        rw [neg_neg,neg_neg] at ht
        exact ht
    · intro he
      unfold eigen at he
      rw [he]
      exact ⟨rfl,rfl⟩

theorem coupled_motion (b : TreeN) (q x : C) (e : F) (hq : G q) (hx : G x)
        (hp : 𝟘 < e) (hm : 𝟘 < gap b)
        (hs : rightAmp b q x = (traceHalf b q*x.1,-(e*x.1)) ∧
            quadrature q (leftAmp b q x) = (traceHalf b q*x.2,-(e*x.2))) :
        traceHalf b q*traceHalf b q+e*e = 𝟙 ∧
        (e+ -gap b)*(e+gap b) = shift b q*shift b q ∧
        e*current x = shift b q ∧ e*(JointStep.plus x+ -JointStep.minus x) = gap b ∧
        ∃ g : ResponseCone.Boost, g.u*compareRate x = 𝟙+current x ∧ g.v*compareRate x = 𝟙+ -(current x) := by
    have hh := (local_eigen b q x e hq).mp hs
    have h₁ := mode_shell _ _ _ _ hh hx
    obtain ⟨h₂,h₃,_,h₄⟩ := RelativeClock.moving_mode _ _ _ _ hh hx hm hp
    rw [rate_from_ports]
    refine ⟨?_,kinetic _ _ _ h₁,h₂,h₃,h₄⟩
    rw [show e*e = shift b q*shift b q+gap b*gap b from h₁]
    exact unit_symbol b q hq

end CNNA.ModeClock
