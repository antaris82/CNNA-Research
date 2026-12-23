import Rot13Hamilton

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Specialize the existing complex bilinear form to the actual spectral reflections. -/
def form (p : N) := r179ComplexForm p (axis p) (diagonal p)

theorem bilinear (p : N) (v w : C) :
    form p (plane p v) (plane p w) = M v w := by
  rw [form,r179ComplexForm,axis_plane,diagonal_plane]
  simp only [plane,r173RotationInv,port_inner,r173RotationMul,mul_neg,add_comm (v.1*w.2)]

theorem signed_test (p : N) (d : C) (x : H p) :
    P p x (test p d x) = d.1*(form p x x).1 + d.2*(form p x x).2 := by
  rw [test,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]
  rfl

theorem winding_read (p : N) (q : C) (k n : TreeN) :
    side (reading p q k n) = dilate G (form p (plane p (turn q k)) (plane p (turn q k))) := by
  rw [bilinear,reading,(NullPair.coordinates p q k n).1,(NullPair.coordinates p q k n).2]
  simp only [side,stokes,r173RotationMul,dilate,left_distrib,mul_neg,
    mul_comm (turn q k).2 (turn q k).1]

theorem test_read (p : N) (q d : C) (k n : TreeN) :
    let v := reading p q k n
    let x := plane p (turn q k)
    G*P p x (test p d x) = d.1*v.y2+d.2*v.y3 := by
  change G*P p _ _ = d.1*(side (reading p q k n)).1+d.2*(side (reading p q k n)).2
  rw [winding_read,signed_test]
  simp only [dilate,left_distrib,mul_left_comm G d.1,mul_left_comm G d.2]

private theorem scaled_square (e : F) (x : C) :
    M (dilate e x) (dilate e x) = dilate (e*e) (M x x) := by
  simp only [dilate,r173RotationMul,left_distrib,mul_neg]
  rw [mul_mul_mul_comm e x.1 e,mul_mul_mul_comm e x.2 e,
      mul_mul_mul_comm e x.2 e,mul_mul_mul_comm e x.1 e]

private theorem normalized (v : C) (h : 𝟘 < D v) :
    ∃ e : F, e ≠ 𝟘 ∧ (e*e)*D v = 𝟙 := by
  obtain ⟨x,hx⟩ := TreeR.exists_inv_of_apart (Or.inr h : RApart (D v) 𝟘)
  have hn := r84C_mul_nonneg (TreeR.le_of_lt h) (omegaReal_square_nonneg x)
  rw [← mul_assoc,hx,one_mul] at hn
  have he : r84C_sqrtR x*r84C_sqrtR x * D v = 𝟙 := by
    rw [r84C_sqrtR_square _ hn,mul_comm,hx]
  refine ⟨_,?_,he⟩
  intro hh
  rw [hh,zero_mul,zero_mul] at he
  exact TreeR.lt_irrefl _ (he ▸ (TreeR.zero_lt_one (K:=QStar)))

theorem square_rays (v w : C) (hp : 𝟘 < D v) (he : D v = D w) (hs : M v v = M w w) :
    v = w ∨ v = (-w.1,-w.2) := by
  obtain ⟨e,hn,hu⟩ := normalized v hp
  have hv : r173RotationUnit (dilate e v) := (dilate_norm e v).trans hu
  have hw : r173RotationUnit (dilate e w) := by
    change D _ = 𝟙
    rw [dilate_norm,← he,hu]
  have cancel (x y : F) (h : e*x = e*y) : x = y := by
    apply eq_of_add_neg_eq_zero
    apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
    rw [left_distrib,mul_neg,h,add_neg_cancel]
  have eq : M (dilate e v) (dilate e v) = M (dilate e w) (dilate e w) := by
    rw [scaled_square,scaled_square,hs]
  rcases (square_fibre _ _ hv hw).mp eq with g|g
  · exact Or.inl (Prod.ext (cancel _ _ (congrArg Prod.fst g)) (cancel _ _ (congrArg Prod.snd g)))
  right
  exact Prod.ext (cancel _ (-w.1) (by rw [mul_neg]; exact congrArg Prod.fst g))
    (cancel _ (-w.2) (by rw [mul_neg]; exact congrArg Prod.snd g))

end CNNA.PaperERotor
