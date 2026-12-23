import Traversal
import HalfGrid
import FiniteEmpty
import ActualReturns
import SampledBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.PaperECalibration CNNA.IntrinsicCounter
namespace CNNA.PaperESweep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "Q" => (ofQ quarterQ)
local notation "T" => ((𝟙 : F)+𝟙)
local notation "num" => (TreeR.natR : TreeN → F)
local notation "H" => c109Half
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "S" => r162SqrtSevenReal
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperEEmpty CNNA.PaperEActivation ReturnStep
local notation "P" => CNNA.PaperEActivation.price

theorem stride_scale {K : F} (hg : 𝟙 ≤ K*P) :
    ∃ δ : F, 𝟘 < δ ∧ δ+δ ≤ 𝟙 ∧ ∀ v, v ≤ δ+δ+(δ+δ) → K*(P*v)+K*(P*v) < 𝟙 := by
  have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  obtain ⟨a,ha⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart _ 𝟘)
  have hu : 𝟘 < a := c109_pos_of_mul_pos hp (by rw [mul_comm,ha]; exact TreeR.zero_lt_one)
  obtain ⟨b,hb,hb',_⟩ := CNNA.PaperECalibration.shrink hu hu
  obtain ⟨c,hc,hc',_⟩ := CNNA.PaperECalibration.shrink hb hb
  obtain ⟨e,he,he',he1⟩ := CNNA.PaperECalibration.shrink hc (TreeR.zero_lt_one (K:=QStar))
  refine ⟨e,he,TreeR.le_of_lt he1,?_⟩
  intro v hv
  have hu' := TreeR.le_trans hv (TreeR.le_trans
    (TreeR.add_le_add (TreeR.le_of_lt he') (TreeR.le_of_lt he')) (TreeR.le_of_lt hc'))
  have hh := TreeR.mul_lt_mul_of_pos_left hp (TreeR.lt_of_le_of_lt (TreeR.add_le_add hu' hu') hb')
  rwa [ha,left_distrib (K*P),mul_assoc K] at hh

theorem cover_all {K : F} (hg : 𝟙 ≤ K*P) :
    ∃ (B : TreeN) (δ : F), 𝟘 < δ ∧ ∀ n N, L u n → Covers K δ B n N := by
  obtain ⟨δ,hd,h₁,h₂⟩ := stride_scale hg
  obtain ⟨p,J,hs,st⟩ := sampler hd
  refine ⟨pad+(J+J)*(p+p),δ,hd,?_⟩
  intro n N hn k d hk _ hx hu
  obtain ⟨m,l,b,hl,hb,hm,hlx,hux⟩ := half_grid (TreeN.le_trans hn hk) hx hu hd h₁
  obtain ⟨j,hj,hv,hv'⟩ := traversal hd hs st hlx hux b
  let i := s b + j*(p+p)
  refine ⟨i,l+j*p,_,TreeN.le_trans hl (TreeN.le_add _ _),?_,?_,hv,h₂ _ hv'⟩
  · rw [← TreeN.add_assoc]
    exact TreeN.le_trans (TreeN.add_le_add_right _ hb)
      (TreeN.add_le_add_left _ (TreeN.mul_le_mul_right _ hj))
  · have eq : num i*H = num m*H + num (l+j*p) := by
      unfold i
      rw [TreeN.left_distrib,TreeR.natR_add,right_distrib,hm,TreeR.natR_add,
        right_distrib,← left_distrib (num (j*p)),c109_half_double,mul_one,
        TreeR.natR_add,add_assoc]
    have hi : acc false ideal i = num i*H + margin i := by
      rw [← one_mul (acc false ideal i),← direct,line,phaseLine,one_mul,one_mul]
    rw [hi,eq]
    let r := PE.var o
    let x := PE.var u
    let y := PE.var TreeN.two
    let z' := PE.var (s TreeN.two)
    exact polyCheck_sound (lookup [num m*H,num (l+j*p),margin i,d])
      (show polyCheck ((r+x)+y) ((z'+x)+((r+y)+ -z')) = true from by decide +kernel)

theorem uniform_budget {K : F} (hg : 𝟙 ≤ K*P) :
    ∃ (B h : TreeN) (δ : F), T ≤ num h*δ ∧ ∀ n N, L u n → Covers K δ B n N := by
  obtain ⟨B,δ,hd,hit⟩ := cover_all hg
  obtain ⟨d,h⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart δ 𝟘)
  obtain ⟨j,hj⟩ := TreeR.archimedean (d*T)
  have hc := TreeR.mul_lt_mul_of_pos_left hd hj
  rw [← mul_assoc,h,one_mul,mul_comm δ] at hc
  exact ⟨B,j,δ,TreeR.le_of_lt hc,hit⟩

end CNNA.PaperESweep
