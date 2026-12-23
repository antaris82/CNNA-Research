import RotorVisits
import LagCesaro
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

def pad := s (s (s u))

private theorem ceiling_half (x δ : F) (hx : 𝟘 ≤ x) (hδ : 𝟘 < δ)
    (n : TreeN) (hn : x ≤ num n*H) :
    ∃ m : TreeN, L m n ∧ x ≤ num m*H ∧ num m*H ≤ x+δ+H := by
  induction n with
  | nil =>
    have h := TreeR.add_le_add_right x (TreeR.le_of_lt hδ)
    rw [zero_add,add_comm δ] at h
    have hu := TreeR.add_le_add h (TreeR.le_of_lt c109_half_pos)
    rw [add_zero] at hu
    refine ⟨o,TreeN.le_refl _,hn,?_⟩
    change 𝟘*H ≤ _
    rw [zero_mul]
    exact TreeR.le_trans hx hu
  | cons c n ih =>
    cases c
    have ht := TreeR.add_lt_add_right x hδ
    rw [zero_add,add_comm δ] at ht
    rcases TreeR.lt_cotrans (num n*H) ht with h|h
    · obtain ⟨m,hm,hl,hr⟩ := ih (TreeR.le_of_lt h)
      exact ⟨m,TreeN.le_trans hm (TreeN.le_succ n),hl,hr⟩
    · refine ⟨s n,TreeN.le_refl _,hn,?_⟩
      rw [CNNA.PaperELag.next_num,right_distrib,one_mul]
      exact TreeR.add_le_add_right H (TreeR.le_of_lt h)

private theorem reach {m k : TreeN} (hm : L m (k+pad)) :
    ∃ l j, L k j ∧ L j (k+pad) ∧ j=m+(l+l) := by
  rcases TreeN.le_or_lt k m with h|h
  · exact ⟨o,m,h,hm,(TreeN.add_zero _).symm⟩
  obtain ⟨d,hk⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
  obtain ⟨l,hl|hl⟩ := CNNA.PaperELag.parity d
  · exact ⟨l,k,TreeN.le_refl _,TreeN.le_add k _,by rw [hk,hl]⟩
  refine ⟨s l,s k,TreeN.le_succ _,?_,?_⟩
  · rw [← TreeN.add_one k]
    exact TreeN.add_le_add_left _ (TreeN.le_trans (TreeN.le_succ _)
      (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)))
  · rw [hk,hl,TreeN.succ_add l,TreeN.add_succ l,TreeN.add_succ m,TreeN.add_succ m,TreeN.add_succ m]

theorem half_grid {k : TreeN} {d δ : F} (hk : L u k) (hd : 𝟘 ≤ d)
    (hu : d ≤ acc false ideal k) (he : 𝟘 < δ) (he1 : δ+δ ≤ 𝟙) :
    ∃ (m l b : TreeN), L k (s b) ∧ L (s b) (k+pad) ∧
      num (s b)*H = num m*H + num l ∧ d+(δ+δ) ≤ num m*H ∧ num m*H ≤ d+(δ+δ+δ)+H := by
  have hc := (potential_change false ideal k).1
  rw [ideal_unit] at hc
  have hh := TreeR.le_trans hc (TreeR.le_of_lt (change_strict _ TreeR.zero_lt_one))
  rw [endpoints,ideal_unit,mul_one] at hu
  have hv := TreeR.le_trans hu (TreeR.add_le_add_left _ hh)
  have hl := TreeR.add_le_add hv he1
  have hp : num (k+pad)*H = halfMeasure k + 𝟙 + 𝟙 := by
    have h : num (s (s u))*H = 𝟙+H := by
      rw [CNNA.PaperELag.next_num,CNNA.PaperELag.next_num,TreeR.natR_one,
        right_distrib,one_mul,right_distrib,one_mul,c109_half_double]
    rw [TreeR.natR_add,right_distrib,pad,CNNA.PaperELag.next_num,right_distrib (num (s (s u))),
      h,one_mul,add_assoc 𝟙,c109_half_double,← add_assoc]
    rfl
  have hpos := TreeR.add_le_add hd (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he))
  rw [zero_add] at hpos
  obtain ⟨m,hm,h₁,h₂⟩ := ceiling_half _ _ hpos he (k+pad) (by rw [hp];exact hl)
  obtain ⟨l,j,hkj,hjp,hj⟩ := reach hm
  obtain ⟨b,hb⟩ := TreeN.exists_of_lt (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ o)
    (TreeN.le_trans hk hkj))
  rw [TreeN.zero_add] at hb
  refine ⟨m,l,b,by rw [← hb]; exact hkj,by rw [← hb]; exact hjp,?_,h₁,?_⟩
  · rw [← hb,hj,TreeR.natR_add,TreeR.natR_add,right_distrib,mul_comm (num l+num l),half_cancel]
  · rwa [← add_assoc d (δ+δ)]

end CNNA.PaperESweep
