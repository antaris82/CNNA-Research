import RotorVisits
import SmallReturn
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
open CNNA.PaperEEmpty ReturnStep

theorem sampler {δ : F} (hd : 𝟘 < δ) :
    ∃ p J : TreeN, Visits (p+p) J δ ∧
      ∀ k, margin (k+(p+p)) ≤ margin k + δ := by
  have hs : 𝟘 < ofQ (eps (K := QStar) seven) := by
    rw [← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (eps_pos _)
  obtain ⟨a,ha,ha₁,ha₂⟩ := CNNA.PaperECalibration.shrink hd hs
  obtain ⟨e,he,he₁,_⟩ := CNNA.PaperECalibration.shrink ha ha
  obtain ⟨p,hp,hx,hy⟩ := small_return e he
  have h₁ := hx.negate.2
  rw [neg_add,neg_neg,add_comm] at h₁
  have ep := TreeR.add_le_add (TreeR.le_of_lt he₁) (TreeR.le_of_lt he₁)
  have h₂ := TreeR.le_trans (twice p e h₁) (TreeR.le_trans ep (TreeR.le_of_lt ha₂))
  have h₃ := TreeN.lt_of_lt_of_le hp (TreeN.le_add p p)
  obtain ⟨J,HJ⟩ := both_sides hd h₂
    (strict_first (TreeN.lt_of_lt_of_le h₃ (TreeN.le_add (p+p) (p+p))))
  refine ⟨p,J,HJ,?_⟩
  intro k
  have step (n) : margin (n+p) ≤ margin n + (e+e) :=
    (Stereo.shift_bound n p e h₁ hy.2 hy.negate.2).1
  rw [← TreeN.add_assoc]
  refine TreeR.le_trans (step (k+p)) (TreeR.le_trans (TreeR.add_le_add_right _ (step k)) ?_)
  rw [add_assoc]
  exact TreeR.add_le_add_left _ (TreeR.le_trans ep (TreeR.le_of_lt ha₁))

theorem cross (f : TreeN → F) {δ : F} (hd : 𝟘 < δ)
    (step : ∀ j, f (s j) ≤ f j + δ) (h : f o ≤ (δ+δ)+(δ+δ)) (n : TreeN) (g : δ ≤ f n) :
    ∃ j, L j n ∧ δ ≤ f j ∧ f j ≤ (δ+δ)+(δ+δ) := by
  have h₁ := TreeR.add_lt_add_right δ hd
  rw [zero_add] at h₁
  have h₂ := TreeR.le_of_lt h₁
  induction n with
  | nil => exact ⟨o, TreeN.le_refl _,g,h⟩
  | cons d n ih =>
    cases d
    rcases TreeR.lt_cotrans (f n) h₁ with ha|hb
    · obtain ⟨j,hj,hv⟩ := ih (TreeR.le_of_lt ha)
      exact ⟨j,TreeN.le_trans hj (TreeN.le_succ n),hv⟩
    · exact ⟨s n,TreeN.le_refl _,g,TreeR.le_trans (step n)
        (TreeR.add_le_add (TreeR.le_of_lt hb) h₂)⟩

theorem traversal {δ d x : F} {p J : TreeN} (hd : 𝟘 < δ)
    (hs : Visits p J δ) (st : ∀ k, margin (k+p) ≤ margin k + δ)
    (hl : d+(δ+δ) ≤ x) (hu : x ≤ d+(δ+δ+δ)+H) (b : TreeN) :
    ∃ j : TreeN, L j (J+J) ∧ δ ≤ x+margin (s b+j*p)+ -d ∧
      x+margin (s b+j*p)+ -d ≤ δ+δ+(δ+δ) := by
  obtain ⟨i,hi,hi'⟩ := (hs b).1
  let f := fun j => x+margin (s (b+i*p)+j*p)+ -d
  have low : f o ≤ δ+δ+(δ+δ) := by
    unfold f
    rw [TreeN.zero_mul,TreeN.add_zero,← TreeN.succ_add]
    apply suble.mpr
    have hh := TreeR.add_le_add hu hi'
    rw [← add_assoc,add_assoc _ H (-H),add_neg_cancel,add_zero,add_assoc d,add_assoc (δ+δ),add_comm d] at hh
    exact hh
  have step (j) : f (s j) ≤ f j + δ := by
    unfold f
    rw [TreeN.succ_mul,TreeN.add_comm p,← TreeN.add_assoc,add_right_comm _ (-d) δ,
      add_assoc x _ δ]
    exact TreeR.add_le_add_right _ (TreeR.add_le_add_left _ (st _))
  obtain ⟨n,hn,hn'⟩ := (hs (b+i*p)).2
  have high : δ ≤ f n := by
    have hh := TreeR.add_le_add_right (-d) (TreeR.add_le_add hl hn')
    rw [add_assoc d,add_assoc δ δ,add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add] at hh
    exact hh
  obtain ⟨j,hj,hv⟩ := cross f hd step low n high
  refine ⟨i+j,TreeN.le_trans (TreeN.add_le_add_right j hi)
    (TreeN.add_le_add_left J (TreeN.le_trans hj hn)),?_⟩
  rw [TreeN.right_distrib,← TreeN.add_assoc,TreeN.succ_add]
  exact hv

end CNNA.PaperESweep
