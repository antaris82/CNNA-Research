import RotorBound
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
local notation "twoQ" => ((𝟙 : QStar)+𝟙)
local notation "fourQ" => (twoQ+twoQ)
local notation "tri" => (twoQ+𝟙)
local notation "rt" => r162SqrtSevenReal
private theorem sqrt_high : rt ≤ ofQ tri := by
  have he : 𝟘 ≤ eval (tri,-𝟙) :=
    of_decide_eq_true (inst := decideNonneg _) (by decide +kernel)
  change 𝟘 ≤ ofQ tri + ofQ (-𝟙) * rt at he
  rw [ofQ_neg,ofQ_one,neg_mul,one_mul] at he
  have hg := TreeR.add_le_add_right rt he
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hg

private theorem cut : 𝟙 + cl104C o = Q := by
  have hc : cl104C o = ofQ phaseC := binary_first
  rw [hc,phaseC,ofQ_neg,← ofQ_one,← quarter_complement,ofQ_add,add_assoc,add_neg_cancel,add_zero]

private theorem half_room : cl104C o + cl104C o ≤ S*(-H) := by
  rw [mul_neg]
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) sqrt_high
  rw [mul_comm H S] at hl
  refine TreeR.le_trans ?_ (TreeR.neg_le_neg hl)
  have hc : cl104C o = ofQ phaseC := binary_first
  rw [hc,← ofQ_add,c109Half,← ofQ_mul,← ofQ_neg]
  apply ofQ_le_ofQ
  decide +kernel

private theorem left_limit {n : TreeN} (h : margin (s n) ≤ 𝟘) : Q ≤ 𝟙 + v n := by
  change Stereo.dev (s n) ≤ 𝟘 at h
  rw [← Stereo.shift_eq] at h
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) h
  rw [ElasticPort.summed,mul_zero] at hm
  have ht := TreeR.add_le_add_right (v n) hm
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ht
  rw [← cut]
  exact TreeR.add_le_add_left 𝟙 ht

private theorem right_limit {n : TreeN} (h : -H ≤ margin (s n)) : Q ≤ 𝟙 + -(v n) := by
  change -H ≤ Stereo.dev (s n) at h
  rw [← Stereo.shift_eq] at h
  have hm := TreeR.le_trans half_room
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) h)
  rw [ElasticPort.summed] at hm
  have ht := TreeR.add_le_add_left (-(cl104C o)) hm
  rw [← add_assoc,← add_assoc,neg_add_cancel,zero_add,zero_add] at ht
  rw [← cut]
  exact TreeR.add_le_add_left 𝟙 ht

theorem finite_test (f : TreeN → F) {a b : F} (h : a < b) (J : TreeN) :
    (∃ j, L j J ∧ a ≤ f j) ∨ ∀ j, L j J → f j ≤ b := by
  have one (j) : a ≤ f j ∨ f j ≤ b := by
    rcases TreeR.lt_cotrans (f j) h with t|t
    · exact Or.inl (TreeR.le_of_lt t)
    · exact Or.inr (TreeR.le_of_lt t)
  induction J with
  | nil =>
    rcases one o with t|t
    · exact Or.inl ⟨o,TreeN.le_refl _,t⟩
    · exact Or.inr (fun j hj => by rw [TreeN.le_antisymm hj (TreeN.zero_le _)]; exact t)
  | cons d n ih =>
    cases d
    rcases ih with ⟨j,hj,hf⟩|hl
    · exact Or.inl ⟨j,TreeN.le_trans hj (TreeN.le_succ n),hf⟩
    rcases one (s n) with t|t
    · exact Or.inl ⟨s n,TreeN.le_refl _,t⟩
    right
    intro j hj
    rcases TreeN.eq_or_lt_of_le hj with e|e
    · rw [e]; exact t
    · exact hl j (TreeN.le_of_lt_succ e)

def Visits (p J : TreeN) (δ : F) := ∀ k : TreeN,
  (∃ j, L j J ∧ margin (s k+j*p) ≤ -H+δ) ∧
  (∃ j, L j J ∧ -δ ≤ margin (s k+j*p))

theorem both_sides {p : TreeN} {δ : F} (hd : 𝟘 < δ)
    (h : 𝟙 + -(z p).1 ≤ ofQ (eps (K := QStar) seven))
    (hg : 𝟘 < 𝟙 + -(z (p+p)).1) : ∃ J, Visits p J δ := by
  obtain ⟨J,HJ⟩ := sweep_budget p h hg
  refine ⟨J,?_⟩
  intro k
  let r := fun j => M (z (k+j*p)) (z (s (k+j*p)))
  have hr (j) : r173RotationUnit (r j) := by
    change r173RotationNorm (r j) = 𝟙
    have ha (n : TreeN) : r173RotationNorm (z n) = 𝟙 := phase_unit apparatus.out _
    unfold r
    rw [r173Rotation_norm_mul,ha,ha,one_mul]
  constructor
  · have hb := ltplus (TreeR.le_refl (-H)) hd
    rw [add_zero] at hb
    rcases finite_test (fun j => -(margin (s k+j*p))) (strictneg hb) J with ⟨j,hj,hv⟩|hno
    · have hl := negative hv
      rw [neg_neg,neg_neg] at hl
      exact ⟨j,hj,hl⟩
    exfalso
    apply HJ (fun j => (-(r j).1,-(r j).2))
    · intro j
      change -(r j).1 * -(r j).1 + -(r j).2 * -(r j).2 = 𝟙
      rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
      exact hr j
    · intro j
      have e : r (s j) = M (z (p+p)) (r j) := znext k p j
      rw [e]
      unfold r173RotationMul
      dsimp only
      rw [neg_add,neg_add,mul_neg,mul_neg,mul_neg,mul_neg]
    · intro j hj
      have hl := negative (hno j hj)
      rw [neg_neg,neg_neg,TreeN.succ_add] at hl
      exact right_limit hl
  · have hb := strictneg hd
    rw [neg_zero] at hb
    rcases finite_test (fun j => margin (s k+j*p)) hb J with hv|hno
    · exact hv
    exfalso
    apply HJ r hr (znext k p)
    intro j hj
    have hl := hno j hj
    rw [TreeN.succ_add] at hl
    exact left_limit hl

end CNNA.PaperESweep
