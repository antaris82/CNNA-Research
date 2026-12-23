import Trajectory
import LagSigns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELagCoding
namespace CNNA.PaperEPilot

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Lt" => TreeN.PathLT
local notation "S" => r162SqrtSevenReal

def stimulus (k : TreeN) : F := (z k).2 * (z (s k)).2
def exactQ (k : TreeN) : QStar := ordinate k * ordinate (s k) * r162SevenQ

theorem signal_exact (k : TreeN) : stimulus k = ofQ (exactQ k) := by
  change ofQ (ordinate k) * S * (ofQ (ordinate (s k))*S) = _
  rw [← mul_assoc,mul_right_comm _ S, mul_assoc _ S S,r162SqrtSevenReal_square,
    exactQ,ofQ_mul,ofQ_mul]

theorem origin : stimulus o = 𝟘 ∧ cut o = false := by
  have he : ordinate o = 𝟘 := rfl
  refine ⟨?_,Bool.eq_false_iff.mpr (fun h => ?_)⟩
  · rw [signal_exact,exactQ,he,zero_mul,zero_mul,ofQ_zero]
  · have hh := (cut_iff o).mp h
    rw [he,zero_mul] at hh
    exact TOField.lt_irrefl _ hh

theorem positive {k : TreeN} (h : cut k = true) : 𝟘 < exactQ k :=
  TOField.mul_pos ((cut_iff k).mp h) r162SevenQ_pos

theorem nonpositive {k : TreeN} (h : cut k = false) : stimulus k ≤ 𝟘 := by
  rcases TOField.lt_or_le 𝟘 (ordinate k * ordinate (s k)) with hh|hh
  · exact False.elim (Bool.eq_false_iff.mp h ((cut_iff k).mpr hh))
  have hl := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt r162SevenQ_pos) hh
  rw [zero_mul] at hl
  rw [signal_exact,← ofQ_zero]
  exact ofQ_le_ofQ hl

def cost (k : TreeN) : QStar := if cut k then inv (exactQ k) else 𝟘

def larger (x y : QStar) :=
  letI := TOField.decLT x y
  if x < y then y else x

/-- Rational minimum gain sufficient for all true contacts strictly before n. -/
def gain : TreeN → QStar
  | [] => 𝟘
  | _::n => larger (gain n) (cost n)

theorem upper (x y : QStar) (K : F) :
    ofQ (larger x y) ≤ K ↔ ofQ x ≤ K ∧ ofQ y ≤ K := by
  unfold larger
  split
  · next h => exact ⟨fun hy => ⟨TreeR.le_trans (ofQ_le_ofQ (TOField.le_of_lt h)) hy,hy⟩,And.right⟩
  · next h =>
    rcases TOField.lt_or_le x y with he|he
    · exact False.elim (h he)
    exact ⟨fun hx => ⟨hx,TreeR.le_trans (ofQ_le_ofQ he) hx⟩,And.left⟩

theorem cost_iff {K : F} (hK : 𝟘 ≤ K) (k : TreeN) :
    ofQ (cost k) ≤ K ↔
      (cut k = true → 𝟙 ≤ K*stimulus k) ∧ (cut k = false → K*stimulus k ≤ 𝟘) := by
  cases h : cut k with
  | false =>
    have hv := TreeR.mul_le_mul_of_nonneg_left hK (nonpositive h)
    rw [mul_zero] at hv
    have hc : cost k = 𝟘 := by rw [cost,h]; rfl
    rw [hc,ofQ_zero]
    exact ⟨fun _ => ⟨fun e => (by cases e),fun _ => hv⟩,fun _ => hK⟩
  | true =>
    have hp := positive h
    have hc : cost k = inv (exactQ k) := by rw [cost,h]; rfl
    have hs : 𝟘 ≤ stimulus k := by
      rw [signal_exact,← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt hp)
    have ht : 𝟘 ≤ ofQ (cost k) := by
      rw [hc,← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
    have he : stimulus k * ofQ (cost k) = 𝟙 := by
      rw [signal_exact,hc,← ofQ_mul,mul_inv_cancel' (TOField.ne_of_lt hp).symm,ofQ_one]
    constructor
    · intro hl
      have hh := TreeR.mul_le_mul_of_nonneg_left hs hl
      rw [he,mul_comm _ K] at hh
      exact ⟨fun _ => hh,fun e => by cases e⟩
    · intro hl
      have hh := TreeR.mul_le_mul_of_nonneg_left ht (hl.1 rfl)
      rwa [mul_one,mul_comm _ (K*_ ),mul_assoc,he,mul_one] at hh

theorem gain_iff (n : TreeN) (K : F) :
    ofQ (gain n) ≤ K ↔ 𝟘 ≤ K ∧ ∀ k, Lt k n →
      (cut k = true → 𝟙 ≤ K*stimulus k) ∧ (cut k = false → K*stimulus k ≤ 𝟘) := by
  induction n with
  | nil =>
    rw [gain,ofQ_zero]
    exact ⟨fun h => ⟨h,fun k hk => False.elim (TreeN.not_lt_zero k hk)⟩,And.left⟩
  | cons c n ih =>
    cases c
    rw [gain,upper,ih]
    constructor
    · rintro ⟨⟨hK,h⟩,hc⟩
      refine ⟨hK,fun k hk => ?_⟩
      rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hk) with he|he
      · rw [he]
        exact (cost_iff hK _).mp hc
      exact h k he
    · rintro ⟨hK,h⟩
      exact ⟨⟨hK,fun k hk => h k (TreeN.lt_trans hk (TreeN.lt_succ_self _))⟩,
        (cost_iff hK _).mpr (h n (TreeN.lt_succ_self _))⟩

theorem achievable (n : TreeN) : ∃ K : F, 𝟘 ≤ K ∧ ∀ k, Lt k n →
    (cut k = true → 𝟙 ≤ K*stimulus k) ∧ (cut k = false → K*stimulus k ≤ 𝟘) :=
  ⟨ofQ (gain n),(gain_iff n _).mp (TreeR.le_refl _)⟩

end CNNA.PaperEPilot
