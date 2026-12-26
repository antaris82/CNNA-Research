import Phase3_0262.CR03c95fa5Preparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.MemoryGeometry CNNA.SourcePreparation

namespace CNNA.FiniteRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def gap (b : TreeN) : QStar := cl104BetaSqQ b * cl104BetaSqQ b

def contrast (u : C) : K := u.1*u.1 + -(u.2*u.2)

def label (q : QStar) : Bool := decide (q < 𝟘)

variable (p : N) (c : Ports) (b : TreeN) (t : K) (weak : Bool)
local notation "r" => (cl104A b * cl104A b)
local notation "qβ" => cl104Beta b
local notation "L" => CNNA.BlindPrefix.sample p c b t weak
local notation "M" => MemoryGeometry.ray p c b t

theorem gap_pos : 𝟘 < gap b := TOField.mul_pos (cl104_beta_sq_pos b) (cl104_beta_sq_pos b)

theorem split_gap :
    qβ*qβ + -((cl104A b * qβ)*(cl104A b * qβ)) = ofQ (gap b) := by
    rw [gap,ofQ_mul,← cl104_beta_sq_rational,mul_mul_mul_comm (cl104A b) qβ]
    have h := congrArg (fun z => z*(qβ*qβ)) (cl104_beta_sq b)
    rw [right_distrib,one_mul] at h
    exact (congrArg (fun z => z + -(r * (qβ*qβ))) h.symm).trans
        (by rw [add_assoc,add_neg_cancel,add_zero])

theorem early_gap (ht : (𝟙+r)*t=𝟙) (d : Bool) :
    contrast (L (M d) (s o) o) = if d then -ofQ (gap b) else ofQ (gap b) := by
    change contrast (CNNA.PairedRadiation.atOut p c (CNNA.MemoryLaw.drive p c b t weak (M d)) o) = _
    rw [CNNA.BankPath.fresh p c b t ht]
    cases d
    · exact split_gap b
    · change (cl104A b * qβ)*(cl104A b * qβ) + -(qβ*qβ) = -ofQ (gap b)
      rw [← split_gap,neg_add,neg_neg,add_comm]

theorem robust (ht : (𝟙+r)*t=𝟙) (d : Bool) (e q : QStar)
    (he : e < gap b) (hq : RClose (contrast (L (M d) (s o) o)) (ofQ q) e) :
    label q = d := by
    rw [early_gap p c b t weak ht] at hq
    have hg := ofQ_lt_ofQ he
    cases d
    · change RClose (ofQ (gap b)) (ofQ q) e at hq
      have h := TreeR.lt_of_lt_of_le hg hq.1
      have hn : ¬q < 𝟘 := by
          intro hq0
          have hh := TreeR.add_lt_add_right (ofQ e) (ofQ_lt_ofQ hq0)
          rw [ofQ_zero,zero_add] at hh
          exact TreeR.lt_irrefl _ (TreeR.lt_trans hh h)
      exact decide_eq_false hn
    · change RClose (-ofQ (gap b)) (ofQ q) e at hq
      have h := TreeR.add_lt_add_right (-ofQ (gap b)) hg
      rw [add_neg_cancel,add_comm] at h
      have hh := TreeR.lt_of_le_of_lt hq.2 h
      rw [← ofQ_zero] at hh
      exact decide_eq_true (TreeR.lt_of_ofQ_lt hh)

theorem finite_test (ht : (𝟙+r)*t=𝟙) :
    ∃ k : TreeN, eps k < gap b ∧ ∀ d : Bool,
      (∃ q, RClose (contrast (L (M d) (s o) o)) (ofQ q) (eps k)) ∧
      ∀ q, RClose (contrast (L (M d) (s o) o)) (ofQ q) (eps k) → label q = d := by
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt (gap_pos b)
    exact ⟨k,hk,fun d => ⟨exists_rat_close _ k,fun q => robust p c b t weak ht d _ q hk⟩⟩

theorem same_zero (ht : (𝟙+r)*t=𝟙) (e : QStar) (he : gap b ≤ e) (d : Bool) :
    RClose (contrast (L (M d) (s o) o)) (ofQ 𝟘) e := by
    have hg : (𝟘 : K) ≤ ofQ (gap b) := by
        rw [← ofQ_zero]
        exact TreeR.le_of_lt (ofQ_lt_ofQ (gap_pos b))
    have h := ofQ_le_ofQ he
    have he0 := TreeR.le_trans hg h
    rw [early_gap p c b t weak ht,ofQ_zero]
    cases d
    · change ofQ (gap b) ≤ 𝟘 + ofQ e ∧ 𝟘 ≤ ofQ (gap b) + ofQ e
      rw [zero_add]
      exact ⟨h,by have hh := TreeR.add_le_add hg he0; rw [zero_add] at hh; exact hh⟩
    · change -ofQ (gap b) ≤ 𝟘 + ofQ e ∧ 𝟘 ≤ -ofQ (gap b) + ofQ e
      rw [zero_add]
      have h₀ := TreeR.neg_le_neg hg
      rw [neg_zero] at h₀
      have hh := TreeR.add_le_add_right (-ofQ (gap b)) h
      rw [add_neg_cancel,add_comm] at hh
      exact ⟨TreeR.le_trans h₀ he0,hh⟩

theorem decoder_iff (ht : (𝟙+r)*t=𝟙) (e : QStar) (he : 𝟘 ≤ e) :
    (∃ f : QStar → Bool, (∀ d, ∃ q, RClose (contrast (L (M d) (s o) o)) (ofQ q) e) ∧
       ∀ d q, RClose (contrast (L (M d) (s o) o)) (ofQ q) e → f q = d)
      ↔ e < gap b := by
    constructor
    · rintro ⟨f,_,hf⟩
      by_cases h : e < gap b
      · exact h
      · have hz := same_zero p c b t weak ht e (TOField.le_of_not_lt h)
        have hbad := (hf false 𝟘 (hz false)).symm.trans (hf true 𝟘 (hz true))
        cases hbad
    · intro h
      refine ⟨label,?_,fun d q => robust p c b t weak ht d e q h⟩
      intro d
      have hh := ofQ_le_ofQ he
      rw [ofQ_zero] at hh
      have exact_read (z : QStar) : RClose (ofQ z) (ofQ z) e := by
          have hb := TreeR.add_le_add_right (ofQ z) hh
          rw [zero_add,add_comm] at hb
          exact ⟨hb,hb⟩
      rw [early_gap p c b t weak ht]
      cases d
      · exact ⟨gap b,exact_read _⟩
      · refine ⟨-gap b,?_⟩
        change RClose (-ofQ (gap b)) (ofQ (-gap b)) e
        rw [← ofQ_neg]
        exact exact_read _

theorem prepared_use (ht : (𝟙+r)*t=𝟙) (x : V p) (hx : ∃ d, x = M d)
    (e q : QStar) (he : e < gap b) (hq : RClose (contrast (L x (s o) o)) (ofQ q) e) :
    x = M (label q) ∧ ∀ m,
    L (residual p c b t weak x (label q) m) (s m) o = L x (s m) o ∧
    L (residual p c b t weak x (label q) m) (s m) o ≠ (𝟘,𝟘) := by
    obtain ⟨d,rfl⟩ := hx
    rw [robust p c b t weak ht d e q he hq]
    exact ⟨rfl, next_usable p c b t weak ht d⟩

end CNNA.FiniteRead
