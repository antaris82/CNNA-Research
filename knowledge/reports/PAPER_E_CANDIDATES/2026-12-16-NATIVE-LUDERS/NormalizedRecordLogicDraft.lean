import Phase3_0209.CalibratedPairLLPO

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero

private def xP : PE := PE.var o
private def uP : PE := PE.var TreeN.one
private def twoP : PE := PE.one + PE.one
private def aP : PE := (twoP*xP)*uP
private def bP : PE := (PE.one + -(xP*xP))*uP
private def dP : PE := (PE.one+xP*xP)*uP

private theorem circleCert : polyCheck (aP*aP+bP*bP) (dP*dP) = true := by
    decide +kernel

theorem ff_vn_normalized_amplitudes (t : F) :
    ∃ a b : F, a*a+b*b = 𝟙 ∧ (a = 𝟘 ↔ t = 𝟘) ∧
        (TreeR.RApart a 𝟘 ↔ TreeR.RApart t 𝟘) := by
    have hden : 𝟘 < (𝟙 : F)+t*t := by
        have h := TreeR.add_le_add_left (𝟙 : F) (omegaReal_square_nonneg t)
        rw [add_zero] at h
        exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hden)
    let a : F := ((𝟙+𝟙)*t)*u
    let b : F := (𝟙+ -(t*t))*u
    have hcircle : a*a+b*b = ((𝟙+t*t)*u)*((𝟙+t*t)*u) :=
        polyCheck_sound (lookup [t,u]) circleCert
    rw [hu,mul_one] at hcircle
    have htwo : 𝟘 < (𝟙 : F)+𝟙 := by
        have h := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
        rw [zero_add] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h
    have hua : TreeR.RApart u 𝟘 := TreeR.apart_of_mul_eq_one ((mul_comm u _).trans hu)
    have hta : TreeR.RApart (𝟙+𝟙 : F) 𝟘 := Or.inr htwo
    refine ⟨a,b,hcircle,?_,?_⟩
    · constructor
      · intro hz
        change ((𝟙+𝟙)*t)*u = 𝟘 at hz
        rw [mul_comm ((𝟙+𝟙)*t) u] at hz
        exact TreeR.eq_zero_of_mul_eq_zero_of_apart hta
          (TreeR.eq_zero_of_mul_eq_zero_of_apart hua hz)
      · intro hz
        change ((𝟙+𝟙)*t)*u = 𝟘
        rw [hz,mul_zero,zero_mul]
    · constructor
      · intro ha
        change TreeR.RApart (((𝟙+𝟙)*t)*u) 𝟘 at ha
        exact TreeR.apart_of_apart_mul_right (TreeR.apart_of_apart_mul_left ha)
      · intro ht
        exact TreeR.apart_mul (TreeR.apart_mul hta ht) hua

theorem ff_vn_normalized_record_lpo (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    (∀ a b : F, a*a+b*b = 𝟙 →
      ffDRPRecordE p g TreeN.one a b n false = 𝟘 ∨
      𝟘 < ffDRPRecordE p g TreeN.one a b n false) ↔ TreeR.LPO := by
    constructor
    · intro hd
      apply (TreeR.zeroOrApart_iff_lpo (K := QStar)).mp
      intro t
      obtain ⟨a,b,hn,hz,ha⟩ := ff_vn_normalized_amplitudes t
      have e := (cl43_record_calibrated_pair p g h n a b).1
      have d := hd a b hn
      rw [e] at d
      cases d with
      | inl z => exact Or.inl (hz.mp ((ff_logic_record_zero_iff p g h n a).mp z))
      | inr z => exact Or.inr (ha.mp ((ff_logic_record_positive_iff p g h n a).mp z))
    · intro hl a b _
      rw [(cl43_record_calibrated_pair p g h n a b).1]
      exact (ff_logic_record_lpo p g h n).mpr hl a

theorem ff_vn_normalized_record_weights (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (a b k : F) (hk : ffDRPRecordGain g TreeN.one*k = 𝟙) :
    k*ffDRPRecordE p g TreeN.one a b n false = a*a ∧
    k*ffDRPRecordE p g TreeN.one a b n true = b*b := by
    obtain ⟨hl,hr⟩ := cl43_record_calibrated_pair p g h n a b
    rw [hl,hr,ff_logic_record_formula p g h n a,ff_logic_record_formula p g h n b]
    constructor <;> rw [← mul_assoc,mul_comm k,hk,one_mul]

theorem ff_vn_record_zero_or_inverse_lpo (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    (∀ a : F, ffDRPLogicalRecord p g n a = 𝟘 ∨
      ∃ k : F, ffDRPLogicalRecord p g n a*k = 𝟙) ↔ TreeR.LPO := by
    constructor
    · intro hd
      apply (ff_logic_record_lpo p g h n).mp
      intro a
      cases hd a with
      | inl hz => exact Or.inl hz
      | inr hi =>
        obtain ⟨k,hk⟩ := hi
        have hn : 𝟘 ≤ ffDRPLogicalRecord p g n a := by
          unfold ffDRPLogicalRecord ffDRPRecordE
          exact omegaHaarCompletion_energy_nonneg p _
        have ha := TreeR.apart_of_mul_eq_one hk
        exact Or.inr (ha.elim (fun hlt => False.elim (TreeR.not_lt_of_le hn hlt)) id)
    · intro hl a
      cases (ff_logic_record_lpo p g h n).mpr hl a with
      | inl hz => exact Or.inl hz
      | inr hp => exact Or.inr (TreeR.exists_inv_of_apart (Or.inr hp))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_vn_normalized_amplitudes
#print axioms LocalStar.Rootless.ff_vn_normalized_record_lpo
#print axioms LocalStar.Rootless.ff_vn_normalized_record_weights
#print axioms LocalStar.Rootless.ff_vn_record_zero_or_inverse_lpo
