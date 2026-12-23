import Pilot12Gain
import SmallReturn
import ReturnLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELagCoding CNNA.PaperECalibration CNNA.PaperEPrototype.ReturnStep
open LocalStar.Rootless.PortBridge

namespace CNNA.PaperEPilot
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "O" => ffFoilAdjacentCoord o
local notation "S" => r162SqrtSevenReal

private theorem adjacent {e : F} {p : TreeN} (h : Near p e) (he : e+e < (O).2)
    {t : F} (ht : Tiny t e) : 𝟘 < (O).2*(z p).1+(O).1*t := by
  obtain ⟨a,b,c,d⟩ :=
    CNNA.PaperFNativeSampling.unit_coord_bounds O (c109_coord_unit o apparatus.out)
  have lower {y : F} (hy : -y ≤ 𝟙) : -(𝟙 : F) ≤ y := by
    have hh := TreeR.neg_le_neg hy
    rwa [neg_neg] at hh
  have hw := ((h.1.times ⟨lower d,c⟩).plus (ht.times ⟨lower b,a⟩)).negate.2
  rw [right_distrib,neg_mul,one_mul,add_right_comm,neg_add,neg_neg,
    mul_comm _ (O).2,mul_comm t,add_comm] at hw
  have hl := TreeR.add_lt_add_right ((O).2*(z p).1+(O).1*t) (TreeR.lt_of_le_of_lt hw he)
  rw [add_assoc,neg_add_cancel,add_zero] at hl
  have hr := TreeR.add_lt_add_right (-(O).2) hl
  rwa [add_neg_cancel,add_right_comm,add_neg_cancel,zero_add] at hr

private theorem side (n : TreeN) :
    𝟘 < (z (s n)).2 ∨ 𝟘 < -(z (s n)).2 := by
  change 𝟘 < ofQ (ordinate (s n))*S ∨ 𝟘 < -(ofQ (ordinate (s n))*S)
  rcases TOField.lt_or_le 𝟘 (ordinate (s n)) with hp|hn
  · left
    apply TreeR.mul_pos _ r162SqrtSevenReal_pos
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ hp
  · right
    rw [← neg_mul,← ofQ_neg]
    apply TreeR.mul_pos _ r162SqrtSevenReal_pos
    rw [← ofQ_zero]
    apply ofQ_lt_ofQ
    have h := TOField.neg_lt_neg (TOField.lt_of_le_of_ne hn (second_ne apparatus.out n))
    rwa [neg_zero] at h

/-- At every sufficiently close nonzero return, one adjacent product
    is positive and at most the return tolerance. -/
theorem witness {e : F} (he : e+e < (O).2) (n : TreeN) (h : Near (s n) e) :
    ∃ k, (k=n ∨ k=s n) ∧ 𝟘 < stimulus k ∧ stimulus k ≤ e := by
  rcases side n with a|a
  · refine ⟨s n,Or.inr rfl,TreeR.mul_pos a ?_,(h.2.times (z_tiny (s (s n))).2).2⟩
    rw [advance apparatus.out (s n)]
    exact adjacent h he h.2
  · have hm : 𝟘 < -(z n).2 := by
      have hh := adjacent h he h.2.negate
      rw [retreat apparatus.out n]
      change 𝟘 < -(-((O).2)*(z (s n)).1+(O).1*(z (s n)).2)
      rwa [neg_add,neg_mul,neg_neg,← mul_neg]
    have hu := TreeR.mul_pos hm a
    rw [neg_mul,mul_neg,neg_neg] at hu
    refine ⟨n,Or.inl rfl,hu,?_⟩
    rw [stimulus,mul_comm]
    exact (h.2.times (z_tiny n).2).2

private theorem misses {R : F} (hR : 𝟘 < R) :
    ∃ k, 𝟘 < stimulus k ∧ R*stimulus k < 𝟙 := by
  have hh : 𝟘 < (O).2 := by
    rw [binary_second apparatus.out]
    apply TreeR.mul_pos _ r162SqrtSevenReal_pos
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ quarter_pos
  obtain ⟨v,hv⟩ := TreeR.exists_inv_of_apart (Or.inr hR : RApart R 𝟘)
  have hvp : 𝟘 < v := c109_pos_of_mul_pos hR (by rw [mul_comm,hv]; exact TreeR.zero_lt_one)
  obtain ⟨e,he,hb,hc⟩ := CNNA.PaperECalibration.shrink hh hvp
  obtain ⟨p,hp,hn⟩ := CNNA.PaperEEmpty.small_return e he
  cases p with
  | nil => exact False.elim (TreeN.lt_irrefl o hp)
  | cons c n =>
    cases c
    obtain ⟨k,_,ht,hk⟩ := witness hb n hn
    have he' := TreeR.add_le_add_right e (TreeR.le_of_lt he)
    rw [zero_add] at he'
    have h := TreeR.mul_lt_mul_of_pos_left hR (TreeR.lt_of_le_of_lt (TreeR.le_trans hk he') hc)
    rw [hv] at h
    exact ⟨k,ht,h⟩

theorem missed_after (K : F) (hK : 𝟘 ≤ K) (n : TreeN) :
    ∃ k, L n k ∧ cut k = true ∧ 𝟘 < stimulus k ∧ K*stimulus k < 𝟙 := by
  let G := ofQ (gain n)
  have hg := (gain_iff n G).mp (TreeR.le_refl _)
  have hx := TreeR.add_le_add hK hg.1
  rw [zero_add] at hx
  have hr := TreeR.add_lt_add_right (K+G) (TreeR.zero_lt_one (K:=QStar))
  rw [zero_add] at hr
  obtain ⟨k,hp,hk⟩ := misses (TreeR.lt_of_le_of_lt hx hr)
  have hc : cut k = true := by
    cases he : cut k
    · exact False.elim (TreeR.not_lt_of_le (nonpositive he) hp)
    · rfl
  have sub {x : F} (hl : x ≤ K+G) : x*stimulus k < 𝟙 := by
    have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp)
      (TreeR.le_trans hl (TreeR.le_of_lt hr))
    rw [mul_comm _ x,mul_comm _ (𝟙+_)] at ht
    exact TreeR.lt_of_le_of_lt ht hk
  have hu := TreeR.add_le_add_right G hK
  have hv := TreeR.add_le_add_left K hg.1
  rw [zero_add] at hu
  rw [add_zero] at hv
  refine ⟨k,TreeN.le_of_not_lt (fun hn => ?_),hc,hp,sub hv⟩
  exact TreeR.not_lt_of_le ((hg.2 k hn).1 hc) (sub hu)

end CNNA.PaperEPilot
