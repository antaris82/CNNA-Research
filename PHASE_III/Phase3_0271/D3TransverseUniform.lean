import Phase3_0271.D3TransverseStability

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.TransverseStability CNNA.PaperEWaiting.EarlyBox

namespace CNNA.PaperEWaiting.TransverseUniform
local notation "F" => TreeR QStar
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

private theorem square_strict {a b : F} (ha : 𝟘≤a) (hab : a<b) : a*a<b*b := by
  have hb:=TreeR.lt_of_le_of_lt ha hab
  have h1:=TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_of_lt hab)
  have h2:=TreeR.mul_lt_mul_of_pos_left hb hab
  rw [mul_comm b a] at h2
  exact TreeR.lt_of_le_of_lt h1 h2

theorem slope_separation (P d R τ ε : F) (hτ : 𝟘<τ)
    (hgap : τ*τ+ε*(R+R)≤P+ -(d*d)) (slope signal : F)
    (hn : signal*signal+slope*slope=P) (hS : Tiny signal R) (hD : Tiny d R)
    (hclose : Tiny (signal+ -d) ε) : τ≤slope ∨ slope≤ -τ := by
  have e:=tiny_product hclose (hS.plus hD)
  rw [← square_difference] at e
  have h1 := TreeR.add_le_add_right (d*d) e.2
  rw [add_assoc,neg_add_cancel,add_zero] at h1
  -- use the one-sided change bound and rearrange energy
  have z:=TreeR.add_le_add_right (d*d) hgap
  rw [add_assoc P,neg_add_cancel,add_zero,add_right_comm (τ*τ)] at z
  have v:=TreeR.le_trans (TreeR.add_le_add_left (τ*τ) h1) (by
    rw [add_comm (ε*(R+R)) (d*d),← add_assoc]
    exact z)
  have w:=TreeR.add_le_add_right (-(signal*signal)) v
  rw [add_assoc,add_neg_cancel,add_zero,← hn,add_right_comm,add_neg_cancel,zero_add] at w
  have hp:=TreeR.lt_of_lt_of_le (TreeR.mul_pos hτ hτ) w
  rcases apart_of_apart_mul_left (Or.inr hp) with a|a
  · right
    have hneg : 𝟘≤ -slope:=nneg (TreeR.le_of_lt a)
    have hbound : τ≤ -slope := by
      apply TreeR.le_of_not_lt
      intro z'
      have z'' := square_strict hneg z'
      rw [neg_mul_neg] at z''
      exact TreeR.not_lt_of_le w z''
    have t:=TreeR.neg_le_neg hbound
    rwa [neg_neg] at t
  · left
    apply TreeR.le_of_not_lt
    intro z'
    exact TreeR.not_lt_of_le w (square_strict (TreeR.le_of_lt a) z')

theorem uniform_slope_margin (P d R : F) (hR : 𝟘<R) (hd : d*d<P) :
    ∃ τ ε : F, 𝟘<τ ∧ 𝟘<ε ∧ ∀ signal slope : F,
      signal*signal+slope*slope=P → Tiny signal R → Tiny d R →
      Tiny (signal+ -d) ε → (τ≤slope ∨ slope≤ -τ) := by
  let q:=r84C_sqrtR (P+ -(d*d))
  have hq0 := gap_pos hd
  have he:=r84C_sqrtR_square (P+ -(d*d)) (TreeR.le_of_lt hq0)
  have hqpos : 𝟘<q*q := he.symm ▸ hq0
  have hqp : 𝟘<q := by
    rcases apart_of_apart_mul_left (Or.inr hqpos) with a|a
    · exact False.elim (TreeR.not_lt_of_le (r84C_sqrtR_nonneg _) a)
    · exact a
  let τ:=H*q
  have hτ:=TreeR.mul_pos c109_half_pos hqp
  have hsum:=above (x:=τ) hτ
  rw [half_split] at hsum
  have hg := square_strict (TreeR.le_of_lt hτ) hsum
  rw [he] at hg
  let gap:=P+ -(d*d)+ -(τ*τ)
  have hgap:=gap_pos hg
  have hRR := TreeR.lt_trans hR (above (x:=R) hR)
  obtain ⟨r,hr,hr'⟩:=positive_inverse (R+R) hRR
  let ε:=r*gap
  have hε:=TreeR.mul_pos hr hgap
  have hbound : τ*τ+ε*(R+R)≤P+ -(d*d) := by
    have eq : ε*(R+R)=gap := by
      change (r*gap)*(R+R)=gap
      rw [mul_comm (r*gap),← mul_assoc,hr',one_mul]
    rw [eq]
    change τ*τ+(P+ -(d*d)+ -(τ*τ))≤P+ -(d*d)
    rw [add_comm (τ*τ),add_assoc,neg_add_cancel,add_zero]
    exact TreeR.le_refl _
  refine ⟨τ,ε,hτ,hε,?_⟩
  intro signal slope hn hS hD hC
  exact slope_separation P d R τ ε hτ hbound slope signal hn hS hD hC

end CNNA.PaperEWaiting.TransverseUniform
