import Phase3_0271.D3ChordWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWaiting.Transverse CNNA.PaperEWaiting.ChordWidth
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperECompletion CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.CrossExist

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "half" => c109Half

private theorem gap {x y : F} (h : x < y) : 𝟘 < y + -x := by
    have t := TreeR.add_lt_add_right (-x) h
    rwa [add_neg_cancel] at t

private theorem inverse_positive {x : F} (hx : 𝟘 < x) :
    ∃ u : F, x*u = 𝟙 ∧ 𝟘 < u := by
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hx : RApart x 𝟘)
    refine ⟨u,hu,?_⟩
    have e := hu
    rw [mul_comm] at e
    rcases TreeR.apart_of_mul_eq_one e with t|t
    · have k := TreeR.mul_lt_mul_of_pos_left hx t
      rw [mul_zero,hu] at k
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) k)
    · exact t

theorem circle_cross_exists (a b d : F) (h : d*d < a*a+b*b)
    (hn : 𝟘 < a*a+b*b) :
    ∃ x y : F, x*x+y*y = 𝟙 ∧ a*x+b*y = d ∧ 𝟘 < b*x + -(a*y) := by
    let P := a*a+b*b
    let q := r84C_sqrtR (P + -(d*d))
    have hp : 𝟘 < P + -(d*d) := gap h
    have hsq : q*q = P + -(d*d) := r84C_sqrtR_square _ (TreeR.le_of_lt hp)
    have hq : 𝟘 < q := by
      have hh : RApart (q*q) 𝟘 := Or.inr (hsq.symm ▸ hp)
      rcases apart_of_apart_mul_left hh with r|r
      · exact False.elim (TreeR.not_lt_of_le (r84C_sqrtR_nonneg _) r)
      · exact r
    obtain ⟨r,hr,_⟩ := inverse_positive hn
    let x := (a*d+b*q)*r
    let y := (b*d + -(a*q))*r
    let A := PE.var o
    let B := PE.var (s o)
    let D := PE.var (s (s o))
    let T := PE.var (s (s (s o)))
    let R := PE.var (s (s (s (s o))))
    let X := (A*D+B*T)*R
    let Y := (B*D+ -(A*T))*R
    have en := polyCheck_sound (lookup [a,b,d,q,r]) (show polyCheck
      (X*X+Y*Y) (((A*A+B*B)*(D*D+T*T))*(R*R)) = true from by decide +kernel)
    change x*x+y*y = (P*(d*d+q*q))*(r*r) at en
    have he : d*d+q*q = P := by
      rw [hsq]
      let A := PE.var o
      let B := PE.var (s o)
      exact polyCheck_sound (lookup [d*d,P]) (show polyCheck (A+(B+ -A)) B = true from by decide +kernel)
    have hr' : P*r = 𝟙 := hr
    have hi : P*P*(r*r) = (P*r)*(P*r) := by rw [mul_mul_mul_comm]
    rw [he,hi,hr',mul_one] at en
    have ev := polyCheck_sound (lookup [a,b,d,q,r]) (show polyCheck
      (A*X+B*Y) (((A*A+B*B)*R)*D) = true from by decide +kernel)
    change a*x+b*y = (P*r)*d at ev
    rw [hr',one_mul] at ev
    have es := polyCheck_sound (lookup [a,b,d,q,r]) (show polyCheck
      (B*X+ -(A*Y)) (((A*A+B*B)*R)*T) = true from by decide +kernel)
    change b*x+ -(a*y) = (P*r)*q at es
    rw [hr',one_mul] at es
    exact ⟨x,y,en,ev,es ▸ hq⟩

theorem positive_width_exists {L τ : F} (hτ : 𝟘 < τ) :
    ∃ B r a b : F, Tiny L B ∧ 𝟘 < r ∧ 𝟘 < a ∧ 𝟘 < b ∧
      ∀ c t : F, 𝟘 ≤ c → c ≤ 𝟙 → c*c+t*t = 𝟙 → 𝟘 ≤ t → t ≤ r →
        a*t ≤ τ*t + -(L*(𝟙 + -c)) ∧
        τ*t + -(L*(𝟙 + -c)) ≤ b*t := by
    obtain ⟨n,hhi,hlo⟩ := TreeR.archimedean_abs L
    let B : F := 𝟙 + TreeR.natR n
    have hb : 𝟘 < B := by
      have t := TreeR.add_le_add_left (𝟙:F) (CNNA.PaperECompletion.num_nonneg n)
      rw [add_zero] at t
      exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one t
    have hB : (TreeR.natR n : F) ≤ B := by
      have t := TreeR.add_le_add_right (TreeR.natR n) (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
      rwa [zero_add] at t
    have hL : Tiny L B := (show Tiny L (TreeR.natR n) from
        ⟨TreeR.le_of_lt hlo,TreeR.le_of_lt hhi⟩).widen hB
    obtain ⟨u,hu,hup⟩ := inverse_positive hb
    let r := (half*τ)*u
    have ha := TreeR.mul_pos c109_half_pos hτ
    have hr : 𝟘 < r := TreeR.mul_pos ha hup
    have hbr : B*r = half*τ := by
      unfold r
      rw [mul_left_comm B,← mul_assoc, mul_assoc (half*τ),hu,mul_one]
    refine ⟨B,r,half*τ,τ+half*τ,hL,hr,ha,?_ ,?_⟩
    · have t := TreeR.add_lt_add_right τ ha
      rw [zero_add,add_comm] at t
      exact TreeR.lt_trans hτ t
    · intro c t hc hcu hn ht htr
      have hsm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) htr
      rw [hbr] at hsm
      exact width_local hL (TreeR.le_of_lt hb) hc hcu hn ht hsm

end CNNA.PaperEWaiting.CrossExist
