import ChordGeneratorBank
import Phase3_0212.C109Clock

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordGeneratorRate
open ChordGenerator ChordGeneratorBank PolyId
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "a" => PE.var o
local notation "b" => PE.var (s o)
local notation "c" => PE.var (s (s o))
local notation "d" => PE.var (s (s (s o)))
local notation "two" => (PE.one+PE.one)
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "fourF" => (twoF*twoF)
local notation "sixteenF" => (fourF*fourF)
local notation "g" => ffAngleEnergyQ
local notation "l" => ffGapAdjacent
local notation "T" => c109T
local notation "pQ" => r249P

theorem chordSq_upper (k : TreeN) (port : Child (r248Arity k)) :
    tick k*tick k ≤ sixteenF*ofQ (T k*T k) := by
  rw [tick_square k port]
  have h := p3cy_adjacent_angle_strict k port
  change (𝟘 : Q) < l k ∧ l k < 𝟙 at h
  have hl : (𝟙 : Q) + -l k ≤ 𝟙 := by
    have hh := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt h.1))
    rwa [neg_zero,add_zero] at hh
  have hg : g (l k) ≤ T k*T k := by
    unfold ffAngleEnergyQ
    exact TOField.le_trans (by
      have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt h.1) hl
      rwa [one_mul] at hh) (ff_gap_adjacent_le_inv_square k)
  have h16 : (𝟘 : F) ≤ sixteenF := c109_mul_nonneg
    (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
    (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
  exact TreeR.mul_le_mul_of_nonneg_left h16 (ofQ_le_ofQ hg)

theorem chordSq_lower (k : TreeN) (port : Child (r248Arity k)) :
    (𝟙 : F) ≤ ofQ (pQ k*pQ k)*(tick k*tick k) := by
  have h := p3cy_adjacent_angle_strict k port
  change (𝟘 : Q) < l k ∧ l k < 𝟙 at h
  have hb := c109_rational_bounds k
  have hA : (𝟘 : Q) ≤ 𝟙 + -(l k+l k) := by
    have hh := hb.2.1
    unfold c109FirstCoord at hh
    have he : -((𝟙+𝟙)*l k + -𝟙) = 𝟙 + -(l k+l k) :=
      polyCheck_sound (ρ := lookup [l k]) (show
        polyCheck (-(two*a + -PE.one)) (PE.one + -(a+a)) = true by decide +kernel)
    rwa [he] at hh
  have hB : (𝟙 : Q) + -(l k+l k) ≤ 𝟙 := by
    have hl := c109_q_add_nonneg (TOField.le_of_lt h.1) (TOField.le_of_lt h.1)
    have hh := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg hl)
    rwa [neg_zero,add_zero] at hh
  have hc : (𝟙 + -(l k+l k))*(𝟙 + -(l k+l k)) ≤ (𝟙 : Q) := by
    have hh := TOField.mul_le_mul hA hB hA hB
    rwa [one_mul] at hh
  have hg : (𝟘 : Q) ≤ l k*(𝟙 + -l k) := TOField.mul_nonneg
    (TOField.le_of_lt h.1) (TOField.sub_nonneg_of_le (TOField.le_of_lt h.2))
  have hd := TOField.mul_le_mul_of_nonneg_left hg hc
  rw [mul_one] at hd
  have h16 : (𝟘 : Q) ≤ c109Sixteen := by
    unfold c109Sixteen
    exact TOField.mul_nonneg (TOField.mul_nonneg c109_two_nonneg c109_two_nonneg)
      (TOField.mul_nonneg c109_two_nonneg c109_two_nonneg)
  have hD := TOField.mul_le_mul_of_nonneg_left h16 hd
  rw [← hb.2.2.2.2,mul_comm (l k) (𝟙 + -l k)] at hD
  change c109D k ≤ c109Sixteen * g (l k) at hD
  have hp := TOField.le_of_lt (TOField.mul_pos (c109_P_pos k) (c109_P_pos k))
  have hL := TOField.le_trans (TOField.le_of_lt hb.2.2.1)
    (TOField.mul_le_mul_of_nonneg_left hp hD)
  have he := ofQ_le_ofQ hL
  have he' : (𝟙 : F) ≤ ofQ (pQ k*pQ k)*ofQ (c109Sixteen*g (l k)) := by
    rw [← ofQ_mul,← ofQ_one]
    exact he
  rw [ofQ_mul (p := c109Sixteen)] at he'
  have hx : ofQ c109Sixteen = sixteenF := by
    unfold c109Sixteen
    simp only [ofQ_mul,ofQ_add,ofQ_one]
  rw [hx,← tick_square k port] at he'
  exact he'

theorem reciprocalSq_upper (k : TreeN) (port : Child (r248Arity k)) :
    reciprocalTick k * reciprocalTick k ≤ ofQ (pQ k*pQ k) := by
  let r := reciprocalTick k
  let h := tick k
  let P := ofQ (pQ k*pQ k)
  have hn : (𝟘 : F) ≤ r*r := c109_mul_self_nonneg r
  have hl := TreeR.mul_le_mul_of_nonneg_left hn (chordSq_lower k port)
  rw [mul_one] at hl
  have he : (r*r)*(P*(h*h)) = ((r*h)*(r*h))*P :=
    polyCheck_sound (ρ := lookup [r,h,P]) (show
      polyCheck ((a*a)*(c*(b*b))) (((a*b)*(a*b))*c) = true by decide +kernel)
  change r*r ≤ (r*r)*(P*(h*h)) at hl
  rw [he,reciprocal_tick k port,mul_one,one_mul] at hl
  exact hl

theorem reference_coefficient_bound (ref k : TreeN)
    (rp : Child (r248Arity ref)) (kp : Child (r248Arity k)) :
    coefficient (reciprocalTick ref) k ≤
      ofQ (c109Sixteen*((𝟙+𝟙)*(𝟙+𝟙)) *
        (pQ ref*pQ ref)*((T k*T k)*(T k*T k))) := by
  let r := reciprocalTick ref
  let h := tick k
  let P := ofQ (pQ ref*pQ ref)
  let t := ofQ (T k*T k)
  let lam := ofQ (l k)
  have hr := reciprocalSq_upper ref rp
  have hh := chordSq_upper k kp
  have hl : lam ≤ t := ofQ_le_ofQ (ff_gap_adjacent_le_inv_square k)
  have hR : (𝟘 : F) ≤ r*r := c109_mul_self_nonneg _
  have hH : (𝟘 : F) ≤ h*h := c109_mul_self_nonneg _
  have hP : (𝟘 : F) ≤ P := TreeR.le_trans hR hr
  have ht : (𝟘 : F) ≤ t := ofQ_le_ofQ (TOField.mul_nonneg
    (TOField.le_of_lt (c109_t_pos k)) (TOField.le_of_lt (c109_t_pos k)))
  have hL : (𝟘 : F) ≤ lam := ofQ_le_ofQ (TOField.le_of_lt (p3cy_adjacent_angle_strict k kp).1)
  have h₁ := TreeR.mul_le_mul_of_nonneg_left hR hh
  have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hH hh) hr
  rw [mul_comm (sixteenF*t) (r*r),mul_comm (sixteenF*t) P] at h₂
  have h₃ := TreeR.le_trans h₁ h₂
  have h4 : (𝟘 : F) ≤ fourF := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  have h₄ := TreeR.mul_le_mul_of_nonneg_left h4 hl
  have h₅ := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg hR hH) h₄
  have h₆ := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg h4 ht) h₃
  rw [mul_comm (fourF*t) ((r*r)*(h*h)),mul_comm (fourF*t) (P*(sixteenF*t))] at h₆
  have h₇ := TreeR.le_trans h₅ h₆
  have he : coefficient r k = (r*r)*(h*h)*(fourF*lam) := by
    unfold coefficient
    exact polyCheck_sound (ρ := lookup [r,h,fourF,lam]) (show
      polyCheck ((a*b)*(a*b)*(c*d)) ((a*a)*(b*b)*(c*d)) = true by decide +kernel)
  rw [he]
  have h64 : ofQ (c109Sixteen*((𝟙+𝟙)*(𝟙+𝟙))) = sixteenF*fourF := by
    unfold c109Sixteen
    simp only [ofQ_mul,ofQ_add,ofQ_one]
  rw [ofQ_mul,ofQ_mul,h64,ofQ_mul]
  change (r*r)*(h*h)*(fourF*lam) ≤ (sixteenF*fourF)*P*(t*t)
  have hfinal : P*(sixteenF*t)*(fourF*t) = (sixteenF*fourF)*P*(t*t) :=
    polyCheck_sound (ρ := lookup [P,sixteenF,fourF,t]) (show
      polyCheck (a*(b*d)*(c*d)) ((b*c)*a*(d*d)) = true by decide +kernel)
  rw [← hfinal]
  exact h₇

def windowCap (n : Q) : F := ofQ (c109Sixteen*((𝟙+𝟙)*(𝟙+𝟙))*(inv n*inv n))

theorem growing_coefficient (ref k : TreeN) (rp : Child (r248Arity ref)) (kp : Child (r248Arity k))
    (n : Q) (hn : 𝟘 < n) (hp : pQ ref = n*n) (hq : n*n*n ≤ pQ k*pQ k) :
    coefficient (reciprocalTick ref) k ≤ windowCap n := by
  have hu := reference_coefficient_bound ref k rp kp
  let t := T k*T k
  let v := inv n
  have hn' := (TOField.ne_of_lt hn).symm
  have hnn := TOField.mul_pos hn hn
  have hn3 := TOField.mul_pos hnn hn
  have hk' := (TOField.ne_of_lt (c109_P_pos k)).symm
  have hi := TOField.inv_le_inv hn3 hq
  rw [inv_mul_distrib hk' hk',inv_mul_distrib (TOField.ne_of_lt hnn).symm hn',
    inv_mul_distrib hn' hn'] at hi
  change t ≤ v*v*v at hi
  have ht : (𝟘 : Q) ≤ t := TOField.mul_nonneg
    (TOField.le_of_lt (c109_t_pos k)) (TOField.le_of_lt (c109_t_pos k))
  have hsq := TOField.mul_le_mul ht hi ht hi
  have hm := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.mul_pos hnn hnn)) hsq
  have hnorm : (n*n)*(n*n)*((v*v*v)*(v*v*v)) = v*v := by
    have he : (n*n)*(n*n)*((v*v*v)*(v*v*v)) =
      ((n*v)*(n*v))*((n*v)*(n*v))*(v*v) :=
      polyCheck_sound (ρ := lookup [n,v]) (show
        polyCheck ((a*a)*(a*a)*((b*b*b)*(b*b*b))) (((a*b)*(a*b))*((a*b)*(a*b))*(b*b)) = true by decide +kernel)
    rw [he,mul_inv_cancel' hn',one_mul,one_mul,one_mul]
  rw [hnorm] at hm
  let K := c109Sixteen*((𝟙+𝟙)*(𝟙+𝟙))
  have hK : (𝟘 : Q) ≤ K := by
    unfold K c109Sixteen
    have h4 := TOField.mul_nonneg c109_two_nonneg c109_two_nonneg
    exact TOField.mul_nonneg (TOField.mul_nonneg h4 h4) h4
  have hfinal := TOField.mul_le_mul_of_nonneg_left hK hm
  rw [← mul_assoc K] at hfinal
  change coefficient (reciprocalTick ref) k ≤ ofQ (K*(pQ ref*pQ ref)*(t*t)) at hu
  rw [hp] at hu
  exact TreeR.le_trans hu (ofQ_le_ofQ hfinal)

theorem growing_bank (p u : OmegaNode o) (bs : List ParallelClockWord.Block)
    (hs : ParallelClockWord.separated bs)
    (f g' : ParallelClockWord.Block → OmegaHaarNamedEnergyCompletion p)
    (ref : TreeN) (rp : Child (r248Arity ref)) (n : Q) (hn : 𝟘 < n)
    (hr : pQ ref = n*n)
    (h : ∀ b' ∈ bs, ∃ (i k : TreeN) (port : Child (r248Arity k)) (x y : F),
      b' = ParallelClockWord.actualBlock u i k port ∧
      f b' = ParallelClockWord.chartAt p u i k port x y ∧
      g' b' = ParallelClockWord.chartAt p u i k port (x+tick k*y) (y + -(tick k*x)) ∧
      n*n*n ≤ pQ k*pQ k) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_scale p (reciprocalTick ref)
      (omegaHaarCompletion_difference p
        (ParallelClockWord.run p bs (ParallelClockEnergy.bank p f bs)) (ParallelClockEnergy.bank p g' bs))) ≤
      windowCap n * omegaHaarCompletion_energy p (ParallelClockEnergy.bank p f bs) := by
  apply common_chart_generator p u bs hs f g' (reciprocalTick ref) (windowCap n)
  intro b' hb
  obtain ⟨i,k,port,x,y,hb',hf,hg,hk⟩ := h b' hb
  exact ⟨i,k,port,x,y,hb',hf,hg,growing_coefficient ref k rp port n hn hr hk⟩

end LocalStar.Rootless.ChordGeneratorRate
