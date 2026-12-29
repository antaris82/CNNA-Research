import ChordGeneratorRate

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordRateMatching
open ChordGenerator ChordGeneratorRate PolyId
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "a" => PE.var o
local notation "b" => PE.var (s o)
local notation "c" => PE.var (s (s o))
local notation "d" => PE.var (s (s (s o)))
local notation "two" => (PE.one+PE.one)
local notation "four" => (two*two)
local notation "twoF" => ((𝟙 : F)+𝟙)
local notation "fourF" => (twoF*twoF)
local notation "sixteenF" => (fourF*fourF)
local notation "T" => c109T
local notation "P" => r249P
local notation "L" => ffGapAdjacent

def alpha (k : TreeN) : F := ofQ (P k)*tick k
def rate (ref k : TreeN) : F := reciprocalTick ref * tick k
def ratio (ref k : TreeN) : F := ofQ (P ref*T k)

theorem alpha_nonneg (k : TreeN) (port : Child (r248Arity k)) : (𝟘 : F) ≤ alpha k :=
  c109_mul_nonneg (ofQ_le_ofQ (TOField.le_of_lt (c109_P_pos k))) (tick_nonneg k port)

theorem alpha_square (k : TreeN) (port : Child (r248Arity k)) :
    alpha k*alpha k = sixteenF*((𝟙 + -ofQ (T k))*(𝟙 + -ofQ (L k))) := by
  unfold alpha
  rw [← r84C_idP,tick_square k port]
  have he : ofQ (ffAngleEnergyQ (L k)) = (𝟙 + -ofQ (L k))*ofQ (L k) := by
    unfold ffAngleEnergyQ
    rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
  rw [he]
  have hl : ofQ (L k) = (ofQ (T k)*ofQ (T k))*(𝟙 + -ofQ (T k)) := by
    rw [c109_lam_t]
    simp only [ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
  rw [hl]
  let p := ofQ (P k)
  let t := ofQ (T k)
  let z := 𝟙 + -((t*t)*(𝟙 + -t))
  have hp : p*t=𝟙 := by
    rw [← ofQ_mul,c109_Pt,ofQ_one]
  change (p*p)*(sixteenF*(z*((t*t)*(𝟙 + -t)))) = sixteenF*((𝟙 + -t)*z)
  have hf : (p*p)*(sixteenF*(z*((t*t)*(𝟙 + -t)))) =
      ((p*t)*(p*t))*(sixteenF*((𝟙 + -t)*z)) :=
    polyCheck_sound (ρ := lookup [p,t,z]) (show
      polyCheck ((a*a)*((four*four)*(c*((b*b)*(PE.one + -b)))))
        (((a*b)*(a*b))*((four*four)*((PE.one + -b)*c))) = true by decide +kernel)
  rw [hf,hp,mul_one,one_mul]

theorem alpha_lower (k : TreeN) (port : Child (r248Arity k)) :
    (𝟙 : F) ≤ alpha k := by
  apply c109_one_le_of_sq (alpha_nonneg k port)
  unfold alpha
  rw [← r84C_idP,← ofQ_mul]
  exact chordSq_lower k port

theorem alpha_upper (k : TreeN) (port : Child (r248Arity k)) :
    alpha k ≤ fourF := by
  apply r67C_le_of_sq_le _ _ (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
  rw [alpha_square k port]
  have h := p3cy_adjacent_angle_strict k port
  change (𝟘 : Q) < L k ∧ L k < 𝟙 at h
  have ht : (𝟘 : Q) ≤ 𝟙 + -T k := by
    have hi := c109_one_sub_two_t k
    have hh := c109_q_add_nonneg hi (TOField.le_of_lt (c109_t_pos k))
    have he : 𝟙 + -(T k+T k)+T k = 𝟙 + -T k :=
      polyCheck_sound (ρ := lookup [T k]) (show
        polyCheck (PE.one + -(a+a)+a) (PE.one + -a) = true by decide +kernel)
    rwa [he] at hh
  have ht1 : (𝟙 : Q) + -T k ≤ 𝟙 := by
    have hh := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt (c109_t_pos k)))
    rwa [neg_zero,add_zero] at hh
  have hl : (𝟘 : Q) ≤ 𝟙 + -L k := TOField.sub_nonneg_of_le (TOField.le_of_lt h.2)
  have hl1 : (𝟙 : Q) + -L k ≤ 𝟙 := by
    have hh := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt h.1))
    rwa [neg_zero,add_zero] at hh
  have hp := TOField.mul_le_mul ht ht1 hl hl1
  rw [one_mul] at hp
  have hh := ofQ_le_ofQ hp
  rw [ofQ_mul,ofQ_add,ofQ_add,ofQ_neg,ofQ_neg,ofQ_one] at hh
  have h16 := c109_mul_nonneg (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
    (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
  have hg := TreeR.mul_le_mul_of_nonneg_left h16 hh
  rwa [mul_one] at hg

theorem alpha_deficit (k : TreeN) (port : Child (r248Arity k)) :
    fourF + -alpha k ≤ fourF*(ofQ (T k)+ofQ (L k)) := by
  let t := ofQ (T k)
  let l := ofQ (L k)
  let z := alpha k
  have htl : (𝟘 : F) ≤ t*l := c109_mul_nonneg
    (ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos k)))
    (ofQ_le_ofQ (TOField.le_of_lt (p3cy_adjacent_angle_strict k port).1))
  have h16 := c109_mul_nonneg (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
    (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
  have hh := TreeR.mul_le_mul_of_nonneg_left h16 htl
  change (𝟘 : F) ≤ sixteenF*(t*l) at hh
  have he : sixteenF*((𝟙 + -t)*(𝟙 + -l)) + -(sixteenF*(𝟙 + -(t+l))) = sixteenF*(t*l) :=
    polyCheck_sound (ρ := lookup [t,l]) (show
      polyCheck ((four*four)*((PE.one + -a)*(PE.one + -b)) + -((four*four)*(PE.one + -(a+b))))
        ((four*four)*(a*b)) = true by decide +kernel)
  rw [← he,← alpha_square k port] at hh
  have hlow := c109_le_of_sub_nonneg hh
  have hup := TreeR.mul_le_mul_of_nonneg_left (alpha_nonneg k port) (alpha_upper k port)
  rw [mul_comm z fourF] at hup
  have h := TreeR.le_trans hlow hup
  have h4 : (𝟘 : F) < fourF := TreeR.mul_pos
    (by have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h)
    (by have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h)
  change fourF + -z ≤ fourF*(t+l)
  apply TreeR.le_of_not_lt
  intro hc
  have hd := TreeR.mul_lt_mul_of_pos_left h4 hc
  have h₁ : fourF*(fourF + -z) = sixteenF + -(fourF*z) :=
    polyCheck_sound (ρ := lookup [z]) (show polyCheck (four*(four + -a)) (four*four + -(four*a)) = true by decide +kernel)
  have h₂ : fourF*(fourF*(t+l)) = sixteenF*(t+l) :=
    polyCheck_sound (ρ := lookup [t,l]) (show polyCheck (four*(four*(a+b))) ((four*four)*(a+b)) = true by decide +kernel)
  rw [h₁,h₂] at hd
  have h₃ := TreeR.add_lt_add_right (-(sixteenF*(t+l)) + fourF*z) hd
  have h₄ : sixteenF + -(fourF*z) + (-(sixteenF*(t+l)) + fourF*z) =
      sixteenF*(𝟙 + -(t+l)) :=
    polyCheck_sound (ρ := lookup [t,l,z]) (show
      polyCheck (four*four + -(four*c) + (-((four*four)*(a+b))+four*c))
        ((four*four)*(PE.one + -(a+b))) = true by decide +kernel)
  have h₅ : sixteenF*(t+l) + (-(sixteenF*(t+l)) + fourF*z) = fourF*z :=
    polyCheck_sound (ρ := lookup [t,l,z]) (show
      polyCheck ((four*four)*(a+b) + (-((four*four)*(a+b))+four*c)) (four*c) = true by decide +kernel)
  rw [h₅,h₄] at h₃
  exact TreeR.not_lt_of_le h h₃

theorem alpha_rate_identity (ref k : TreeN) (rp : Child (r248Arity ref)) :
    alpha ref * rate ref k = ratio ref k * alpha k := by
  unfold alpha rate ratio
  let pr := ofQ (P ref)
  let pk := ofQ (P k)
  let t := ofQ (T k)
  let h := tick ref
  let r := reciprocalTick ref
  let g := tick k
  have he : (pr*h)*(r*g) = (r*h)*(pr*g) :=
    polyCheck_sound (ρ := lookup [pr,h,r,g]) (show
      polyCheck ((a*b)*(c*d)) ((c*b)*(a*d)) = true by decide +kernel)
  have hf : (pr*t)*(pk*g) = (pk*t)*(pr*g) :=
    polyCheck_sound (ρ := lookup [pr,t,pk,g]) (show
      polyCheck ((a*b)*(c*d)) ((c*b)*(a*d)) = true by decide +kernel)
  have hp : pk*t=𝟙 := by rw [← ofQ_mul,c109_Pt,ofQ_one]
  change (pr*h)*(r*g) = ofQ (P ref*T k)*(pk*g)
  rw [ofQ_mul,he,hf,reciprocal_tick ref rp,hp,one_mul]

private theorem scaled_cancel (x y z : F) (h : 𝟙 ≤ z) (hy : (𝟘 : F) ≤ y)
    (hx : z*x ≤ y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hc
  have hpos := TreeR.lt_of_le_of_lt hy hc
  have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) h
  rw [mul_one,mul_comm x z] at h₁
  exact TreeR.not_lt_of_le (TreeR.le_trans h₁ hx) hc

theorem signed_rate_bound (ref k : TreeN) (rp : Child (r248Arity ref)) (kp : Child (r248Arity k)) :
    rate ref k + -ratio ref k ≤ ratio ref k*(fourF*(ofQ (T ref)+ofQ (L ref))) ∧
    ratio ref k + -rate ref k ≤ ratio ref k*(fourF*(ofQ (T k)+ofQ (L k))) := by
  let A := alpha ref
  let B := alpha k
  let R := rate ref k
  let S := ratio ref k
  have hS : (𝟘 : F) ≤ S := ofQ_le_ofQ
    (TOField.mul_nonneg (TOField.le_of_lt (c109_P_pos ref)) (TOField.le_of_lt (c109_t_pos k)))
  have h4 := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  have dA := alpha_deficit ref rp
  have dB := alpha_deficit k kp
  have hA := alpha_upper ref rp
  have hB := alpha_upper k kp
  have d₁ := TreeR.le_trans (TreeR.add_le_add_right (-A) hB) dA
  have d₂ := TreeR.le_trans (TreeR.add_le_add_right (-B) hA) dB
  have m₁ := TreeR.mul_le_mul_of_nonneg_left hS d₁
  have m₂ := TreeR.mul_le_mul_of_nonneg_left hS d₂
  have e₁ : A*(R + -S) = S*(B + -A) := by
    have hh : A*(R + -S) = A*R + -(A*S) :=
      polyCheck_sound (ρ := lookup [A,R,S]) (show polyCheck (a*(b + -c)) (a*b + -(a*c)) = true by decide +kernel)
    rw [hh,alpha_rate_identity ref k rp]
    exact polyCheck_sound (ρ := lookup [S,B,A]) (show
      polyCheck (a*b + -(c*a)) (a*(b + -c)) = true by decide +kernel)
  have e₂ : A*(S + -R) = S*(A + -B) := by
    have hh : A*(S + -R) = A*S + -(A*R) :=
      polyCheck_sound (ρ := lookup [A,S,R]) (show polyCheck (a*(b + -c)) (a*b + -(a*c)) = true by decide +kernel)
    rw [hh,alpha_rate_identity ref k rp]
    exact polyCheck_sound (ρ := lookup [S,A,B]) (show
      polyCheck (b*a + -(a*c)) (a*(b + -c)) = true by decide +kernel)
  have hn (j : TreeN) (c' : Child (r248Arity j)) :
      (𝟘 : F) ≤ S*(fourF*(ofQ (T j)+ofQ (L j))) :=
    c109_mul_nonneg hS (c109_mul_nonneg h4 (c109_add_nonneg
        (ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos j)))
        (ofQ_le_ofQ (TOField.le_of_lt (p3cy_adjacent_angle_strict j c').1))))
  rw [← e₁] at m₁
  rw [← e₂] at m₂
  exact ⟨scaled_cancel _ _ _ (alpha_lower ref rp) (hn ref rp) m₁,
    scaled_cancel _ _ _ (alpha_lower ref rp) (hn k kp) m₂⟩

def rateCap (n : Q) : F := ofQ (((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*inv n)

theorem growing_rate_bound (ref k : TreeN) (rp : Child (r248Arity ref)) (kp : Child (r248Arity k))
    (n : Q) (hn : 𝟙 ≤ n) (hr : P ref = n*n) (hk : n*n*n ≤ P k*P k) :
    rate ref k + -ratio ref k ≤ rateCap n ∧ ratio ref k + -rate ref k ≤ rateCap n := by
  have hn0 := TOField.lt_of_lt_of_le TOField.zero_lt_one hn
  have hn2 := TOField.mul_pos hn0 hn0
  have hn3 := TOField.mul_pos hn2 hn0
  have hq := c109_P_pos k
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hn2) hn
  rw [mul_one] at hh
  have hsq := TOField.le_trans hh hk
  have hnq : n ≤ P k := by
    rcases TOField.lt_or_le (P k) n with hl | he
    · have h1 := TOField.mul_lt_mul_of_pos_left hq hl
      have h2 := TOField.mul_lt_mul_of_pos_left hn0 hl
      rw [mul_comm n (P k)] at h2
      exact False.elim (TOField.not_lt_of_le hsq (TOField.lt_trans h1 h2))
    · exact he
  have hqinv : T k ≤ inv n := TOField.inv_le_inv hn0 hnq
  have hInv := TOField.inv_le_inv hn3 hk
  have hn' := (TOField.ne_of_lt hn0).symm
  have hq' := (TOField.ne_of_lt hq).symm
  rw [inv_mul_distrib hq' hq',inv_mul_distrib (TOField.ne_of_lt hn2).symm hn',
    inv_mul_distrib hn' hn'] at hInv
  have hmul := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hn2) hInv
  have he : (n*n)*((inv n*inv n)*inv n) = inv n := by
    have he' : (n*n)*((inv n*inv n)*inv n) = ((n*inv n)*(n*inv n))*inv n :=
      polyCheck_sound (ρ := lookup [n,inv n]) (show polyCheck ((a*a)*((b*b)*b)) (((a*b)*(a*b))*b) = true by decide +kernel)
    rw [he',mul_inv_cancel' hn',one_mul,one_mul]
  rw [he,← hr] at hmul
  let S := ratio ref k
  have hS : (𝟘 : F) ≤ S := ofQ_le_ofQ (TOField.mul_nonneg (TOField.le_of_lt (c109_P_pos ref))
    (TOField.le_of_lt (c109_t_pos k)))
  have hpat : S*ofQ (T ref) = ofQ (T k) := by
    unfold S ratio
    rw [← ofQ_mul, mul_right_comm (P ref) (T k), c109_Pt, one_mul]
  have hqt : S*ofQ (T k) ≤ ofQ (inv n) := by
    unfold S ratio
    rw [← ofQ_mul,mul_assoc]
    exact ofQ_le_ofQ hmul
  have hprev : S*ofQ (T ref) ≤ ofQ (inv n) := by
    rw [hpat]
    exact ofQ_le_ofQ hqinv
  have hbound (j : TreeN) (hj : S*ofQ (T j) ≤ ofQ (inv n)) :
      S*(fourF*(ofQ (T j)+ofQ (L j))) ≤ rateCap n := by
    have hL : ofQ (L j) ≤ ofQ (T j) := ofQ_le_ofQ (ff_gap_adjacent_le_inv j)
    have hh := TreeR.add_le_add_left (ofQ (T j)) hL
    have h4 := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
    have h1 := TreeR.mul_le_mul_of_nonneg_left hS (TreeR.mul_le_mul_of_nonneg_left h4 hh)
    have h2 : S*(fourF*(ofQ (T j)+ofQ (T j))) = (twoF*fourF)*(S*ofQ (T j)) :=
      polyCheck_sound (ρ := lookup [S,ofQ (T j)]) (show
        polyCheck (a*(four*(b+b))) ((two*four)*(a*b)) = true by decide +kernel)
    change S*(fourF*(ofQ (T j)+ofQ (L j))) ≤ S*(fourF*(ofQ (T j)+ofQ (T j))) at h1
    rw [h2] at h1
    have h8 := c109_mul_nonneg omegaRealTwo_nonneg h4
    have h3 := TreeR.mul_le_mul_of_nonneg_left h8 hj
    have hc : rateCap n = (twoF*fourF)*ofQ (inv n) := by
      unfold rateCap
      simp only [ofQ_mul,ofQ_add,ofQ_one]
    rw [hc]
    exact TreeR.le_trans h1 h3
  have hs := signed_rate_bound ref k rp kp
  exact ⟨TreeR.le_trans hs.1 (hbound ref hprev),TreeR.le_trans hs.2 (hbound k hqt)⟩

end LocalStar.Rootless.ChordRateMatching
