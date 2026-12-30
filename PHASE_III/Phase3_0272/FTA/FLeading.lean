import Phase3_0272.FTA.FDirection

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

theorem projected (p a u : C) (k : TreeN) {l d b : F} (hl : 𝟘 < l)
        (ht : M (pw u k) = 𝟙)
        (h : (conj p*a*pw u k).1 < -d) (ha : M a ≤ b) (hb : l*(b*b) < d) :
        let v := p + real l * (pw u k * a)
        M v * M v + l*d ≤ M p*M p := by
    intro v
    let x := pw u k * a
    have H : (conj p*x).1 ≤ -d := by
        unfold x
        rw [mul_comm (pw u k),← mul_assoc]
        exact weak h
    have hmag : M x = M a := by rw [show x = pw u k * a from rfl,times,ht,one_mul]
    have Hb : l*(M x*M x) ≤ d := by
        rw [hmag]
        exact TreeR.le_trans (ml (weak hl) (sqmono (nz _) ha)) (weak hb)
    have hsum := aa (aa H H) Hb
    rw [add_assoc (-d),neg_add_cancel,add_zero] at hsum
    have hstep := ml (weak hl) hsum
    unfold v
    rw [expansion,add_assoc]
    have hc := ar (l*d) hstep
    rw [mul_neg,neg_add_cancel] at hc
    exact TreeR.le_trans (al _ hc) (by rw [add_zero]; exact refl _)

theorem powerUnit (u : C) (hu : M u = 𝟙) (k : TreeN) : M (pw u k) = 𝟙 := by
    induction k with
    | nil => exact oneM
    | cons j k ih =>
        change M (u * pw u k) = _
        rw [times,hu,ih,one_mul]

theorem leading (k : TreeN) (b e a0 H : F) (bb : 𝟘 ≤ b) (he : 𝟘 < e)
        (h0 : 𝟘 < a0) (hh : 𝟘 ≤ H) :
        ∃ drop : F, 𝟘 < drop ∧ ∀ p a : C, e ≤ M p → M p ≤ b → a0 ≤ M a → M a ≤ b →
        ∃ w : C, M w ≤ 𝟙 ∧ ∀ j : C, M j ≤ H →
            M (p + pw w (s k)*(w*j+a)) + drop ≤ M p := by
    obtain ⟨d,hd,d2⟩ := smaller (pp he h0)
    obtain ⟨q,hq,hqb⟩ := scaleSmall (sums bb bb) hd
    obtain ⟨q',hq',hqq⟩ := smaller hq
    obtain ⟨x,hx,hx'⟩ := scaleSmall (prod bb bb) hd
    obtain ⟨y,hy,hy'⟩ := scaleSmall hh hq'
    obtain ⟨r,hr,rx,ry⟩ := common hx hy
    obtain ⟨t,ht,tr,t1⟩ := common hr z1
    let l := powR t (s k)
    have hl : 𝟘 < l := powpos ht _
    have lt' : l ≤ t := powstep (weak ht) (weak t1) _
    have lb : l*(b*b) < d := calc
        _ ≤ x*(b*b) := mr (prod bb bb) (TreeR.le_trans lt' (weak (TreeR.lt_trans tr rx)))
        _ < d := hx'
    have ltH : t*H ≤ q' := TreeR.le_trans (mr hh (weak (TreeR.lt_trans tr ry))) (weak hy')
    refine ⟨l*q',pp hl hq',?_⟩
    intro p a ep bp aa0 ba
    have lo : d+d < M (conj p*a) := by
        rw [times,show M (conj p) = M p from NativePhaseMetric.mod_inv p]
        exact TreeR.lt_of_lt_of_le d2 (mm (weak he) (weak h0) ep aa0)
    obtain ⟨u,hu,hs⟩ := turnAgainst _ k d hd lo
    let w := real t*u
    let A := pw w (s k)
    have mw : M w = t := by
        unfold w
        rw [times,hu,mul_one,real_modulus,absR_of_nonneg (weak ht)]
    have ma : M A = l := by
        unfold A l
        rw [powerMag,mw]
    have step : M (p+A*a) + l*q ≤ M p := by
        have hsq := projected p a u (s k) hl (powerUnit u hu _) hs ba lb
        have eq : A*a = real l * (pw u (s k)*a) := by
            unfold A w l
            rw [power_mul,powerReal,mul_assoc]
        have hlq := TreeR.mul_lt_mul_of_pos_left hl hqb
        rw [← mul_assoc] at hlq
        rw [eq]
        exact squareToLinear (nz _) (nz _) bp (weak (pp hl hq)) hlq hsq
    refine ⟨w,by rw [mw]; exact weak t1,?_⟩
    intro j hj
    have bd : M (A*(w*j)) ≤ l*q' := by
        rw [times,ma,times,mw]
        exact ml (weak hl) (TreeR.le_trans (ml (weak ht) hj) ltH)
    change M (p+A*(w*j+a)) + l*q' ≤ _
    rw [left_distrib, add_comm (A*(w*j)),← add_assoc]
    refine TreeR.le_trans (ar _ (TreeR.le_trans (triangle _ _) (al _ bd))) ?_
    rw [add_assoc, ← left_distrib]
    exact TreeR.le_trans (al _ (ml (weak hl) (weak hqq))) step

end CNNA.WordPolar.Track.FTA
