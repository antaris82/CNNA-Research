import Phase3_0272.FTA.FOrder

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar

variable {a b c d t : F}

theorem smaller (h : 𝟘 < a) : ∃ t : F, 𝟘 < t ∧ t+t < a := by
    obtain ⟨i,hi⟩ := exists_d h
    exact ⟨_, dp (s i),by rw [twice]; exact hi⟩

theorem opp (h : a ≤ b) : -b ≤ -a := by
    have H := ar (-a + -b) h
    rw [← add_assoc,add_neg_cancel,zero_add,add_left_comm b,add_neg_cancel,add_zero] at H
    exact H

theorem exLarge (a : F) (h : 𝟘 < b) : ∃ n, a < natR n * b := by
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr h)
    obtain ⟨n,hn⟩ := TreeR.archimedean (u*a)
    have H := TreeR.mul_lt_mul_of_pos_left h hn
    rw [← mul_assoc,hu,one_mul,mul_comm] at H
    exact ⟨n,H⟩

theorem nnat (n : TreeN) : (𝟘:F) ≤ natR n := ofQ_le_ofQ (TOField.natCast_nonneg n)
theorem nstep (n : TreeN) : (natR (s n) : F) = 𝟙 + natR n := by
    change ofQ ((𝟙:Q)+natCast n) = _
    rw [ofQ_add,ofQ_one]
    rfl

theorem unitD (i : TreeN) : δ i ≤ 𝟙 := by
    have h := dmono (TreeN.zero_le i)
    unfold δ at h
    rw [eps_zero,ofQ_one] at h
    exact h

theorem sqmono (ha : 𝟘 ≤ a) (h : a ≤ b) : a*a ≤ b*b := mm ha ha h h

theorem sqstrict (ha : 𝟘 ≤ a) (h : a < b) : a*a < b*b :=
    TreeR.lt_of_le_of_lt (mr ha (weak h)) (TreeR.mul_lt_mul_of_pos_left (TreeR.lt_of_le_of_lt ha h) h)

theorem sqreflect (ha : 𝟘 ≤ a) (h : a*a < b*b) (hb : 𝟘 ≤ b) : a < b := by
    have ha' := sums hb ha
    obtain ⟨k,hk⟩ := gap h
    obtain ⟨u,hu,h1⟩ := scaleSmall ha' (dp k)
    rcases lt_cotrans b (pl (a:=a) hu) with good|bad
    · exact good
    have H := mr ha' (weak bad)
    rw [right_distrib, left_distrib, left_distrib a, mul_comm b a, add_comm (a*b), add_right_comm (a*a)] at H
    exact False.elim (TreeR.not_lt_of_le (back H) (TreeR.lt_trans (sl _ h1) hk))

theorem squareToLinear (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) (hb' : b ≤ c)
        (ht : 𝟘 ≤ t) (hd : t*(c+c) < d) (h : a*a + d ≤ b*b) : a + t ≤ b := by
    have l : a ≤ b := TreeR.le_of_not_lt (fun hba => by
        have hc := TreeR.le_trans hb hb'
        have hd' := TreeR.lt_of_le_of_lt (prod ht (sums hc hc)) hd
        exact TreeR.not_lt_of_le (TreeR.le_trans (plus (weak hd')) h) (sqstrict hb hba))
    apply TreeR.le_of_not_lt
    intro bad
    have hh := mr (sums hb ha) (weak bad)
    rw [right_distrib, left_distrib, left_distrib a, mul_comm b a, add_comm (a*b), add_right_comm (a*a)] at hh
    have hm := ml ht (aa hb' (TreeR.le_trans l hb'))
    exact TreeR.not_lt_of_le (back hh) (TreeR.lt_of_lt_of_le (sl _ (TreeR.lt_of_le_of_lt hm hd)) h)

def powR (t : F) : TreeN → F
    | [] => 𝟙
    | _::k => t * powR t k

theorem powpos (h : 𝟘 < t) (k : TreeN) : 𝟘 < powR t k := by
    induction k with
    | nil => exact z1
    | cons _ _ ih => exact pp h ih

theorem powle (h : 𝟘 ≤ t) (l : t ≤ 𝟙) (k : TreeN) : powR t k ≤ 𝟙 := by
    induction k with
    | nil => exact refl _
    | cons _ _ ih =>
        exact TreeR.le_trans (ml h ih) (by rw [mul_one]; exact l)

theorem powstep (h : 𝟘 ≤ t) (l : t ≤ 𝟙) (k : TreeN) : powR t (s k) ≤ t :=
    TreeR.le_trans (ml h (powle h l k)) (by rw [mul_one]; exact refl _)

end CNNA.WordPolar.Track.FTA
