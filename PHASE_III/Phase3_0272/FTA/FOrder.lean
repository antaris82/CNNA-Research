import Phase3_0272.FTA.Scan

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar

abbrev F := TreeR QStar
def δ (k : TreeN) : F := ofQ (eps k)

scoped instance lele : Trans (α := F) (β := F) (γ := F) LE.le LE.le LE.le := ⟨TreeR.le_trans⟩
scoped instance lelt : Trans (α := F) (β := F) (γ := F) LE.le LT.lt LT.lt := ⟨TreeR.lt_of_le_of_lt⟩
scoped instance ltle : Trans (α := F) (β := F) (γ := F) LT.lt LE.le LT.lt := ⟨TreeR.lt_of_lt_of_le⟩
scoped instance ltlt : Trans (α := F) (β := F) (γ := F) LT.lt LT.lt LT.lt := ⟨TreeR.lt_trans⟩

variable {a b c d : F}

theorem z1 : (𝟘:F) < 𝟙 := TreeR.zero_lt_one
theorem weak (h : a < b) : a ≤ b := TreeR.le_of_lt h
theorem refl (a : F) : a ≤ a := TreeR.le_refl a
theorem dp (k : TreeN) : (𝟘:F) < δ k := by
    unfold δ
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (eps_pos _)
theorem twice (k : TreeN) : δ (s k) + δ (s k) = δ k := by
    unfold δ
    rw [← ofQ_add,eps_succ_add]
theorem decr (k : TreeN) : δ (s k) < δ k := ofQ_lt_ofQ (eps_succ_lt _)
theorem dmono {i j : TreeN} (h : TreeN.PathLE i j) : δ j ≤ δ i := ofQ_le_ofQ (eps_le_eps h)

theorem exists_d (ha : 𝟘 < a) : ∃ k, δ k < a := by
    obtain ⟨q,hq,h⟩ := exists_rat_between ha
    rw [← ofQ_zero] at hq
    obtain ⟨k,hk⟩ := exists_eps_lt (lt_of_ofQ_lt hq)
    exact ⟨k,TreeR.lt_trans (ofQ_lt_ofQ hk) h⟩

theorem ar (c : F) (h : a ≤ b) : a+c ≤ b+c := TreeR.add_le_add_right c h
theorem al (c : F) (h : a ≤ b) : c+a ≤ c+b := TreeR.add_le_add_left c h
theorem aa (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := TreeR.add_le_add h g
theorem sr (c : F) (h : a < b) : a+c < b+c := TreeR.add_lt_add_right c h
theorem sl (c : F) (h : a < b) : c+a < c+b := by
    rw [add_comm c,add_comm c b]
    exact sr _ h
theorem sa (h : a < b) (g : c ≤ d) : a+c < b+d := TreeR.lt_of_lt_of_le (sr _ h) (al _ g)
theorem plus (h : 𝟘 ≤ b) : a ≤ a+b := by
    have H := al a h
    rw [add_zero] at H
    exact H
theorem plus' (h : 𝟘 ≤ b) : a ≤ b+a := by rw [add_comm]; exact plus h
theorem pl (h : 𝟘 < b) : a < a+b := by
    have H := sl a h
    rw [add_zero] at H
    exact H
theorem sums (h : 𝟘 ≤ a) (g : 𝟘 ≤ b) : 𝟘 ≤ a+b := TreeR.le_trans h (plus g)
theorem sump (h : 𝟘 < a) (g : 𝟘 ≤ b) : 𝟘 < a+b := TreeR.lt_of_lt_of_le h (plus g)
theorem prod (h : 𝟘 ≤ a) (g : 𝟘 ≤ b) : 𝟘 ≤ a*b := by
    have H := TreeR.mul_le_mul_of_nonneg_left h g
    rw [mul_zero] at H
    exact H
theorem pp (h : 𝟘 < a) (g : 𝟘 < b) : 𝟘 < a*b := TreeR.mul_pos h g
theorem ml (g : 𝟘 ≤ c) (h : a ≤ b) : c*a ≤ c*b := TreeR.mul_le_mul_of_nonneg_left g h
theorem mr (g : 𝟘 ≤ c) (h : a ≤ b) : a*c ≤ b*c := by
    rw [mul_comm _ c,mul_comm b c]
    exact ml g h
theorem mm (ha : 𝟘 ≤ a) (hc : 𝟘 ≤ c) (h : a ≤ b) (g : c ≤ d) : a*c ≤ b*d :=
    TreeR.le_trans (ml ha g) (mr (TreeR.le_trans hc g) h)
theorem subp (h : a < b) : 𝟘 < b + -a := by
    have H := sr (-a) h
    rw [add_neg_cancel] at H
    exact H
theorem back (h : a+c ≤ b+c) : a ≤ b := by
    have H := ar (-c) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at H
    exact H
theorem sback (h : a+c < b+c) : a < b := by
    have H := sr (-c) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at H
    exact H

theorem gap (h : a < b) : ∃ k, a + δ k < b := by
    obtain ⟨k,hk⟩ := exists_d (subp h)
    have H := sr a hk
    rw [add_assoc,neg_add_cancel,add_zero,add_comm] at H
    exact ⟨k,H⟩

theorem common (h : 𝟘 < a) (g : 𝟘 < b) : ∃ t : F, 𝟘 < t ∧ t < a ∧ t < b := by
    obtain ⟨i,hi⟩ := exists_d h
    obtain ⟨j,hj⟩ := exists_d g
    exact ⟨_,dp (TreeN.maxN i j),TreeR.lt_of_le_of_lt (dmono (TreeN.le_maxN_left _ _)) hi,
        TreeR.lt_of_le_of_lt (dmono (TreeN.le_maxN_right _ _)) hj⟩

theorem scaleSmall (h : 𝟘 ≤ a) (g : 𝟘 < b) : ∃ t : F, 𝟘 < t ∧ t*a < b := by
    have hpos := sump z1 h
    obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr hpos)
    have up : 𝟘 < u := by
        rcases TreeR.apart_of_mul_eq_one ((mul_comm u _).trans hu) with hn|hp
        · have hb := TreeR.mul_lt_mul_of_pos_left hpos hn
          rw [hu,mul_zero] at hb
          exact False.elim (TreeR.not_lt_of_le (weak z1) hb)
        · exact hp
    refine ⟨b*u,pp g up,?_⟩
    rw [mul_assoc,mul_comm u]
    have hl := TreeR.mul_lt_mul_of_pos_left up (show a < 𝟙+a by rw [add_comm];exact pl z1)
    rw [mul_comm u (𝟙+a),hu,mul_comm] at hl
    have H := TreeR.mul_lt_mul_of_pos_left g hl
    rw [mul_one] at H
    exact H
end CNNA.WordPolar.Track.FTA
