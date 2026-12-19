import ChordCountComposition

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordCadenceDrift
open RationalChordSampler ChordCountComposition
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "N" => natR (K := QStar)

theorem natural_nonnegative (n : TreeN) : (𝟘 : F) ≤ N n :=
  ofQ_le_ofQ (TOField.natCast_nonneg n)

theorem positive_multiple_exceeds (x C : F) (hx : 𝟘 < x) :
    ∃ n : TreeN, C < N n * x := by
  obtain ⟨q,hq,hqx⟩ := TreeR.exists_rat_between hx
  have hp : (𝟘 : Q) < q := lt_of_ofQ_lt hq
  obtain ⟨n,hn⟩ := TreeR.archimedean (C * ofQ (inv q))
  have hh := TreeR.mul_lt_mul_of_pos_left hq hn
  have he : ofQ q * (C * ofQ (inv q)) = C := by
    rw [mul_left_comm,← ofQ_mul,mul_inv_cancel' (TOField.ne_of_lt hp).symm,ofQ_one,mul_one]
  rw [he,mul_comm (ofQ q)] at hh
  exact ⟨n,TreeR.lt_of_lt_of_le hh
    (TreeR.mul_le_mul_of_nonneg_left (natural_nonnegative n) (TreeR.le_of_lt hqx))⟩

theorem bounded_slope_le (x y C : F)
    (h : ∀ n : TreeN, N n * x ≤ N n * y + C) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hn
  have hp : (𝟘 : F) < x + -y := by
    change RPos (x + -y + -𝟘)
    rw [neg_zero,add_zero]
    exact hn
  obtain ⟨n,hn'⟩ := positive_multiple_exceeds (x + -y) C hp
  have hh := TreeR.add_le_add_right (-(N n*y)) (h n)
  rw [add_comm (N n*y) C,add_assoc,add_neg_cancel,add_zero,← mul_neg,← left_distrib] at hh
  exact TreeR.not_lt_of_le hh hn'

theorem read_many (b n k : TreeN) : readTick b (n*k) = N n * readTick b k := by
  change N (n*k) * chord b = _
  rw [TreeR.natR_mul,mul_assoc]
  rfl

theorem rational_many (n : TreeN) (d : Q) :
    ofQ ((natCast n : Q)*d) = N n * ofQ d := ofQ_mul _ _

def countAt (b : TreeN) (d : Q) (n : TreeN) : TreeN :=
  sampleCount b ((natCast n : Q)*d)

def bounded (b : TreeN) (d : Q) (k : TreeN) : Prop :=
  ∃ e : TreeN, ∀ n : TreeN,
    TreeN.PathLE (countAt b d n) (n*k+e) ∧ TreeN.PathLE (n*k) (countAt b d n+e)

theorem cadence_alignment (b : TreeN) (d : Q) (k : TreeN) (hd : 𝟘 ≤ d)
    (h : bounded b d k) : ofQ d = readTick b k := by
  obtain ⟨e,he⟩ := h
  have hnon (n : TreeN) : 𝟘 ≤ (natCast n : Q)*d :=
    TOField.mul_nonneg (TOField.natCast_nonneg n) hd
  apply TreeR.le_antisymm
  · apply bounded_slope_le _ _ (readTick b (s e))
    intro n
    have hh := before_next_read b ((natCast n : Q)*d) (hnon n)
    change ofQ ((natCast n : Q)*d) ≤ readTick b (s (countAt b d n)) at hh
    have hs : TreeN.PathLE (s (countAt b d n)) (s (n*k+e)) :=
      TreeN.add_le_add_left TreeN.one (he n).1
    have hr := read_mono b hs
    rw [← TreeN.add_succ,read_add,read_many] at hr
    rw [rational_many] at hh
    exact TreeR.le_trans hh hr
  · apply bounded_slope_le _ _ (readTick b e)
    intro n
    have hh := (sample_until_not_next b ((natCast n : Q)*d) (hnon n)).1
    change readTick b (countAt b d n) ≤ ofQ ((natCast n : Q)*d) at hh
    have hr := read_mono b (he n).2
    rw [read_add,read_many] at hr
    rw [rational_many] at hh
    exact TreeR.le_trans hr (TreeR.add_le_add_right _ hh)

theorem exact_at_alignment (b : TreeN) (d : Q) (k : TreeN)
    (h : ofQ d = readTick b k) (n : TreeN) : countAt b d n = n*k := by
  have ht : ofQ ((natCast n : Q)*d) = readTick b (n*k) := by
    rw [rational_many,read_many,h]
  apply sample_exact_grid
  apply ofQ_injective
  rw [ofQ_mul,ht]
  unfold readTick
  rw [← r84C_idP,chord_square,← ofQ_mul,← ofQ_mul]
  rfl

theorem bounded_iff_alignment (b : TreeN) (d : Q) (k : TreeN) (hd : 𝟘 ≤ d) :
    bounded b d k ↔ ofQ d = readTick b k := by
  constructor
  · exact cadence_alignment b d k hd
  · intro h
    refine ⟨TreeN.zero,fun n => ?_⟩
    rw [exact_at_alignment b d k h n,TreeN.add_zero]
    exact ⟨TreeN.le_refl _,TreeN.le_refl _⟩

theorem bounded_iff_squared (b : TreeN) (d : Q) (k : TreeN) (hd : 𝟘 ≤ d) :
    bounded b d k ↔ d*d = sq k * chordSq b := by
  rw [bounded_iff_alignment b d k hd]
  have hr : readTick b k * readTick b k = ofQ (sq k * chordSq b) := by
    unfold readTick
    rw [← r84C_idP,chord_square,← ofQ_mul,← ofQ_mul]
    rfl
  constructor
  · intro h
    apply ofQ_injective
    rw [ofQ_mul,h,hr]
  · intro h
    have he : ofQ d * ofQ d = readTick b k * readTick b k := by
      rw [hr,← ofQ_mul,h]
    have hn : (𝟘 : F) ≤ readTick b k :=
      r84C_mul_nonneg (natural_nonnegative k) (chord_nonneg b)
    exact TreeR.le_antisymm
      (r67C_le_of_sq_le _ _ hn (by rw [he]; exact TreeR.le_refl _))
      (r67C_le_of_sq_le _ _ (ofQ_le_ofQ hd) (by rw [he]; exact TreeR.le_refl _))

theorem positive_cadence_makes_chord_rational (b : TreeN) (d : Q) (k : TreeN)
    (hd : 𝟘 < d) (h : bounded b d k) : ∃ q : Q, chord b = ofQ q := by
  have he := cadence_alignment b d k (TOField.le_of_lt hd) h
  rcases TreeN.le_or_lt k TreeN.zero with hk | hk
  · have hh := TreeN.le_antisymm hk (TreeN.zero_le k)
    rw [hh] at he
    change ofQ d = (𝟘 : F)*chord b at he
    rw [zero_mul] at he
    have hp := ofQ_lt_ofQ hd
    rw [he] at hp
    exact False.elim ((TreeR.not_lt_of_le (TreeR.le_refl (𝟘 : F))) hp)
  · have hn := TOField.natCast_pos (K := Q) hk
    refine ⟨(inv (natCast k : Q))*d,?_⟩
    change ofQ d = ofQ (natCast k) * chord b at he
    rw [ofQ_mul,he,← mul_assoc,← ofQ_mul,inv_mul_cancel' (TOField.ne_of_lt hn).symm,
      ofQ_one,one_mul]


theorem shifted_cadence_bounded (b : TreeN) (t d : Q) (a k : TreeN)
    (ht : 𝟘 ≤ t) (hd : 𝟘 ≤ d)
    (h : ∀ n : TreeN, sampleCount b (t+(natCast n : Q)*d) = a+n*k) : bounded b d k := by
  let c := sampleCount b t
  refine ⟨a+s c,fun n => ?_⟩
  let u : Q := (natCast n : Q)*d
  let m := sampleCount b u
  have hu : 𝟘 ≤ u := TOField.mul_nonneg (TOField.natCast_nonneg n) hd
  have he : sampleCount b (t+u) = a+n*k := h n
  have hm := sample_mono b u (t+u) hu (by
    rw [add_comm t u]
    exact TOField.le_add_of_nonneg_right ht)
  rw [he,TreeN.add_comm a (n*k)] at hm
  constructor
  · exact TreeN.le_trans hm (TreeN.add_le_add_left _ (TreeN.le_add a (s c)))
  · have hh := (sum_bounds b t u ht hu).2
    rw [he] at hh
    change TreeN.PathLE (a+n*k) (s (c+m)) at hh
    rw [← TreeN.succ_add,TreeN.add_comm (s c) m] at hh
    have hh' := TreeN.le_trans (TreeN.le_add_left (n*k) a) hh
    exact TreeN.le_trans hh' (TreeN.add_le_add_left m (TreeN.le_add_left (s c) a))

theorem shifted_cadence_makes_chord_rational (b : TreeN) (t d : Q) (a k : TreeN)
    (ht : 𝟘 ≤ t) (hd : 𝟘 < d)
    (h : ∀ n : TreeN, sampleCount b (t+(natCast n : Q)*d) = a+n*k) :
    ∃ q : Q, chord b = ofQ q :=
  positive_cadence_makes_chord_rational b d k hd
    (shifted_cadence_bounded b t d a k ht (TOField.le_of_lt hd) h)

end LocalStar.Rootless.ChordCadenceDrift
