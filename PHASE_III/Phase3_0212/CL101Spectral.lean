import Phase3_0200.FoilDecisionTransfer
-- CL-101 (claim cf81ec8d4870433daded99fcc3405b85): accepted candidate file candidates/CL-101/cf81ec8d4870433daded99fcc3405b85/Spectral.lean, body verbatim; integrated as native module Phase3_0212.CL101Spectral.

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => TreeR.markovReal QStar
local notation "q" => (TOField.eps (K := QStar))

def c101RankOp (x : F) (v : F × F) : F × F := (v.1, x*v.2)

def c101GapOp (x : F) (v : F × F) : F × F := (v.1, (𝟙 + -x)*v.2)

def c101RankOne (x : F) : Prop := ∀ v, (c101RankOp x v).2 = 𝟘

def c101Tie (x : F) : Prop := (c101GapOp x (𝟘,𝟙)).2 = 𝟙

def c101Gap (x : F) : F := 𝟙 + -(c101GapOp x (𝟘,𝟙)).2

theorem c101_rank_iff (x : F) : c101RankOne x ↔ x = 𝟘 := by
  constructor
  · intro h
    have hh := h (𝟘,𝟙)
    change x*𝟙 = 𝟘 at hh
    rwa [mul_one] at hh
  · intro h v
    change x*v.2 = 𝟘
    rw [h,zero_mul]

theorem c101_apart_injective (x : F) (hx : (𝟘 : F) < x) :
    Function.Injective (c101RankOp x) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x*u.2 = x*v.2 at h₂
  have hh : x*(u.2 + -v.2) = 𝟘 := by
    rw [left_distrib,mul_neg,h₂,add_neg_cancel]
  have hz : u.2 + -v.2 = 𝟘 := TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hx) hh
  exact Prod.ext h₁ (CRing.eq_of_add_neg_eq_zero hz)

theorem c101_gap_eq (x : F) : c101Gap x = x := by
  unfold c101Gap c101GapOp
  change 𝟙 + -((𝟙 + -x)*𝟙) = x
  rw [mul_one,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem c101_tie_iff (x : F) : c101Tie x ↔ x = 𝟘 := by
  change (𝟙 + -x)*𝟙 = 𝟙 ↔ x = 𝟘
  rw [mul_one]
  constructor
  · intro h
    have hh : -x = 𝟘 := CRing.add_left_cancel (h.trans (add_zero 𝟙).symm)
    exact (neg_neg x).symm.trans ((congrArg Neg.neg hh).trans (neg_zero))
  · intro h
    rw [h,neg_zero,add_zero]

theorem c101_first_hit_value (p : TreeN → Bool) (n : TreeN)
    (h : p (TreeQ.findFirst p n) = true) :
    M p = TreeR.ofQ (q (TreeQ.findFirst p n)) := by
  apply TreeR.mkR_sound
  apply TOField.seqEquiv_of_eventually_eq n
  intro m hm
  have hfound := TreeR.found_of_true h (TreeN.le_trans (TreeR.findFirst_le_self p n) hm)
  change TreeR.markovSeq (K := QStar) p m = q (TreeQ.findFirst p n)
  unfold TreeR.markovSeq
  rw [hfound,TreeR.findFirst_eq_of_found hfound h]
  rfl

theorem c101_positive_iff (p : TreeN → Bool) : (𝟘 : F) < M p ↔ ∃ k, p k = true := by
  constructor
  · intro h
    exact TreeR.exists_true_of_markovReal_apart (Or.inr h)
  · rintro ⟨n,hn⟩
    rw [c101_first_hit_value p n (TreeR.found_of_true hn (TreeN.le_refl n))]
    exact TreeR.zero_lt_ofQ_eps _

theorem c101_zero_iff (p : TreeN → Bool) : M p = 𝟘 ↔ ∀ k, p k = false :=
  ⟨TreeR.none_of_markovReal_eq_zero,TreeR.markovReal_eq_zero_of_none⟩

private theorem c101_real_lower (p : TreeN → Bool) : (𝟘 : F) ≤ M p := by
  show TreeR.RNonneg (M p + -(𝟘 : F))
  rw [neg_zero,add_zero]
  exact TreeR.rnonneg_mk (TOField.seqNonneg_of_eventually_nonneg o (fun m _ => TreeR.markovSeq_nonneg (K := QStar) p m))

private theorem c101_real_upper (p : TreeN → Bool) (n : TreeN) (a : QStar)
    (h : ∀ m, TreeN.PathLE n m → TreeR.markovSeq (K := QStar) p m ≤ a) :
    M p ≤ TreeR.ofQ a := by
  show TreeR.RNonneg (TreeR.ofQ a + -M p)
  apply TreeR.rnonneg_mk
  apply TOField.seqNonneg_of_eventually_nonneg n
  intro m hm
  exact TOField.sub_nonneg_of_le (h m hm)

theorem c101_markov_unit (p : TreeN → Bool) : (𝟘 : F) ≤ M p ∧ M p ≤ 𝟙 := by
  refine ⟨c101_real_lower p,?_⟩
  rw [← TreeR.ofQ_one]
  apply c101_real_upper p o
  intro m _
  unfold TreeR.markovSeq
  cases p (TreeQ.findFirst p m) with
  | false => exact TOField.le_of_lt TOField.zero_lt_one
  | true =>
    rw [← TOField.eps_zero (K := QStar)]
    exact TOField.eps_le_eps (TreeN.zero_le _)

theorem c101_rank_lpo :
    (∀ p : TreeN → Bool, c101RankOne (M p) ∨ (𝟘 : F) < M p) ↔ TreeR.LPO := by
  constructor
  · intro h p
    rcases h p with hz | hp
    · exact Or.inr ((c101_zero_iff p).mp ((c101_rank_iff _).mp hz))
    · exact Or.inl ((c101_positive_iff p).mp hp)
  · intro h p
    rcases h p with hp | hz
    · exact Or.inr ((c101_positive_iff p).mpr hp)
    · exact Or.inl ((c101_rank_iff _).mpr ((c101_zero_iff p).mpr hz))

theorem c101_gap_lpo :
    (∀ p : TreeN → Bool, c101Tie (M p) ∨ (𝟘 : F) < c101Gap (M p)) ↔ TreeR.LPO := by
  simp only [c101_tie_iff,c101_gap_eq]
  simpa only [c101_rank_iff] using c101_rank_lpo

theorem c101_rank_wlpo :
    (∀ p : TreeN → Bool, c101RankOne (M p) ∨ ¬ c101RankOne (M p)) ↔ TreeR.WLPO := by
  simp only [c101_rank_iff,c101_zero_iff,TreeR.WLPO]

theorem c101_gap_wlpo :
    (∀ p : TreeN → Bool, c101Tie (M p) ∨ ¬ c101Tie (M p)) ↔ TreeR.WLPO := by
  simp only [c101_tie_iff,c101_zero_iff,TreeR.WLPO]

theorem c101_no_hit_tail_upper (p : TreeN → Bool) (n : TreeN)
    (h : p (TreeQ.findFirst p n) = false) :
    M p ≤ TreeR.ofQ (q (s n)) := by
  apply c101_real_upper p n
  intro m _
  unfold TreeR.markovSeq
  cases hm : p (TreeQ.findFirst p m) with
  | false => exact TOField.eps_nonneg _
  | true =>
    have hl : TreeN.PathLT n (TreeQ.findFirst p m) := by
      cases TreeN.le_or_lt (TreeQ.findFirst p m) n with
      | inl hi =>
        have hh := TreeR.false_below_of_not_found h hi
        rw [hm] at hh
        exact nomatch hh
      | inr hj => exact hj
    exact TOField.eps_le_eps (TreeN.succ_le_of_lt hl)

theorem c101_cert_at (p : TreeN → Bool) (d : QStar) (n : TreeN) (hn : q (s n) < d)
    (h : TreeR.ofQ d ≤ c101Gap (M p)) :
    let j := TreeQ.findFirst p n
    TreeN.PathLE j n ∧ p j = true ∧ c101Gap (M p) = TreeR.ofQ (q j) := by
  rw [c101_gap_eq] at h
  have ht : p (TreeQ.findFirst p n) = true := by
    cases hc : p (TreeQ.findFirst p n) with
    | true => rfl
    | false =>
      exact False.elim (TreeR.not_lt_of_le
        (TreeR.le_trans h (c101_no_hit_tail_upper p n hc)) (TreeR.ofQ_lt_ofQ hn))
  exact ⟨TreeR.findFirst_le_self p n,ht,(c101_gap_eq _).trans (c101_first_hit_value p n ht)⟩

theorem c101_cert_bound (d : QStar) (hd : (𝟘 : QStar) < d) :
    ∃ n : TreeN, ∀ p : TreeN → Bool, TreeR.ofQ d ≤ c101Gap (M p) →
      TreeN.PathLE (TreeQ.findFirst p n) n ∧ p (TreeQ.findFirst p n) = true ∧
        c101Gap (M p) = TreeR.ofQ (q (TreeQ.findFirst p n)) := by
  obtain ⟨n,hn⟩ := TOField.exists_eps_lt hd
  refine ⟨n,fun p h => c101_cert_at p d n ?_ h⟩
  exact TOField.lt_trans (TOField.eps_succ_lt n) hn

theorem c101_delayed_positive (n : TreeN) :
    let p := ffLogicSingleHit (s n)
    (∀ i, TreeN.PathLE i n → TreeR.markovSeq (K := QStar) p i = 𝟘) ∧
      (¬ c101RankOne (M p)) ∧ c101Gap (M p) = TreeR.ofQ (q (s n)) := by
  dsimp only
  refine ⟨fun i hi => ff_logic_delayed_prefix _ _ (TreeN.lt_of_le_of_lt hi (TreeN.lt_succ_self n)), ?_, ?_⟩
  · rw [c101_rank_iff,ff_logic_delayed_exact]
    exact TreeR.ne_of_apart (Or.inr (TreeR.zero_lt_ofQ_eps _))
  · rw [c101_gap_eq,ff_logic_delayed_exact]

theorem c101_no_finite_prefix_gap (n : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ a, (∀ i, TreeN.PathLE i n → a i = 𝟘) → read a = read (fun _ => 𝟘))
    (h : ∀ p, read (TreeR.markovSeq (K := QStar) p) = true ↔ (𝟘 : F) < c101Gap (M p)) : False := by
  let late := ffLogicSingleHit (s n)
  let none : TreeN → Bool := fun _ => false
  have hl := c101_delayed_positive n
  have hm : read (TreeR.markovSeq (K := QStar) late) =
      read (TreeR.markovSeq (K := QStar) none) :=
    (hpref _ hl.1).trans (hpref _ (fun _ _ => rfl)).symm
  have hp : (𝟘 : F) < c101Gap (M late) := by
    rw [hl.2.2]
    exact TreeR.zero_lt_ofQ_eps _
  have hf := (h none).mp (hm.symm.trans ((h late).mpr hp))
  rw [c101_gap_eq,TreeR.markovReal_eq_zero_of_none (fun _ => rfl)] at hf
  exact TreeR.lt_irrefl _ hf

theorem c101_no_finite_prefix_rank (n : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ a, (∀ i, TreeN.PathLE i n → a i = 𝟘) → read a = read (fun _ => 𝟘))
    (h : ∀ p, read (TreeR.markovSeq (K := QStar) p) = true ↔ c101RankOne (M p)) : False := by
  let late := ffLogicSingleHit (s n)
  let none : TreeN → Bool := fun _ => false
  have hl := c101_delayed_positive n
  have hm : read (TreeR.markovSeq (K := QStar) late) =
      read (TreeR.markovSeq (K := QStar) none) :=
    (hpref _ hl.1).trans (hpref _ (fun _ _ => rfl)).symm
  have hz : c101RankOne (M none) :=
    (c101_rank_iff _).mpr ((c101_zero_iff none).mpr (fun _ => rfl))
  exact hl.2.1 ((h late).mp (hm.trans ((h none).mpr hz)))

theorem c101_foil_tap_calibration (p : OmegaNode o) (b : TreeN)
    (c : Child (r248Arity b)) (stream : TreeN → Bool) :
    let y := ffFoilEnergyTap p b c o (M stream) 𝟘
    y = (M stream)*(M stream) ∧
      (c101RankOne y ↔ c101RankOne (M stream)) ∧
      ((𝟘 : F) < c101Gap y ↔ (𝟘 : F) < c101Gap (M stream)) := by
  dsimp only
  refine ⟨ff_foil_energy_tap_zero p b c _ _,?_,?_⟩
  · rw [c101_rank_iff,c101_rank_iff,ff_foil_tap_zero_eq_zero]
  · rw [c101_gap_eq,c101_gap_eq,ff_foil_tap_zero_positive]
    constructor
    · intro h
      cases h with
      | inl hn => exact False.elim (TreeR.not_lt_of_le (c101_real_lower stream) hn)
      | inr hp => exact hp
    · exact Or.inr

theorem c101_foil_cert_at (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b))
    (stream : TreeN → Bool) (d : QStar) (n : TreeN) (hn : q (s n)*q (s n) < d)
    (h : TreeR.ofQ d ≤ ffFoilEnergyTap p b c o (M stream) 𝟘) :
    let j := TreeQ.findFirst stream n
    TreeN.PathLE j n ∧ stream j = true ∧
      ffFoilEnergyTap p b c o (M stream) 𝟘 = TreeR.ofQ (q j*q j) := by
  have ht : stream (TreeQ.findFirst stream n) = true := by
    cases hc : stream (TreeQ.findFirst stream n) with
    | true => rfl
    | false =>
      have hu := c101_no_hit_tail_upper stream n hc
      have ha := TreeR.mul_le_mul_of_nonneg_left (c101_real_lower stream) hu
      have he : (𝟘 : F) ≤ TreeR.ofQ (q (s n)) := TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)
      have hb := TreeR.mul_le_mul_of_nonneg_left he hu
      rw [mul_comm (TreeR.ofQ (q (s n))) (M stream),← TreeR.ofQ_mul] at hb
      rw [ff_foil_energy_tap_zero] at h
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans h (TreeR.le_trans ha hb)) (TreeR.ofQ_lt_ofQ hn))
  refine ⟨TreeR.findFirst_le_self stream n,ht,?_⟩
  rw [ff_foil_energy_tap_zero,c101_first_hit_value stream n ht,TreeR.ofQ_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c101RankOp
#print axioms LocalStar.Rootless.c101GapOp
#print axioms LocalStar.Rootless.c101RankOne
#print axioms LocalStar.Rootless.c101Tie
#print axioms LocalStar.Rootless.c101Gap
#print axioms LocalStar.Rootless.c101_rank_iff
#print axioms LocalStar.Rootless.c101_apart_injective
#print axioms LocalStar.Rootless.c101_gap_eq
#print axioms LocalStar.Rootless.c101_tie_iff
#print axioms LocalStar.Rootless.c101_first_hit_value
#print axioms LocalStar.Rootless.c101_positive_iff
#print axioms LocalStar.Rootless.c101_zero_iff
#print axioms LocalStar.Rootless.c101_markov_unit
#print axioms LocalStar.Rootless.c101_rank_lpo
#print axioms LocalStar.Rootless.c101_gap_lpo
#print axioms LocalStar.Rootless.c101_rank_wlpo
#print axioms LocalStar.Rootless.c101_gap_wlpo
#print axioms LocalStar.Rootless.c101_no_hit_tail_upper
#print axioms LocalStar.Rootless.c101_cert_at
#print axioms LocalStar.Rootless.c101_cert_bound
#print axioms LocalStar.Rootless.c101_delayed_positive
#print axioms LocalStar.Rootless.c101_no_finite_prefix_gap
#print axioms LocalStar.Rootless.c101_no_finite_prefix_rank
#print axioms LocalStar.Rootless.c101_foil_tap_calibration
#print axioms LocalStar.Rootless.c101_foil_cert_at
