import Phase3_0189.GenesisDRPExclusiveRecord
import TreeAnalysis.SupremumScope

open CSR CRing TField TreeR
namespace LocalStar.Rootless
set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

private theorem ff_zero_or_ne_iff_wlpo :
    (∀ x : F, x = 𝟘 ∨ x ≠ 𝟘) ↔ TreeR.WLPO := by
    constructor
    · intro hd t
      cases hd (TreeR.markovReal QStar t) with
      | inl h => exact Or.inl (TreeR.none_of_markovReal_eq_zero h)
      | inr h => exact Or.inr (fun ha => h (TreeR.markovReal_eq_zero_of_none ha))
    · intro hd x
      obtain ⟨s, hs, e⟩ := TreeR.exists_regular_rep x
      subst e
      cases hd (TreeR.gapTest s) with
      | inl h => exact Or.inl (TreeR.eq_zero_of_no_gap hs h)
      | inr h =>
        apply Or.inr
        intro hz
        apply h
        intro i
        apply TreeR.bool_false_of_ne_true
        intro hi
        have ha := TreeR.apart_of_gap hs hi
        exact TreeR.ne_of_apart ha hz

private theorem ff_logic_square_zero (k x : F) (hk : k ≠ 𝟘) :
    k*(x*x) = 𝟘 ↔ x = 𝟘 := by
    constructor
    · intro h
      exact TreeR.eq_of_not_not_eq (fun hx => TreeR.mul_ne_zero' hk (TreeR.mul_ne_zero' hx hx) h)
    · intro h
      rw [h,zero_mul,mul_zero]

private theorem ff_logic_square_positive (k x : F) (hk : 𝟘 < k) (hn : 𝟘 ≤ k*(x*x)) :
    𝟘 < k*(x*x) ↔ TreeR.RApart x 𝟘 := by
    constructor
    · intro h
      have ha : TreeR.RApart (k*(x*x)) 𝟘 := Or.inr h
      exact TreeR.apart_of_apart_mul_left (TreeR.apart_of_apart_mul_right ha)
    · intro h
      have ha : TreeR.RApart k 𝟘 := Or.inr hk
      cases TreeR.apart_mul ha (TreeR.apart_mul h h) with
      | inl hlt => exact False.elim (TreeR.not_lt_of_le hn hlt)
      | inr hlt => exact hlt

def ffDRPLogicalRecord (p : N) (g : FFLateralSite) (n : TreeN) (x : F) : F :=
    ffDRPRecordE p g TreeN.one x 𝟙 n false

private theorem ff_logic_binary_partner (g : FFLateralSite) (h : g.arity = o) :
    TreeN.PathLE g.arity TreeN.one := by
    rw [h]
    decide

theorem ff_logic_record_formula (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (x : F) :
    ffDRPLogicalRecord p g n x = ffDRPRecordGain g TreeN.one*(x*x) :=
    (ff_drp_source_calibrated_register_energy p g h TreeN.one (ff_logic_binary_partner g h) x 𝟙 n).1

private theorem ff_logic_record_nonneg (p : N) (g : FFLateralSite) (n : TreeN) (x : F) :
    𝟘 ≤ ffDRPLogicalRecord p g n x :=
    omegaHaarCompletion_energy_nonneg p _

theorem ff_logic_gain_positive (p : N) (g : FFLateralSite) (h : g.arity = o) :
    𝟘 < ffDRPRecordGain g TreeN.one := by
    obtain ⟨q, hq⟩ : ∃ q : QStar, ffDRPRecordGain g TreeN.one = TreeR.ofQ q :=
      ⟨_, ff_drp_binary_ternary_gain g h⟩
    have hu := ff_logic_record_nonneg p g o 𝟙
    rw [ff_logic_record_formula p g h,one_mul,mul_one,hq,← TreeR.ofQ_zero] at hu
    have hne : (𝟘 : QStar) ≠ q := by
      intro he
      exact ff_drp_binary_ternary_gain_nonzero g h (by rw [hq,← he,TreeR.ofQ_zero])
    rw [hq,← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (TOField.lt_of_le_of_ne (TreeR.le_of_ofQ_le hu) hne)

theorem ff_logic_record_zero_iff (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (x : F) : ffDRPLogicalRecord p g n x = 𝟘 ↔ x = 𝟘 := by
    rw [ff_logic_record_formula p g h]
    exact ff_logic_square_zero _ _ (ff_drp_binary_ternary_gain_nonzero g h)

theorem ff_logic_record_positive_iff (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) (x : F) : 𝟘 < ffDRPLogicalRecord p g n x ↔ TreeR.RApart x 𝟘 := by
    have hn := ff_logic_record_nonneg p g n x
    rw [ff_logic_record_formula p g h] at hn ⊢
    exact ff_logic_square_positive _ _ (ff_logic_gain_positive p g h) hn

theorem ff_logic_record_wlpo (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    (∀ x : F, ffDRPLogicalRecord p g n x = 𝟘 ∨ ffDRPLogicalRecord p g n x ≠ 𝟘) ↔
      TreeR.WLPO := by
    apply Iff.trans _ ff_zero_or_ne_iff_wlpo
    constructor
    · intro hd x
      have he := ff_logic_record_zero_iff p g h n x
      exact Or.elim (hd x) (fun hz => Or.inl (he.mp hz)) (fun hn => Or.inr (fun hz => hn (he.mpr hz)))
    · intro hd x
      have he := ff_logic_record_zero_iff p g h n x
      exact Or.elim (hd x) (fun hz => Or.inl (he.mpr hz)) (fun hn => Or.inr (fun hz => hn (he.mp hz)))

theorem ff_logic_record_markov (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    (∀ x : F, ffDRPLogicalRecord p g n x ≠ 𝟘 → 𝟘 < ffDRPLogicalRecord p g n x) ↔
      TreeR.MarkovPrinciple := by
    apply Iff.trans _ (TreeR.neImpliesApart_iff_markov (K := QStar))
    constructor
    · intro hd x hx
      exact (ff_logic_record_positive_iff p g h n x).mp
        (hd x (fun hz => hx ((ff_logic_record_zero_iff p g h n x).mp hz)))
    · intro hd x hx
      exact (ff_logic_record_positive_iff p g h n x).mpr
        (hd x (fun hz => hx ((ff_logic_record_zero_iff p g h n x).mpr hz)))

theorem ff_logic_record_lpo (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    (∀ x : F, ffDRPLogicalRecord p g n x = 𝟘 ∨ 𝟘 < ffDRPLogicalRecord p g n x) ↔
      TreeR.LPO := by
    apply Iff.trans _ (TreeR.zeroOrApart_iff_lpo (K := QStar))
    constructor
    · intro hd x
      exact Or.elim (hd x) (fun hz => Or.inl ((ff_logic_record_zero_iff p g h n x).mp hz))
        (fun hp => Or.inr ((ff_logic_record_positive_iff p g h n x).mp hp))
    · intro hd x
      exact Or.elim (hd x) (fun hz => Or.inl ((ff_logic_record_zero_iff p g h n x).mpr hz))
        (fun hp => Or.inr ((ff_logic_record_positive_iff p g h n x).mpr hp))

theorem ff_logic_calibrated_two_positive (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    let l := ffDRPRecordE p g TreeN.one 𝟙 𝟙 n false
    let r := ffDRPRecordE p g TreeN.one 𝟙 𝟙 n true
    (𝟘 < l ∧ 𝟘 < r) ∧ ¬ FFDRPExactlyOne (𝟘 < l) (𝟘 < r) := by
    obtain ⟨hl, hr⟩ := ff_drp_source_calibrated_register_energy p g h TreeN.one
      (ff_logic_binary_partner g h) 𝟙 𝟙 n
    change ffDRPRecordE p g TreeN.one 𝟙 𝟙 n false = _ at hl
    change ffDRPRecordE p g TreeN.one 𝟙 𝟙 n true = _ at hr
    dsimp only
    rw [hl,hr,one_mul,mul_one]
    have hp := ff_logic_gain_positive p g h
    refine ⟨⟨hp,hp⟩,?_⟩
    intro he
    cases he with
    | inl ht => exact ht.2 hp
    | inr ht => exact ht.2 hp

def ffLogicSingleHit (t i : TreeN) : Bool := decide (i = t)

theorem ff_logic_delayed_prefix (t i : TreeN) (hi : TreeN.PathLT i t) :
    TreeR.markovSeq (K := QStar) (ffLogicSingleHit t) i = 𝟘 := by
    let j := TreeQ.findFirst (ffLogicSingleHit t) i
    have hj : TreeN.PathLE j i := TreeR.findFirst_le_self (ffLogicSingleHit t) i
    have hn := TreeN.ne_of_lt (TreeN.lt_of_le_of_lt hj hi)
    have hfalse : ffLogicSingleHit t j = false := by
      unfold ffLogicSingleHit
      exact decide_eq_false hn
    unfold TreeR.markovSeq
    rw [hfalse]
    rfl

theorem ff_logic_delayed_exact (t : TreeN) :
    TreeR.markovReal QStar (ffLogicSingleHit t) = TreeR.ofQ (TOField.eps t) := by
    apply TreeR.mkR_sound
    apply TOField.seqEquiv_of_eventually_eq t
    intro i hi
    have ht : ffLogicSingleHit t t = true := by
      unfold ffLogicSingleHit
      exact decide_eq_true rfl
    have hh := TreeR.found_of_true ht hi
    have he : TreeQ.findFirst (ffLogicSingleHit t) i = t := by
      exact of_decide_eq_true hh
    change TreeR.markovSeq (K := QStar) (ffLogicSingleHit t) i = TOField.eps t
    unfold TreeR.markovSeq
    rw [hh,he]
    rfl

theorem ff_logic_record_finite_prefix_obstruction (p : N) (g : FFLateralSite)
    (h : g.arity = o) (n b : TreeN) :
    let t := TreeN.succ b
    (∀ i, TreeN.PathLE i b → TreeR.markovSeq (K := QStar) (ffLogicSingleHit t) i = 𝟘) ∧
      𝟘 < ffDRPLogicalRecord p g n (TreeR.markovReal QStar (ffLogicSingleHit t)) ∧
      ffDRPLogicalRecord p g n 𝟘 = 𝟘 := by
    dsimp only
    constructor
    · intro i hi
      exact ff_logic_delayed_prefix _ _ (TreeN.lt_of_le_of_lt hi (TreeN.lt_succ_self b))
    · constructor
      · rw [ff_logic_delayed_exact,ff_logic_record_positive_iff p g h]
        exact Or.inr (TreeR.zero_lt_ofQ_eps _)
      · exact (ff_logic_record_zero_iff p g h n 𝟘).mpr rfl

theorem ff_logic_record_delayed_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n t : TreeN) :
    ffDRPLogicalRecord p g n (TreeR.markovReal QStar (ffLogicSingleHit t)) =
      ffDRPRecordGain g TreeN.one * TreeR.ofQ (TOField.eps t * TOField.eps t) := by
    rw [ff_logic_delayed_exact,ff_logic_record_formula p g h,TreeR.ofQ_mul]

theorem ff_logic_record_no_finite_dark_certificate (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n b : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ s, (∀ i, TreeN.PathLE i b → s i = 𝟘) → read s = read (fun _ => 𝟘))
    (correct : ∀ t, read (TreeR.markovSeq (K := QStar) t) = true ↔
      𝟘 < ffDRPLogicalRecord p g n (TreeR.markovReal QStar t)) : False := by
    let late := ffLogicSingleHit (TreeN.succ b)
    let none : TreeN → Bool := fun _ => false
    have hh := ff_logic_record_finite_prefix_obstruction p g h n b
    change (∀ i, TreeN.PathLE i b → TreeR.markovSeq (K := QStar) late i = 𝟘) ∧
      𝟘 < ffDRPLogicalRecord p g n (TreeR.markovReal QStar late) ∧
      ffDRPLogicalRecord p g n 𝟘 = 𝟘 at hh
    have hr : read (TreeR.markovSeq (K := QStar) late) = read (TreeR.markovSeq (K := QStar) none) :=
      hpref _ hh.1
    have hre := (correct late).mpr hh.2.1
    rw [hr] at hre
    have hp := (correct none).mp hre
    rw [TreeR.markovReal_eq_zero_of_none (fun _ => rfl),hh.2.2] at hp
    exact TreeR.lt_irrefl _ hp

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_logic_record_formula
#print axioms LocalStar.Rootless.ff_logic_gain_positive
#print axioms LocalStar.Rootless.ff_logic_record_zero_iff
#print axioms LocalStar.Rootless.ff_logic_record_positive_iff
#print axioms LocalStar.Rootless.ff_logic_record_wlpo
#print axioms LocalStar.Rootless.ff_logic_record_markov
#print axioms LocalStar.Rootless.ff_logic_record_lpo
#print axioms LocalStar.Rootless.ff_logic_calibrated_two_positive
#print axioms LocalStar.Rootless.ff_logic_delayed_prefix
#print axioms LocalStar.Rootless.ff_logic_delayed_exact
#print axioms LocalStar.Rootless.ff_logic_record_finite_prefix_obstruction
#print axioms LocalStar.Rootless.ff_logic_record_delayed_energy
#print axioms LocalStar.Rootless.ff_logic_record_no_finite_dark_certificate
