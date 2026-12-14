import Phase3_0200.FoilDecisionTransfer

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero

def ffEWJointHalf : F := TreeR.ofQ (TOField.eps TreeN.one)

def ffEWJointPrefix (s : TreeN → Bool) (n : TreeN) : QStar :=
    TOField.eps TreeN.one * TreeR.markovSeq (K := QStar) s n

def ffEWJointParameter (s : TreeN → Bool) : F :=
    ffEWJointHalf * TreeR.markovReal QStar s

theorem ff_ew_joint_markov_positive (s : TreeN → Bool) (k : TreeN) (hk : s k = true) :
    (𝟘 : F) < TreeR.markovReal QStar s := by
    apply (TreeR.pos_iff _).2
    unfold TreeR.markovReal
    apply TreeR.rpos_mk
    refine ⟨k,k,?_⟩
    intro n hn
    change TOField.eps (K := QStar) k ≤ TreeR.markovSeq (K := QStar) s n
    unfold TreeR.markovSeq
    rw [TreeR.found_of_true hk hn]
    exact TOField.eps_le_eps (TreeR.findFirst_le_of_true n hk)

def ffEWJointLeftTap (p : N) (b : TreeN) (c : Child (r248Arity b))
    (s : TreeN → Bool) : F :=
    ffFoilEnergyTap p b c TreeN.zero (ffEWJointParameter s) 𝟘

def ffEWJointRightTap (p : N) (b : TreeN) (c : Child (r248Arity b)) : F :=
    ffFoilEnergyTap p b c TreeN.zero 𝟙 𝟘

theorem ff_ew_joint_left_formula (p : N) (b : TreeN) (c : Child (r248Arity b))
    (s : TreeN → Bool) :
    ffEWJointLeftTap p b c s = ffEWJointParameter s*ffEWJointParameter s :=
    ff_foil_energy_tap_zero p b c (ffEWJointParameter s) 𝟘

theorem ff_ew_joint_right_fixed (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    ffEWJointRightTap p b c = 𝟙 := by
    unfold ffEWJointRightTap
    rw [ff_foil_energy_tap_zero,one_mul]

theorem ff_ew_joint_left_zero_iff (p : N) (b : TreeN) (c : Child (r248Arity b))
    (s : TreeN → Bool) :
    ffEWJointLeftTap p b c s = 𝟘 ↔ ∀ k, s k = false := by
    unfold ffEWJointLeftTap
    rw [ff_foil_tap_zero_eq_zero]
    constructor
    · intro h
      unfold ffEWJointParameter at h
      have hh : (𝟘 : F) < ffEWJointHalf := TreeR.zero_lt_ofQ_eps TreeN.one
      exact TreeR.none_of_markovReal_eq_zero (TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hh) h)
    · intro h
      rw [ffEWJointParameter,TreeR.markovReal_eq_zero_of_none h,mul_zero]

theorem ff_ew_joint_left_positive_iff (p : N) (b : TreeN) (c : Child (r248Arity b))
    (s : TreeN → Bool) :
    𝟘 < ffEWJointLeftTap p b c s ↔ ∃ k, s k = true := by
    unfold ffEWJointLeftTap
    rw [ff_foil_tap_zero_positive]
    constructor
    · intro h
      unfold ffEWJointParameter at h
      exact TreeR.exists_true_of_markovReal_apart (TreeR.apart_of_apart_mul_right h)
    · intro h
      obtain ⟨k,hk⟩ := h
      have hh : (𝟘 : F) < ffEWJointHalf := TreeR.zero_lt_ofQ_eps TreeN.one
      exact Or.inr (TreeR.mul_pos hh (ff_ew_joint_markov_positive s k hk))

theorem ff_ew_joint_exact_decision_lpo (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    (∀ s, ffEWJointLeftTap p b c s = 𝟘 ∨ 𝟘 < ffEWJointLeftTap p b c s) ↔ TreeR.LPO := by
    constructor
    · intro h s
      cases h s with
      | inl hz => exact Or.inr ((ff_ew_joint_left_zero_iff p b c s).mp hz)
      | inr hp => exact Or.inl ((ff_ew_joint_left_positive_iff p b c s).mp hp)
    · intro h s
      cases h s with
      | inl hp => exact Or.inr ((ff_ew_joint_left_positive_iff p b c s).mpr hp)
      | inr hz => exact Or.inl ((ff_ew_joint_left_zero_iff p b c s).mpr hz)

theorem ff_ew_joint_negated_decision_wlpo (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    (∀ s, ffEWJointLeftTap p b c s = 𝟘 ∨ ffEWJointLeftTap p b c s ≠ 𝟘) ↔ TreeR.WLPO := by
    constructor
    · intro h s
      cases h s with
      | inl hz => exact Or.inl ((ff_ew_joint_left_zero_iff p b c s).mp hz)
      | inr hn => exact Or.inr (fun hz => hn ((ff_ew_joint_left_zero_iff p b c s).mpr hz))
    · intro h s
      cases h s with
      | inl hz => exact Or.inl ((ff_ew_joint_left_zero_iff p b c s).mpr hz)
      | inr hn => exact Or.inr (fun hz => hn ((ff_ew_joint_left_zero_iff p b c s).mp hz))

theorem ff_ew_joint_nonzero_positive_markov (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    (∀ s, ffEWJointLeftTap p b c s ≠ 𝟘 → 𝟘 < ffEWJointLeftTap p b c s) ↔
      TreeR.MarkovPrinciple := by
    constructor
    · intro h s hnn
      have hn : ffEWJointLeftTap p b c s ≠ 𝟘 := by
        intro he
        apply hnn
        intro hh
        obtain ⟨k,hk⟩ := hh
        rw [(ff_ew_joint_left_zero_iff p b c s).mp he k] at hk
        exact nomatch hk
      exact (ff_ew_joint_left_positive_iff p b c s).mp (h s hn)
    · intro h s hn
      apply (ff_ew_joint_left_positive_iff p b c s).mpr
      apply h s
      intro hno
      apply hn
      apply (ff_ew_joint_left_zero_iff p b c s).mpr
      intro k
      exact TreeR.bool_false_of_ne_true (fun hk => hno ⟨k,hk⟩)

theorem ff_ew_joint_prefix_delayed (t n : TreeN) (hn : TreeN.PathLT n t) :
    ffEWJointPrefix (ffLogicSingleHit t) n = 𝟘 := by
    unfold ffEWJointPrefix
    rw [ff_logic_delayed_prefix t n hn,mul_zero]

theorem ff_ew_joint_prefix_none (n : TreeN) :
    ffEWJointPrefix (fun _ => false) n = 𝟘 := by
    change TOField.eps TreeN.one * (𝟘 : QStar) = 𝟘
    rw [mul_zero]

theorem ff_ew_joint_no_uniform_prefix_decision (p : N) (b : TreeN)
    (c : Child (r248Arity b)) (k : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ s, (∀ i, TreeN.PathLE i k → s i = 𝟘) → read s = read (fun _ => 𝟘))
    (correct : ∀ s, read (ffEWJointPrefix s) = true ↔ 𝟘 < ffEWJointLeftTap p b c s) : False := by
    let late := ffLogicSingleHit (TreeN.succ k)
    let none : TreeN → Bool := fun _ => false
    have hl : ∀ i, TreeN.PathLE i k → ffEWJointPrefix late i = 𝟘 := by
        intro i hi
        exact ff_ew_joint_prefix_delayed _ _ (TreeN.lt_of_le_of_lt hi (TreeN.lt_succ_self k))
    have hr : read (ffEWJointPrefix late) = read (ffEWJointPrefix none) :=
        (hpref _ hl).trans (hpref _ (fun i _ => ff_ew_joint_prefix_none i)).symm
    have hpos : 𝟘 < ffEWJointLeftTap p b c late := by
        apply (ff_ew_joint_left_positive_iff p b c late).mpr
        refine ⟨TreeN.succ k,?_⟩
        unfold late ffLogicSingleHit
        exact decide_eq_true rfl
    have hh := (correct late).mpr hpos
    rw [hr] at hh
    have hp := (correct none).mp hh
    have hz := (ff_ew_joint_left_zero_iff p b c none).mpr (fun _ => rfl)
    rw [hz] at hp
    exact TreeR.lt_irrefl _ hp

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_joint_markov_positive
#print axioms LocalStar.Rootless.ff_ew_joint_left_formula
#print axioms LocalStar.Rootless.ff_ew_joint_right_fixed
#print axioms LocalStar.Rootless.ff_ew_joint_left_zero_iff
#print axioms LocalStar.Rootless.ff_ew_joint_left_positive_iff
#print axioms LocalStar.Rootless.ff_ew_joint_exact_decision_lpo
#print axioms LocalStar.Rootless.ff_ew_joint_negated_decision_wlpo
#print axioms LocalStar.Rootless.ff_ew_joint_nonzero_positive_markov
#print axioms LocalStar.Rootless.ff_ew_joint_prefix_delayed
#print axioms LocalStar.Rootless.ff_ew_joint_prefix_none
#print axioms LocalStar.Rootless.ff_ew_joint_no_uniform_prefix_decision
