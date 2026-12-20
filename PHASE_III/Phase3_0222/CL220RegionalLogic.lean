import Phase3_0154.SharedRecordFiniteHistory
import TreeAnalysis.SupremumScope

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless.RegionalLogic

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => ffAutoDualPrecursor
local notation "M" => ffAutoDualMark
local notation "T" => ffAutoDualRepeat
local notation "ss" => TreeN.succ
local notation "F" => TreeQ.findFirst

def prepare (z : TreeZ) (b : Bool) (p : TreeN → Bool) (n : TreeN) : H (oZ z) :=
  if p (F p n) = true then Q z b (ss (F p n)) else Z (oZ z)

def sample (z : TreeZ) (a : Bool) (i : TreeN) (x : H (oZ z)) : TreeR QStar :=
  B (oZ z) (M z a TreeN.zero) (T z (ss i) x)

theorem initial_dark (z : TreeZ) (a b : Bool) (p : TreeN → Bool) (n k : TreeN) :
    B (oZ z) (M z a k) (prepare z b p n) = 𝟘 := by
  unfold prepare
  cases h : p (F p n) with
  | false => exact omegaHaarCompletion_pair_zero_right _ _
  | true =>
    rw [omegaHaarCompletion_pair_comm]
    rw [ite_eq_left rfl]
    exact ff_aut_dual_precursor_dark z b a _ _

theorem finite_energy (z : TreeZ) (b : Bool) (p : TreeN → Bool) (n : TreeN) :
    omegaHaarCompletion_energy (oZ z) (prepare z b p n) =
      TreeR.ofQ (TreeR.foundInd p n) := by
  rw [← omegaHaarCompletion_pair_self]
  unfold prepare TreeR.foundInd
  cases h : p (F p n) with
  | false => exact omegaHaarCompletion_pair_zero_right _ _
  | true => exact ff_aut_dual_precursor_unit z b _

theorem sample_zero (z : TreeZ) (a : Bool) (i : TreeN) :
    sample z a i (Z (oZ z)) = 𝟘 := by
  unfold sample
  rw [← ff_hist_sample_adjoint, omegaHaarCompletion_pair_zero_right]

theorem sample_pulse (z : TreeZ) (a b : Bool) (i j : TreeN) :
    sample z a i (Q z b (ss j)) = if (a,i) = (b,j) then 𝟙 else 𝟘 := by
  unfold sample
  rw [← ff_hist_sample_adjoint, ff_aut_dual_precursor_gram]
  by_cases h : (a,i) = (b,j)
  · have he := congrArg (fun (t : Bool × TreeN) => (t.1,ss t.2)) h
    rw [ite_eq_left h, ite_eq_left he]
  · rw [ite_eq_right h, ite_eq_right]
    intro he
    have h₁ : a = b := congrArg Prod.fst he
    have h₂ : ss i = ss j := congrArg Prod.snd he
    exact h (Prod.ext h₁ (List.cons.inj h₂).2)

theorem persistent (z : TreeZ) (b : Bool) (p : TreeN → Bool) {n m : TreeN}
    (hn : p (F p n) = true) (hle : TreeN.PathLE n m) :
    prepare z b p n = prepare z b p m := by
  have hm := found_of_true hn (TreeN.le_trans (findFirst_le_self p n) hle)
  unfold prepare
  rw [ite_eq_left hn, ite_eq_left hm, findFirst_eq_of_found hn hm]

theorem compatible (z : TreeZ) (a b : Bool) (p : TreeN → Bool) {i n m : TreeN}
    (hi : TreeN.PathLE i n) (hn : TreeN.PathLE n m) :
    sample z a i (prepare z b p n) = sample z a i (prepare z b p m) := by
  cases he : p (F p n) with
  | true => rw [persistent z b p he hn]
  | false =>
    unfold prepare
    rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true), sample_zero]
    cases hm : p (F p m) with
    | false => exact (sample_zero z a i).symm
    | true =>
      rw [ite_eq_left rfl, sample_pulse, ite_eq_right]
      intro h
      have ei : i = F p m := congrArg Prod.snd h
      rw [← ei, false_below_of_not_found he hi] at hm
      exact Bool.false_ne_true hm

def Quiet (z : TreeZ) (b : Bool) (p : TreeN → Bool) : Prop :=
  ∀ i, sample z b i (prepare z b p i) = 𝟘

def Hit (z : TreeZ) (b : Bool) (p : TreeN → Bool) : Prop :=
  ∃ i, sample z b i (prepare z b p i) = 𝟙

theorem hit_iff (z : TreeZ) (b : Bool) (p : TreeN → Bool) :
    Hit z b p ↔ ∃ n, p n = true := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨F p i, ?_⟩
    cases he : p (F p i) with
    | true => rfl
    | false =>
      unfold prepare at hi
      rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true), sample_zero] at hi
      exact False.elim (TreeR.zero_ne_one hi)
  · rintro ⟨n,hn⟩
    have he := found_of_true hn (TreeN.le_refl n)
    refine ⟨F p n, ?_⟩
    rw [compatible z b b p (TreeN.le_refl _) (findFirst_le_self p n)]
    unfold prepare
    rw [ite_eq_left he, sample_pulse, ite_eq_left rfl]

theorem quiet_iff (z : TreeZ) (b : Bool) (p : TreeN → Bool) :
    Quiet z b p ↔ ∀ n, p n = false := by
  constructor
  · intro h n
    apply bool_false_of_ne_true
    intro hn
    obtain ⟨i,hi⟩ := (hit_iff z b p).mpr ⟨n,hn⟩
    exact TreeR.zero_ne_one ((h i).symm.trans hi)
  · intro h i
    unfold prepare
    rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true), sample_zero]

theorem decide_iff_wlpo (z : TreeZ) (b : Bool) :
    (∀ p, Quiet z b p ∨ ¬ Quiet z b p) ↔ TreeR.WLPO := by
  unfold TreeR.WLPO
  exact forall_congr' (fun p => or_congr (quiet_iff z b p) (not_congr (quiet_iff z b p)))

theorem witness_iff_markov (z : TreeZ) (b : Bool) :
    (∀ p, ¬ Quiet z b p → Hit z b p) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro h p hp
    apply (hit_iff z b p).mp
    apply h
    intro hq
    apply hp
    rintro ⟨n,hn⟩
    exact Bool.false_ne_true (((quiet_iff z b p).mp hq n).symm.trans hn)
  · intro h p hp
    apply (hit_iff z b p).mpr
    apply h
    intro hn
    exact hp ((quiet_iff z b p).mpr fun n => bool_false_of_ne_true (fun h => hn ⟨n,h⟩))

theorem resolve_iff_lpo (z : TreeZ) (b : Bool) :
    (∀ p, Hit z b p ∨ Quiet z b p) ↔ TreeR.LPO := by
  unfold TreeR.LPO
  exact forall_congr' (fun p => or_congr (hit_iff z b p) (quiet_iff z b p))

def CommonReadout (z : TreeZ) (b : Bool) (p : TreeN → Bool) (x : H (oZ z)) : Prop :=
  ∀ a i, sample z a i x = sample z a i (prepare z b p i)

def Settles (z : TreeZ) (b : Bool) (p : TreeN → Bool) : Prop :=
  ∃ N, ∀ n, TreeN.PathLE N n → prepare z b p n = prepare z b p N

theorem settles_of_split (z : TreeZ) (b : Bool) (p : TreeN → Bool)
    (h : (∃ i, p i = true) ∨ ∀ i, p i = false) :
    Settles z b p := by
  rcases h with ⟨i,hi⟩ | he
  · exact ⟨i, fun _ hn => (persistent z b p (found_of_true hi (TreeN.le_refl i)) hn).symm⟩
  · refine ⟨TreeN.zero, fun n _ => ?_⟩
    unfold prepare
    rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true),
        ite_eq_right (by rw [he]; exact Bool.false_ne_true)]

theorem common_of_settles (z : TreeZ) (b : Bool) (p : TreeN → Bool)
    (h : Settles z b p) : ∃ x, CommonReadout z b p x := by
  obtain ⟨N,hN⟩ := h
  refine ⟨prepare z b p N, fun a i => ?_⟩
  cases TreeN.le_total i N with
  | inl he => exact (compatible z a b p (TreeN.le_refl i) he).symm
  | inr he => rw [hN i he]

theorem constant_limit (z : TreeZ) (X : TreeN → H (oZ z)) (N : TreeN)
    (hN : ∀ n, TreeN.PathLE N n → X n = X N) :
    OmegaHaarCompletionConverges (oZ z) X (X N) := by
  apply (r73_haarConverges_iff_sqDist _ _ _).mpr
  intro k
  refine ⟨N, fun n hn => ?_⟩
  unfold r73HaarSqDist
  rw [hN n hn, (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl,
      ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right]
  exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)

theorem split_of_limit (z : TreeZ) (b : Bool) (p : TreeN → Bool)
    (x : H (oZ z)) (h : OmegaHaarCompletionConverges (oZ z) (prepare z b p) x) :
    (∃ n, p n = true) ∨ ∀ n, p n = false := by
  obtain ⟨N,hN⟩ := p3g_strong_energy_converges _ _ _ h (ss TreeN.zero)
  cases he : p (F p N) with
  | true => exact Or.inl ⟨F p N,he⟩
  | false =>
    right
    intro i
    apply bool_false_of_ne_true
    intro hi
    have hu := found_of_true hi (TreeN.le_refl i)
    have hlim := constant_limit z (prepare z b p) i
      (fun _ hn => (persistent z b p hu hn).symm)
    have hx := omegaHaarCompletion_limit_unique _ _ _ _ h hlim
    have hsmall := (hN N (TreeN.le_refl N)).2
    change omegaHaarCompletion_energy _ x ≤ omegaHaarCompletion_energy _ (prepare z b p N) + _ at hsmall
    rw [hx, finite_energy, finite_energy] at hsmall
    unfold TreeR.foundInd at hsmall
    rw [he,hu] at hsmall
    change (𝟙 : TreeR QStar) ≤ 𝟘 + ofQ (TOField.eps (ss TreeN.zero)) at hsmall
    rw [zero_add] at hsmall
    exact TreeR.not_lt_of_le hsmall (TreeR.ofQ_eps_succ_lt TreeN.zero)

theorem strong_iff_split (z : TreeZ) (b : Bool) (p : TreeN → Bool) :
    (∃ x, OmegaHaarCompletionConverges (oZ z) (prepare z b p) x) ↔
      ((∃ n, p n = true) ∨ ∀ n, p n = false) := by
  constructor
  · rintro ⟨x,hx⟩
    exact split_of_limit z b p x hx
  · intro h
    obtain ⟨N,hN⟩ := settles_of_split z b p h
    exact ⟨_, constant_limit z (prepare z b p) N hN⟩

theorem strong_iff_lpo (z : TreeZ) (b : Bool) :
    (∀ p, ∃ x, OmegaHaarCompletionConverges (oZ z) (prepare z b p) x) ↔ TreeR.LPO :=
  forall_congr' (strong_iff_split z b)

theorem limit_realizes (z : TreeZ) (b : Bool) (p : TreeN → Bool)
    (x : H (oZ z)) (h : OmegaHaarCompletionConverges (oZ z) (prepare z b p) x) :
    CommonReadout z b p x := by
  obtain ⟨N,hN⟩ := settles_of_split z b p (split_of_limit z b p x h)
  rw [omegaHaarCompletion_limit_unique _ _ _ _ h (constant_limit z _ N hN)]
  intro a i
  cases TreeN.le_total i N with
  | inl he => exact (compatible z a b p (TreeN.le_refl i) he).symm
  | inr he => rw [hN i he]

theorem bounded_energy (z : TreeZ) (b : Bool) (p : TreeN → Bool) {n m : TreeN}
    (hn : TreeN.PathLE n m) :
    omegaHaarCompletion_energy (oZ z) (prepare z b p n) ≤
      omegaHaarCompletion_energy (oZ z) (prepare z b p m) ∧
    omegaHaarCompletion_energy (oZ z) (prepare z b p m) ≤ 𝟙 := by
  rw [finite_energy, finite_energy]
  refine ⟨TreeR.ofQ_le_ofQ (TreeR.foundInd_mono p hn), ?_⟩
  show ofQ (foundInd p m) ≤ ofQ (𝟙 : QStar)
  apply TreeR.ofQ_le_ofQ
  unfold TreeR.foundInd
  cases p (F p m) with
  | true => exact TOField.le_refl _
  | false => exact TOField.zero_le_one

theorem finite_test (z : TreeZ) (b : Bool) (p : TreeN → Bool) (N : TreeN) :
    (∃ i, TreeN.PathLE i N ∧ sample z b i (prepare z b p N) = 𝟙) ∨
    (∀ a i, TreeN.PathLE i N → sample z a i (prepare z b p N) = 𝟘) := by
  cases he : p (F p N) with
  | true =>
    left
    refine ⟨F p N, findFirst_le_self p N, ?_⟩
    unfold prepare
    rw [ite_eq_left he, sample_pulse, ite_eq_left rfl]
  | false =>
    right
    intro a i _
    unfold prepare
    rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true), sample_zero]

def Visible (z : TreeZ) (x : H (oZ z)) (t : TreeN) (a : Bool) (k : TreeN) : TreeR QStar :=
  B (oZ z) (T z t x) (M z a k)

theorem delay_all_ages (z : TreeZ) (b : Bool) (N t : TreeN)
    (ht : TreeN.PathLE t N) (a : Bool) (k : TreeN) :
    Visible z (Q z b (ss N)) t a k = 𝟘 := by
  obtain ⟨d,hd⟩ := TreeN.exists_of_lt (TreeN.lt_succ_of_le ht)
  rw [hd]
  exact ff_aut_dual_delay_silent z b a t d k

theorem equal_energy_divergence (z : TreeZ) (N : TreeN) :
    ∃ x y : H (oZ z),
      B (oZ z) x x = 𝟙 ∧ B (oZ z) y y = 𝟙 ∧
      (∀ t, TreeN.PathLE t N → ∀ a k, Visible z x t a k = Visible z y t a k) ∧
      sample z true N x = 𝟙 ∧ sample z true N y = 𝟘 := by
  refine ⟨Q z true (ss N), Q z false (ss N),
    ff_aut_dual_precursor_unit _ _ _, ff_aut_dual_precursor_unit _ _ _, ?_, ?_, ?_⟩
  · intro t ht a k
    rw [delay_all_ages _ _ _ _ ht, delay_all_ages _ _ _ _ ht]
  · rw [sample_pulse, ite_eq_left rfl]
  · rw [sample_pulse, ite_eq_right (by intro h; cases h)]

theorem unit_cost (z : TreeZ) (b : Bool) (x : H (oZ z)) (i : TreeN)
    (hi : sample z b i x = 𝟙) : 𝟙 ≤ B (oZ z) x x := by
  have h := ff_hist_minimum_energy z (fun _ => 𝟙) [(b,i)] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) x
    (by
      intro j hj
      rw [List.mem_singleton] at hj
      subst j
      exact hi)
  rw [ffHistoryEnergy, ffHistoryEnergy, mul_one, add_zero] at h
  exact h

def TightReadout (z : TreeZ) (b : Bool) (x : H (oZ z)) : Prop :=
  ∃ (y : H (oZ z)) (N : TreeN),
    (∀ i, TreeN.PathLT N i → sample z b i y = 𝟘) ∧ r73HaarSqDist (oZ z) x y < 𝟙

theorem tight_of_stage (z : TreeZ) (b : Bool) (p : TreeN → Bool) (N : TreeN) :
    TightReadout z b (prepare z b p N) := by
  refine ⟨prepare z b p N, N, ?_, ?_⟩
  · intro i hi
    unfold prepare
    cases he : p (F p N) with
    | false => exact sample_zero _ _ _
    | true =>
      rw [ite_eq_left rfl, sample_pulse, ite_eq_right]
      intro h
      have ei : i = F p N := congrArg Prod.snd h
      rw [ei] at hi
      exact TreeN.not_lt_of_le (findFirst_le_self p N) hi
  · unfold r73HaarSqDist
    rw [(omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl,
        ← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_zero_right]
    exact TreeR.zero_lt_one

theorem split_of_tight (z : TreeZ) (b : Bool) (p : TreeN → Bool) (x : H (oZ z))
    (hr : CommonReadout z b p x) (ht : TightReadout z b x) :
    (∃ i, p i = true) ∨ ∀ i, p i = false := by
  obtain ⟨y,N,hy,hd⟩ := ht
  cases he : p (F p N) with
  | true => exact Or.inl ⟨F p N,he⟩
  | false =>
    right
    intro n
    apply bool_false_of_ne_true
    intro hn
    obtain ⟨i,hi⟩ := (hit_iff z b p).mpr ⟨n,hn⟩
    cases TreeN.le_or_lt i N with
    | inl hle =>
      rw [compatible z b b p (TreeN.le_refl i) hle] at hi
      unfold prepare at hi
      rw [ite_eq_right (by rw [he]; exact Bool.false_ne_true), sample_zero] at hi
      exact TreeR.zero_ne_one hi
    | inr hlt =>
      have hxy : sample z b i (omegaHaarCompletion_difference (oZ z) x y) = 𝟙 := by
        unfold sample
        rw [← ff_hist_sample_adjoint, omegaHaarCompletion_pair_difference_right,
            ff_hist_sample_adjoint, ff_hist_sample_adjoint]
        change sample z b i x + -sample z b i y = 𝟙
        rw [hr b i, hi, hy i hlt, neg_zero, add_zero]
      have hcost := unit_cost _ _ _ _ hxy
      rw [omegaHaarCompletion_pair_self] at hcost
      exact TreeR.not_lt_of_le hcost hd

theorem tight_realization_iff_strong (z : TreeZ) (b : Bool) (p : TreeN → Bool) :
    (∃ x, CommonReadout z b p x ∧ TightReadout z b x) ↔
    (∃ x, OmegaHaarCompletionConverges (oZ z) (prepare z b p) x) := by
  rw [strong_iff_split]
  constructor
  · rintro ⟨x,hr,ht⟩
    exact split_of_tight z b p x hr ht
  · intro h
    obtain ⟨N,hN⟩ := settles_of_split z b p h
    exact ⟨_, limit_realizes z b p _ (constant_limit z _ N hN), tight_of_stage z b p N⟩

end LocalStar.Rootless.RegionalLogic
