import Phase3_0007.PairedSeries
import Phase3_0146.ProvenanceMoments
import Phase3_0148.IntrinsicAuxHistory

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "pair" => omegaHaarCompletion_pair
local notation "dist" => r73HaarSqDist
local notation "Le" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "cls" => omegaHaarNamedEnergy_class

def p3icPrefix (o : OmegaNode TreeN.zero) (u : TreeN → H o) (a : TreeN → TreeR QStar)
    (n : TreeN) : H o :=
  p3bFiniteLinearSum o (p3gPrefix n) u a

theorem p3ic_fin_coeff (o : OmegaNode TreeN.zero) (u : TreeN → H o)
    (a : TreeN → TreeR QStar) (i : TreeN) (F : List TreeN) (hF : NodupL F)
    (hU : ∀ j, pair o (u j) (u j) = 𝟙)
    (hO : ∀ j k, j ≠ k → pair o (u j) (u k) = 𝟘)
    (hi : InL i F) : pair o (u i) (p3bFiniteLinearSum o F u a) = a i := by
  induction F with
  | nil => exact False.elim hi
  | cons j F ih =>
    change ¬ InL j F ∧ NodupL F at hF
    change i = j ∨ InL i F at hi
    change pair o (u i) (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (a j) (u j))
      (p3bFiniteLinearSum o F u a)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    rcases hi with e | hi
    · subst j
      rw [hU,mul_one]
      have hvan : pair o (u i) (p3bFiniteLinearSum o F u a) = 𝟘 := by
        clear ih
        induction F with
        | nil => exact omegaHaarCompletion_pair_zero_right o _
        | cons j F ih =>
          change ¬ (i = j ∨ InL i F) ∧ NodupL _ at hF
          have hne : i ≠ j := fun e => hF.1 (Or.inl e)
          have htail := ih ⟨fun h => hF.1 (Or.inr h),hF.2.2⟩
          change pair o (u i) (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (a j) (u j))
            (p3bFiniteLinearSum o F u a)) = _
          rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hO _ _ hne,mul_zero,zero_add,htail]
      rw [hvan,add_zero]
    · have hne : i ≠ j := fun e => hF.1 (e ▸ hi)
      rw [hO _ _ hne,mul_zero,zero_add]
      exact ih hF.2 hi

theorem p3ic_cross (o : OmegaNode TreeN.zero) (u : TreeN → H o)
    (a : TreeN → TreeR QStar) (n m : TreeN) (hnm : Le n m)
    (hU : ∀ j, pair o (u j) (u j) = 𝟙)
    (hO : ∀ j k, j ≠ k → pair o (u j) (u k) = 𝟘) :
    pair o (p3icPrefix o u a m) (p3icPrefix o u a n) = p3gSquareSum a n := by
  unfold p3icPrefix p3gSquareSum
  rw [p3b_finite_linear_sum_pair o (p3gPrefix n)]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_pair_comm,
    p3ic_fin_coeff o u a i _ (p3g_prefix_nodup m) hU hO
      ((p3g_prefix_mem m i).mpr (TreeN.lt_of_lt_of_le ((p3g_prefix_mem n i).mp hi) hnm))]

theorem p3ic_dist (o : OmegaNode TreeN.zero) (u : TreeN → H o)
    (a : TreeN → TreeR QStar) (n m : TreeN) (hnm : Le n m)
    (hU : ∀ j, pair o (u j) (u j) = 𝟙)
    (hO : ∀ j k, j ≠ k → pair o (u j) (u k) = 𝟘) :
    dist o (p3icPrefix o u a m) (p3icPrefix o u a n) = p3gSquareSum a m + -p3gSquareSum a n := by
  let A := p3icPrefix o u a m
  let B := p3icPrefix o u a n
  have ha : pair o A A = p3gSquareSum a m := p3ic_cross o u a m m (TreeN.le_refl _) hU hO
  have hb : pair o B B = p3gSquareSum a n := p3ic_cross o u a n n (TreeN.le_refl _) hU hO
  have hc : pair o A B = p3gSquareSum a n := p3ic_cross o u a n m hnm hU hO
  have hd : pair o B A = p3gSquareSum a n := (omegaHaarCompletion_pair_comm o B A).trans hc
  change omegaHaarCompletion_energy o (omegaHaarCompletion_difference o A B) = _
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    ha,hb,hc,hd,add_neg_cancel,neg_zero,add_zero]

theorem p3ic_complete (o : OmegaNode TreeN.zero) (u : TreeN → H o)
    (a : TreeN → TreeR QStar) (μ : TreeN → TreeN) (ht : p3gSquareTail a μ)
    (hU : ∀ j, pair o (u j) (u j) = 𝟙)
    (hO : ∀ j k, j ≠ k → pair o (u j) (u k) = 𝟘)
    (N : TreeN → OmegaHaarNamedEnergyCauchy o) (hn : ∀ n, cls o (N n) = p3icPrefix o u a n) :
    ∃ L : H o, OmegaHaarCompletionConverges o (p3icPrefix o u a) L ∧
      ∀ i, pair o (u i) L = a i := by
  have hc := (r73_haarCauchy_iff_sqDist o (p3icPrefix o u a) μ).2 (by
    intro k n m hn hm
    rcases TreeN.lt_or_eq_or_gt n m with hlt | he | hgt
    · rw [p3g_sqdist_symm,p3ic_dist o u a n m (TreeN.le_of_lt hlt) hU hO]
      exact ht k n m hn (TreeN.le_of_lt hlt)
    · subst m
      rw [p3ic_dist o u a n n (TreeN.le_refl n) hU hO]
      exact ht k n n hn (TreeN.le_refl n)
    · rw [p3ic_dist o u a m n (TreeN.le_of_lt hgt) hU hO]
      exact ht k m n hm (TreeN.le_of_lt hgt))
  obtain ⟨L,hL⟩ := omegaHaarCompletion_complete_of_named o _ μ hc N hn
  refine ⟨L,hL,fun i => ?_⟩
  apply p3g_pair_eventually_constant o _ L _ hL _ (TreeN.succ i)
  intro n hn
  exact p3ic_fin_coeff o u a i _ (p3g_prefix_nodup n) hU hO
    ((p3g_prefix_mem n i).mpr (TreeN.lt_of_succ_le hn))

local notation "n2" => TreeN.succ TreeN.one
local notation "n3" => TreeN.succ n2
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "cQ" => ((natCast n4 : QStar)*inv (natCast n5))
local notation "dQ" => ((natCast n3 : QStar)*inv (natCast n5))
local notation "c" => TreeR.ofQ cQ
local notation "d" => TreeR.ofQ dQ

def p3icPow (x : TreeR QStar) : TreeN → TreeR QStar
  | [] => 𝟙
  | _::n => x * p3icPow x n

def p3icCoeff (s : TreeN → Bool) (n : TreeN) : TreeR QStar :=
  if s n then -(d * p3icPow c n) else d * p3icPow c n

theorem p3ic_coeff_square (s : TreeN → Bool) (n : TreeN) :
    p3icCoeff s n * p3icCoeff s n = (d * p3icPow c n) * (d * p3icPow c n) := by
  unfold p3icCoeff
  cases s n <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_mul_neg]

theorem p3ic_mass (s : TreeN → Bool) (n : TreeN) :
    p3gSquareSum (p3icCoeff s) n + p3icPow c n * p3icPow c n = 𝟙 := by
  induction n with
  | nil => change 𝟘 + 𝟙 * 𝟙 = _; rw [one_mul,zero_add]
  | cons u n ih =>
    let t := p3icPow c n
    change (p3icCoeff s n * p3icCoeff s n + p3gSquareSum (p3icCoeff s) n) + (c*t)*(c*t) = _
    rw [p3ic_coeff_square,add_comm ((d*t)*(d*t))]
    rw [mul_mul_mul_comm d t d t,mul_mul_mul_comm c t c t,add_assoc,← right_distrib,
      p3ca_unit,one_mul]
    exact ih

local notation "sq" => (fun x : TreeR QStar => x*x)
local notation "E" => (fun k : TreeN => TreeR.ofQ (eps (K := QStar) k))

theorem p3ic_decay_ratio : sq (sq c) ≤ E TreeN.one := by
  let q : QStar := (natCast n2)*inv (natCast n3)
  have hc : cQ*cQ ≤ q := by
    decide +kernel
  have hq : (𝟘 : QStar) ≤ q := by decide +kernel
  have hs : q*q ≤ eps (K := QStar) TreeN.one := by decide +kernel
  have hz : (𝟘 : QStar) ≤ cQ*cQ := by decide +kernel
  have h1 := TOField.mul_le_mul_of_nonneg_left hz hc
  have h2 := TOField.mul_le_mul_of_nonneg_left hq hc
  rw [mul_comm q (cQ*cQ)] at h2
  change (c*c)*(c*c) ≤ TreeR.ofQ (eps (K := QStar) TreeN.one)
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (TOField.le_trans (TOField.le_trans h1 h2) hs)

theorem p3ic_ratio_le_one : sq c ≤ (𝟙 : TreeR QStar) := by
  have h := TreeR.add_le_add_right (sq c) (omegaReal_square_nonneg d)
  rw [zero_add,p3ca_unit] at h
  exact h

theorem p3ic_square_succ (n : TreeN) :
    sq (p3icPow c (TreeN.succ n)) = sq c * sq (p3icPow c n) := by
  change (c * p3icPow c n)*(c * p3icPow c n) = _
  rw [mul_mul_mul_comm]

theorem p3ic_square_antitone (n m : TreeN) (hnm : Le n m) :
    sq (p3icPow c m) ≤ sq (p3icPow c n) := by
  induction hnm with
  | zero_le k =>
    change sq (p3icPow c k) ≤ sq (𝟙 : TreeR QStar)
    induction k with
    | nil => exact TreeR.le_refl _
    | cons u k ih =>
      rw [UnaryPath.cons_eq_extend, p3ic_square_succ]
      have h := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (p3icPow c k)) p3ic_ratio_le_one
      rw [mul_one,mul_comm] at h
      exact TreeR.le_trans h ih
  | succ_le j k h ih =>
    rw [UnaryPath.cons_eq_extend j,UnaryPath.cons_eq_extend k]
    rw [p3ic_square_succ,p3ic_square_succ]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg c) ih

theorem p3ic_dyadic (k : TreeN) : sq (p3icPow c (p3gTwice k)) ≤ E k := by
  induction k with
  | nil =>
    change (𝟙 : TreeR QStar)*𝟙 ≤ TreeR.ofQ (eps (K := QStar) TreeN.zero)
    rw [eps_zero,TreeR.ofQ_one,one_mul]
    exact TreeR.le_refl _
  | cons u k ih =>
    change sq (p3icPow c (TreeN.succ (TreeN.succ (p3gTwice k)))) ≤ E (TreeN.succ k)
    rw [p3ic_square_succ,p3ic_square_succ,← mul_assoc]
    have h1 := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (sq c)) ih
    have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg k)) p3ic_decay_ratio
    rw [mul_comm (E k) (sq (sq c)),mul_comm (E k) (E TreeN.one),← TreeR.ofQ_mul,← eps_add] at h2
    exact TreeR.le_trans h1 h2

theorem p3ic_geo_tail (s : TreeN → Bool) : p3gSquareTail (p3icCoeff s) p3gTwice := by
  intro k n m hn hm
  let A := p3gSquareSum (p3icCoeff s) n
  let B := p3gSquareSum (p3icCoeff s) m
  have hb : B ≤ 𝟙 := by
    have h := TreeR.add_le_add_left B (omegaReal_square_nonneg (p3icPow c m))
    rw [add_zero,p3ic_mass s m] at h
    exact h
  have h := TreeR.add_le_add_right (-A) hb
  have he : (𝟙 : TreeR QStar) + -A = sq (p3icPow c n) := by
    rw [← p3ic_mass s n,add_comm A,add_assoc,add_neg_cancel,add_zero]
  rw [he] at h
  exact TreeR.le_trans h (TreeR.le_trans (p3ic_square_antitone _ _ hn) (p3ic_dyadic k))

local notation "N" => OmegaHaarNamedEnergyCauchy
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))

def p3icReflectName (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : N o) : N o :=
  omegaHaarNamedSum o
    (omegaHaarNamedScale o (constSeq ((𝟙 : QStar) + 𝟙))
      (omegaHaarNamedStage_constant o (omegaHaarNamedReminimize o a X)))
    (omegaHaarNamedNeg o X)

theorem p3ic_reflect_class (o : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (X : N o) :
    cls o (p3icReflectName o a X) = omegaHaarCompletion_reflection o a (cls o X) := by
  have he : TreeR.ofQ ((𝟙 : QStar)+𝟙) = omegaRealTwo := by
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
    rfl
  have hp : cls o (omegaHaarNamedStage_constant o (omegaHaarNamedReminimize o a X)) =
      omegaHaarCompletion_reminimize o a (cls o X) := by
    change omegaHaarCompletion_includeNamed o (omegaHaarNamedReminimize o a X) = _
    apply omegaHaarNamedEnergyCompletion_pinned_injective o
    rw [omegaHaarCompletion_includeNamed_pinned,omegaHaarCompletion_reminimize_pinned] <;> rfl
  change omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ ((𝟙 : QStar)+𝟙))
    (cls o (omegaHaarNamedStage_constant o (omegaHaarNamedReminimize o a X))))
    (omegaHaarCompletion_neg o (cls o X)) = _
  rw [he,hp]
  rfl

def p3icWordName (o : OmegaNode TreeN.zero) : List OmegaHaarAnchorIndex → N o → N o
  | [], X => X
  | a::w, X => p3icReflectName o a (p3icWordName o w X)

theorem p3ic_word_class (o : OmegaNode TreeN.zero) (w : List OmegaHaarAnchorIndex) (X : N o) :
    cls o (p3icWordName o w X) = p3cvEval o w (cls o X) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change cls o (p3icReflectName o a (p3icWordName o w X)) = _
    rw [p3ic_reflect_class, ih]
    rfl

def p3icTransportName (t : TreeZ) (o : OmegaNode TreeN.zero) (X : N o) : N o :=
  omegaHaarNamedEnergyRebase (omegaTranslate TreeN.zero (-t) o) o (p3selPullCauchy t o X)

theorem p3ic_transport_class (t : TreeZ) (o : OmegaNode TreeN.zero) (X : N o) :
    cls o (p3icTransportName t o X) = p3selTransport t o (cls o X) := rfl

def p3icBackName (z : TreeZ) (X : N (oZ z)) : N (oZ z) :=
  let o := oZ z
  let w := [p3daBinaryChild,p3daBinaryChild]
  let a := r249Deep o TreeN.zero n4 w
  let b := r249Base o TreeN.zero
  p3icWordName o [a,b,a,b,a]
    (p3icTransportName (-(-TreeZ.oneZ)) o (p3icWordName o (p3cvLetters o w).reverse X))

theorem p3ic_back_class (z : TreeZ) (X : N (oZ z)) :
    cls (oZ z) (p3icBackName z X) = p3caBack z (cls (oZ z) X) := by
  unfold p3icBackName
  dsimp only
  rw [p3ic_word_class,p3ic_transport_class,p3ic_word_class]
  rfl

def p3icInlet (z : TreeZ) (y : H (oZ z)) : TreeN → H (oZ z)
  | [] => p3caBack z y
  | _::n => p3caBack z (p3icInlet z y n)

def p3icInletName (z : TreeZ) (Y : N (oZ z)) : TreeN → N (oZ z)
  | [] => p3icBackName z Y
  | _::n => p3icBackName z (p3icInletName z Y n)

theorem p3ic_inlet_class (z : TreeZ) (Y : N (oZ z)) (n : TreeN) :
    cls (oZ z) (p3icInletName z Y n) = p3icInlet z (cls (oZ z) Y) n := by
  induction n with
  | nil => exact p3ic_back_class z Y
  | cons k n ih =>
    change cls (oZ z) (p3icBackName z (p3icInletName z Y n)) = _
    rw [p3ic_back_class,ih]
    rfl

def p3icQPow : TreeN → QStar
  | [] => 𝟙
  | _::n => cQ * p3icQPow n

theorem p3ic_qpow (n : TreeN) : TreeR.ofQ (p3icQPow n) = p3icPow c n := by
  induction n with
  | nil => exact TreeR.ofQ_one
  | cons k n ih =>
    change TreeR.ofQ (cQ * p3icQPow n) = _
    rw [TreeR.ofQ_mul,ih]
    rfl

def p3icQCoeff (s : TreeN → Bool) (n : TreeN) : QStar :=
  if s n then -(dQ*p3icQPow n) else dQ*p3icQPow n

theorem p3ic_qcoeff (s : TreeN → Bool) (n : TreeN) :
    TreeR.ofQ (p3icQCoeff s n) = p3icCoeff s n := by
  unfold p3icQCoeff p3icCoeff
  cases s n <;> simp only [Bool.false_eq_true,ite_true,ite_false,TreeR.ofQ_neg,TreeR.ofQ_mul,p3ic_qpow]

def p3icSumName (o : OmegaNode TreeN.zero) (U : TreeN → N o) (s : TreeN → Bool) :
    List TreeN → N o
  | [] => omegaHaarNamedStage_constant o (omegaHaarFiniteNamedStage ⟨o,TreeN.zero⟩ FinPot.zero
      (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero))))
  | i::F => omegaHaarNamedSum o (omegaHaarNamedScale o (constSeq (p3icQCoeff s i)) (U i))
      (p3icSumName o U s F)

theorem p3ic_sum_class (o : OmegaNode TreeN.zero) (U : TreeN → N o) (s : TreeN → Bool) (F : List TreeN) :
    cls o (p3icSumName o U s F) = p3bFiniteLinearSum o F (fun i => cls o (U i)) (p3icCoeff s) := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    change omegaHaarCompletion_add o (omegaHaarCompletion_scale o (TreeR.ofQ (p3icQCoeff s i)) (cls o (U i)))
      (cls o (p3icSumName o U s F)) = _
    rw [p3ic_qcoeff,ih]
    rfl

theorem p3ic_complete_actual_inlet (z : TreeZ) (y : H (oZ z)) (sgn : TreeN → Bool)
    (hu : ∀ i, pair (oZ z) (p3icInlet z y i) (p3icInlet z y i) = 𝟙)
    (ho : ∀ i j, i ≠ j → pair (oZ z) (p3icInlet z y i) (p3icInlet z y j) = 𝟘) :
    ∃ V : H (oZ z), OmegaHaarCompletionConverges (oZ z) (p3icPrefix (oZ z) (p3icInlet z y) (p3icCoeff sgn)) V ∧
      ∀ i, pair (oZ z) (p3icInlet z y i) V = p3icCoeff sgn i := by
  induction y using Quotient.ind with
  | _ Y =>
    apply p3ic_complete (oZ z) _ _ _ (p3ic_geo_tail sgn) hu ho
      (fun n => p3icSumName (oZ z) (p3icInletName z Y) sgn (p3gPrefix n))
    intro n
    rw [p3ic_sum_class]
    unfold p3icPrefix
    have he : (fun i => cls (oZ z) (p3icInletName z Y i)) = p3icInlet z (cls (oZ z) Y) := by
      funext i
      exact p3ic_inlet_class z Y i
    rw [he]
    rfl

theorem p3ic_energy_one (o : OmegaNode TreeN.zero) (u : TreeN → H o) (sgn : TreeN → Bool)
    (hU : ∀ j, pair o (u j) (u j) = 𝟙)
    (hO : ∀ j k, j ≠ k → pair o (u j) (u k) = 𝟘)
    (L : H o) (hL : OmegaHaarCompletionConverges o (p3icPrefix o u (p3icCoeff sgn)) L) :
    pair o L L = 𝟙 := by
  rw [omegaHaarCompletion_pair_self]
  apply TreeR.limit_unique (p3g_strong_energy_converges o _ L hL)
  intro k
  refine ⟨p3gTwice k, fun n hn => ?_⟩
  dsimp only
  rw [← omegaHaarCompletion_pair_self,
    p3ic_cross o u (p3icCoeff sgn) n n (TreeN.le_refl _) hU hO]
  let S := p3gSquareSum (p3icCoeff sgn) n
  let T := sq (p3icPow c n)
  have he : S+T = 𝟙 := p3ic_mass sgn n
  have ht : T ≤ E k := TreeR.le_trans (p3ic_square_antitone _ _ hn) (p3ic_dyadic k)
  change S ≤ 𝟙 + E k ∧ 𝟙 ≤ S + E k
  have h1 := TreeR.add_le_add_left S (omegaReal_square_nonneg (p3icPow c n))
  rw [add_zero,he] at h1
  have h2 := TreeR.add_le_add_left (𝟙 : TreeR QStar) (TreeR.ofQ_le_ofQ (eps_nonneg k))
  rw [TreeR.ofQ_zero,add_zero] at h2
  have h3 := TreeR.add_le_add_left S ht
  rw [he] at h3
  exact ⟨TreeR.le_trans h1 h2,h3⟩

abbrev p3icIter := p3pmIter

theorem p3ic_pair_left_inlet (z : TreeZ) (seed x : H (oZ z)) (m : TreeN) :
    pair (oZ z) seed (p3icIter z (TreeN.succ m) x) =
      pair (oZ z) (p3icInlet z seed m) x := by
  have h (v : H (oZ z)) (n : TreeN) :
      p3icInlet z (p3caBack z v) n = p3caBack z (p3icInlet z v n) := by
    induction n with
    | nil => rfl
    | cons k n ih =>
      change p3caBack z (p3icInlet z (p3caBack z v) n) = _
      rw [ih]
      rfl
  induction m generalizing seed with
  | nil => exact p3ca_step_adj z x seed
  | cons u m ih =>
    change pair (oZ z) seed (p3csStep z (p3icIter z (TreeN.succ m) x)) = _
    rw [p3ca_step_adj,ih,h]
    rfl

theorem p3ic_inlet_unit_of_seed (z : TreeZ) (y : H (oZ z))
    (h : pair (oZ z) y y = 𝟙) (i : TreeN) :
    pair (oZ z) (p3icInlet z y i) (p3icInlet z y i) = 𝟙 := by
  induction i with
  | nil => rw [p3icInlet,p3ra_back_pair,h]
  | cons u i ih =>
    change pair (oZ z) (p3caBack z (p3icInlet z y i)) (p3caBack z (p3icInlet z y i)) = _
    rw [p3ra_back_pair,ih]

theorem p3ic_inlet_orth_of_seed (z : TreeZ) (y : H (oZ z))
    (h : ∀ m : TreeN, pair (oZ z) y (p3icIter z (TreeN.succ m) y) = 𝟘)
    (i j : TreeN) (hne : i ≠ j) :
    pair (oZ z) (p3icInlet z y i) (p3icInlet z y j) = 𝟘 := by
  have hh (k : TreeN) :
      pair (oZ z) y (p3icInlet z y k) = 𝟘 := by
    have hh := h k
    rw [p3ic_pair_left_inlet,omegaHaarCompletion_pair_comm] at hh
    exact hh
  induction i generalizing j with
  | nil =>
    cases j with
    | nil => exact False.elim (hne rfl)
    | cons u j =>
      change pair (oZ z) (p3caBack z y) (p3caBack z (p3icInlet z y j)) = _
      rw [p3ra_back_pair]
      exact hh _
  | cons u i ih =>
    cases j with
    | nil =>
      change pair (oZ z) (p3caBack z (p3icInlet z y i)) (p3caBack z y) = _
      rw [p3ra_back_pair,omegaHaarCompletion_pair_comm]
      exact hh _
    | cons v j =>
      change pair (oZ z) (p3caBack z (p3icInlet z y i)) (p3caBack z (p3icInlet z y j)) = _
      rw [p3ra_back_pair]
      exact ih j (fun h => hne (by subst j; cases u; cases v; rfl))

theorem p3ic_outside_orth (o : OmegaNode TreeN.zero) (u : TreeN → H o) (a : TreeN → TreeR QStar)
    (w L : H o) (hL : OmegaHaarCompletionConverges o (p3icPrefix o u a) L)
    (hw : ∀ i, pair o w (u i) = 𝟘) : pair o w L = 𝟘 := by
  apply p3f_pair_zero_of_strong_limit o _ L w hL
  intro n
  unfold p3icPrefix
  induction (p3gPrefix n) with
  | nil => exact omegaHaarCompletion_pair_zero_right o _
  | cons i F ih =>
    change pair o w (omegaHaarCompletion_add o (omegaHaarCompletion_scale o (a i) (u i))
      (p3bFiniteLinearSum o F u a)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hw,mul_zero,zero_add,ih]

theorem p3ic_signed_complete (z : TreeZ) (y : H (oZ z)) (lag : TreeN)
    (hu : ∀ i, pair (oZ z) (p3icInlet z y i) (p3icInlet z y i) = 𝟙)
    (ho : ∀ i j, i ≠ j → pair (oZ z) (p3icInlet z y i) (p3icInlet z y j) = 𝟘) :
    ∃ V : H (oZ z), pair (oZ z) V V = 𝟙 ∧
      (∀ m : TreeN, pair (oZ z) y (p3icIter z (TreeN.succ m) V) =
        IntrinsicAuxHistory.auxInput lag (fun j => d * p3icPow c j) m) ∧
      (∀ w : H (oZ z), (∀ i, pair (oZ z) w (p3icInlet z y i) = 𝟘) → pair (oZ z) w V = 𝟘) := by
  let sgn := IntrinsicAuxHistory.phase lag
  obtain ⟨V,hV,hentry⟩ := p3ic_complete_actual_inlet z y sgn hu ho
  refine ⟨V,p3ic_energy_one _ _ _ hu ho V hV,?_,?_⟩
  · intro m
    rw [p3ic_pair_left_inlet,hentry]
    rfl
  · intro w hw
    exact p3ic_outside_orth _ _ _ w V hV hw

theorem p3ic_two_label_imitation (z : TreeZ) (y : H (oZ z)) (lag : TreeN)
    (hu : ∀ i, pair (oZ z) (p3icInlet z y i) (p3icInlet z y i) = 𝟙)
    (ho : ∀ i j, i ≠ j → pair (oZ z) (p3icInlet z y i) (p3icInlet z y j) = 𝟘) :
    ∃ V : H (oZ z), pair (oZ z) V V = 𝟙 ∧
      (∀ w : H (oZ z), (∀ i, pair (oZ z) w (p3icInlet z y i) = 𝟘) → pair (oZ z) w V = 𝟘) ∧
      ∀ (half : TreeR QStar) (m : TreeN),
        let r := fun j => pair (oZ z) y (p3icIter z (TreeN.succ j) V)
        IntrinsicAuxHistory.read (IntrinsicAuxHistory.auxPair half (r m)
          (IntrinsicAuxHistory.delay r (TreeN.succ lag) m)) =
        IntrinsicAuxHistory.read (IntrinsicAuxHistory.mainPair half (d * p3icPow c m)
          (IntrinsicAuxHistory.delay (fun j => d * p3icPow c j) (TreeN.succ lag) m)) := by
  obtain ⟨V,hV,hentry,hw⟩ := p3ic_signed_complete z y lag hu ho
  refine ⟨V,hV,hw,fun half m => ?_⟩
  dsimp only
  rw [show (fun j => pair (oZ z) y (p3icIter z (TreeN.succ j) V)) =
      IntrinsicAuxHistory.auxInput lag (fun j => d * p3icPow c j) from funext hentry]
  rw [hentry]
  exact IntrinsicAuxHistory.entry_read half lag (fun j => d * p3icPow c j) m

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ic_fin_coeff
#print axioms LocalStar.Rootless.p3ic_cross
#print axioms LocalStar.Rootless.p3ic_dist
#print axioms LocalStar.Rootless.p3ic_complete

#print axioms LocalStar.Rootless.p3ic_mass
#print axioms LocalStar.Rootless.p3ic_dyadic
#print axioms LocalStar.Rootless.p3ic_geo_tail
#print axioms LocalStar.Rootless.p3ic_reflect_class
#print axioms LocalStar.Rootless.p3ic_back_class
#print axioms LocalStar.Rootless.p3ic_complete_actual_inlet
#print axioms LocalStar.Rootless.p3ic_energy_one

#print axioms LocalStar.Rootless.p3ic_inlet_unit_of_seed
#print axioms LocalStar.Rootless.p3ic_inlet_orth_of_seed
#print axioms LocalStar.Rootless.p3ic_outside_orth

#print axioms LocalStar.Rootless.p3ic_signed_complete
#print axioms LocalStar.Rootless.p3ic_two_label_imitation
