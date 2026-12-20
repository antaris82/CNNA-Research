import Phase3_0227.CL225StarBound
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.StarTail
open StarCompression StarBound StarStride

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "Q" => r249Base
local notation "R" => omegaHaarCompletion_reflection
local notation "d" => r86C_haarDist
local notation "t" => omegaRealTwo
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def count (n : TreeN) : F := ofQ (natCast n)

theorem turn_isometry (p : N) (k m : TreeN) (x y : H p) :
    d p (turn p k m x) (turn p k m y) = d p x y := by
    unfold r86C_haarDist r85D_energyNorm
    rw [← omegaHaarCompletion_pair_self,turn_distance,omegaHaarCompletion_pair_self]

theorem even_distance (p : N) (k m n : TreeN) (x : H p) :
    d p (orbit p k m (n+n) x) x ≤ count n * d p (turn p k m (turn p k m x)) x := by
    induction n with
    | nil =>
      change d p x x ≤ ofQ (𝟘 : QStar) * _
      rw [(r86C_haarDist_zero_iff p x x).mpr rfl,ofQ_zero,zero_mul]
      exact TreeR.le_refl _
    | cons i n ih =>
      cases i
      change d p (orbit p k m (s n + s n) x) x ≤ ofQ (𝟙 + natCast n) * _
      rw [TreeN.succ_add,TreeN.add_succ,ofQ_add,ofQ_one,right_distrib,one_mul,add_comm (d p _ _)]
      apply TreeR.le_trans (r87C_haarDist_triangle p _ (turn p k m (turn p k m x)) _)
      change d p (turn p k m (turn p k m (orbit p k m (n+n) x)))
        (turn p k m (turn p k m x)) + _ ≤ _
      rw [turn_isometry,turn_isometry]
      exact TreeR.add_le_add_right _ ih

theorem square_mono (a b : F) (ha : 𝟘 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
    have h := TreeR.mul_le_mul_of_nonneg_left ha hab
    rw [mul_comm a b] at h
    exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans ha hab) hab)

theorem even_bound (p : N) (k m n : TreeN) (hkm : TreeN.PathLT k m) (x : H p) :
    E p (D p (orbit p k m (n+n) x) x) ≤
      (count n * count n) * (factor k m * E p x) := by
    have h := square_mono _ _ (r86C_haarDist_nonneg p _ _) (even_distance p k m n x)
    rw [r86C_haarDist_square,mul_assoc,mul_left_comm (d p _ _) (count n),
        r86C_haarDist_square,← mul_assoc] at h
    exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
      (full_bound p k m hkm x))

theorem orbit_shift (p : N) (k m n : TreeN) (x : H p) :
    orbit p k m n (turn p k m x) = turn p k m (orbit p k m n x) := by
    induction n with
    | nil => rfl
    | cons i n ih => cases i; exact congrArg (turn p k m) ih

theorem orbit_twice (p : N) (k m n : TreeN) (x : H p) :
    orbit p k m (n+n) x = orbit p k m n (orbit p k m n x) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      change orbit p k m (s n + s n) x = orbit p k m (s n) (orbit p k m (s n) x)
      rw [TreeN.succ_add,TreeN.add_succ]
      change turn p k m (turn p k m (orbit p k m (n+n) x)) =
        turn p k m (orbit p k m n (turn p k m (orbit p k m n x)))
      rw [ih,orbit_shift]

theorem orbit_pair (p : N) (k m n : TreeN) (x y : H p) :
    B p (orbit p k m n x) (orbit p k m n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      exact (turn_pair p k m _ _).trans ih

theorem reflection_twist (p : N) (k m n : TreeN) (x y : H p) :
    B p (R p (Q p k) x) (orbit p k m n y) =
      B p (R p (Q p k) (orbit p k m n x)) y := by
    induction n generalizing x y with
    | nil => rfl
    | cons i n ih =>
      cases i
      change B p (R p (Q p k) x) (R p (Q p k) (StarResonance.childMirror p k m (orbit p k m n y))) =
        B p (R p (Q p k) (turn p k m (orbit p k m n x))) y
      rw [omegaHaarCompletion_reflection_pair,← StarResonance.child_self,
          ← orbit_shift,← ih]
      change B p _ _ = B p (R p (Q p k) (R p (Q p k) (StarResonance.childMirror p k m x))) _
      rw [omegaHaarCompletion_reflection_involution]

theorem hidden_cross (p : N) (k m n : TreeN) (x : H p) (hx : P p (Q p k) x = Z p) :
    B p (orbit p k m (n+n) x) x =
      B p x x + -(t * B p (P p (Q p k) (orbit p k m n x)) (P p (Q p k) (orbit p k m n x))) := by
    have h := reflection_twist p k m n x (orbit p k m n x)
    rw [← orbit_twice,omegaHaarCompletion_pair_comm _ (R _ _ x),omegaHaarCompletion_pair_reflection_right,
        hx,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
        omegaHaarCompletion_pair_comm _ (R _ _ _),omegaHaarCompletion_pair_reflection_right,orbit_pair] at h
    rw [← neg_neg (B p (orbit _ _ _ _ _) x),h,neg_sub_eq,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]

theorem hidden_even (p : N) (k m n : TreeN) (x : H p) (hx : P p (Q p k) x = Z p) :
    E p (D p (orbit p k m (n+n) x) x) = (t*t) * E p (P p (Q p k) (orbit p k m n x)) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,orbit_pair,omegaHaarCompletion_pair_comm _ x (orbit _ _ _ _ _),
      hidden_cross p k m n x hx,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add,
      add_comm (B p x x),add_assoc,add_neg_cancel,add_zero,neg_neg,
      mul_assoc,omegaRealTwo_mul_eq_add (t * B p _ _)]

theorem leakage_bound (k m n : TreeN) (hkm : TreeN.PathLT k m) :
    leakage k m n ≤ (count n * count n) * ((t*t)*delta k m) := by
    let p : N := OmegaNode.spine TreeZ.zeroZ
    obtain ⟨x,hx,he,h⟩ := hidden_sharp p k m hkm
    have hb := even_bound p k m n hkm x
    rw [hidden_even p k m n x hx,h n,he,mul_one,factor,mul_assoc (t*t) (t*t),
      mul_left_comm (count n * count n) (t*t)] at hb
    have ht : (𝟘 : F) < t := by
      have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
      rw [zero_add] at hh
      exact TreeR.lt_trans TreeR.zero_lt_one hh
    exact TreeR.le_of_not_lt (fun hf =>
      TreeR.not_lt_of_le hb (TreeR.mul_lt_mul_of_pos_left (TreeR.mul_pos ht ht) hf))

theorem leakage_tail (k m n : TreeN) (hkm : TreeN.PathLT k m) :
    leakage k m n ≤ (count n * count n) * ((t*t)*ofQ (inv (r249P k))) :=
    TreeR.le_trans (leakage_bound k m n hkm)
      (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
        (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
          (TreeR.le_of_lt (delta_lt k m hkm))))

def cutoff (a ε : QStar) : TreeN := TOField.archBound (a * inv ε)

def budget (n : TreeN) : QStar := (natCast n * natCast n)*((𝟙+𝟙)*(𝟙+𝟙))

def evenBudget (n : TreeN) : QStar := budget n * ((𝟙+𝟙)*(𝟙+𝟙))

theorem cutoff_spec (a ε : QStar) (hε : 𝟘 < ε) (k : TreeN) (hk : TreeN.PathLE (cutoff a ε) k) :
    a * inv (r249P k) < ε := by
    have ht : a * inv ε < r249P k :=
      TOField.lt_of_le_of_lt (TOField.le_archBound _)
        (TOField.natCast_lt (TreeN.lt_succ_of_le (TreeN.le_trans hk
          (TreeN.le_of_lt (TreeN.lt_succ_self k)))))
    have ha := TOField.mul_lt_mul_of_pos_right hε ht
    rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos hε),mul_one] at ha
    have hq : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h := TOField.mul_lt_mul_of_pos_right (TOField.inv_pos hq) ha
    rw [mul_right_comm (r249P k),mul_inv_cancel' (LocalStar.ne_zero_of_pos hq),one_mul] at h
    exact h

theorem leakage_small (n : TreeN) (ε : QStar) (hε : 𝟘 < ε) (k m : TreeN)
    (hk : TreeN.PathLE (cutoff (budget n) ε) k) (hkm : TreeN.PathLT k m) :
    leakage k m n < ofQ ε := by
    have h := TreeR.ofQ_lt_ofQ (cutoff_spec (budget n) ε hε k hk)
    unfold budget at h
    simp only [ofQ_mul,ofQ_add,ofQ_one] at h
    rw [mul_assoc (_*_) ((𝟙+𝟙)*(𝟙+𝟙))] at h
    exact TreeR.lt_of_le_of_lt (leakage_tail k m n hkm) h

theorem even_small (n : TreeN) (ε : QStar) (hε : 𝟘 < ε) (k m : TreeN)
    (hk : TreeN.PathLE (cutoff (evenBudget n) ε) k) (hkm : TreeN.PathLT k m)
    (p : N) (x : H p) :
    E p (D p (orbit p k m (n+n) x) x) ≤ ofQ ε * E p x := by
    have h := TreeR.ofQ_lt_ofQ (cutoff_spec (evenBudget n) ε hε k hk)
    unfold evenBudget budget at h
    simp only [ofQ_mul,ofQ_add,ofQ_one] at h
    change ((count n * count n) * (t*t) * (t*t)) * _ < _ at h
    rw [mul_assoc (count n * count n),mul_assoc] at h
    have hg : (count n * count n) * factor k m ≤ ofQ ε :=
      TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
        (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _)
          (TreeR.le_of_lt (delta_lt k m hkm)))) (TreeR.le_of_lt h)
    have he := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p x) hg
    rw [mul_comm (E p x),mul_comm (E p x),mul_assoc (count n * count n)] at he
    exact TreeR.le_trans (even_bound p k m n hkm x) he

theorem prediction_small (n : TreeN) (ε : QStar) (hε : 𝟘 < ε) (k m : TreeN)
    (hk : TreeN.PathLE (cutoff (budget n) ε) k) (hkm : TreeN.PathLT k m)
    (p : N) (x : H p) :
    E p (D p (P p (Q p k) (orbit p k m n x))
           (P p (Q p k) (orbit p k m n (P p (Q p k) x)))) ≤
        ofQ ε * E p (D p x (P p (Q p k) x)) := by
    have h := TreeR.mul_le_mul_of_nonneg_left
      (omegaHaarCompletion_energy_nonneg p (D p x (P p (Q p k) x)))
      (TreeR.le_of_lt (leakage_small n ε hε k m hk hkm))
    rw [mul_comm (E p _),mul_comm (E p _)] at h
    exact TreeR.le_trans (prediction_bound p k m hkm x n) h

theorem leakage_limit (n : TreeN) (M : TreeN → TreeN) (hM : ∀ k, TreeN.PathLT k (M k)) :
    TreeR.ConvergesTo (fun k => leakage k (M k) n) 𝟘 := by
    intro i
    refine ⟨cutoff (budget n) (TOField.eps i), fun k hk => ?_⟩
    constructor
    · rw [zero_add]
      exact TreeR.le_of_lt (leakage_small n _ (TOField.eps_pos i) k (M k) hk (hM k))
    · have h : 𝟘 ≤ leakage k (M k) n := by
        let p : N := OmegaNode.spine TreeZ.zeroZ
        obtain ⟨x,_,_,hx⟩ := hidden_sharp p k (M k) (hM k)
        rw [← hx n]
        exact omegaHaarCompletion_energy_nonneg _ _
      have hh := TreeR.add_le_add h (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps i))
      rw [zero_add] at hh
      exact hh

theorem even_limit_unit (p : N) (n : TreeN) (M : TreeN → TreeN)
    (hM : ∀ k, TreeN.PathLT k (M k)) (x : H p) (hx : E p x ≤ 𝟙) :
    OmegaHaarCompletionConverges p (fun k => orbit p k (M k) (n+n) x) x := by
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro i
    refine ⟨cutoff (evenBudget n) (TOField.eps i), fun k hk => ?_⟩
    rw [← r86C_haarDist_square,r87C_haarDist_comm,r86C_haarDist_square]
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps i)) hx
    rw [mul_one] at h
    exact TreeR.le_trans (even_small n _ (TOField.eps_pos i) k (M k) hk (hM k) p x) h

theorem even_limit (p : N) (n : TreeN) (M : TreeN → TreeN)
    (hM : ∀ k, TreeN.PathLT k (M k)) (x : H p) :
    OmegaHaarCompletionConverges p (fun k => orbit p k (M k) (n+n) x) x := by
    obtain ⟨b,hb⟩ := TreeR.archimedean (E p x)
    unfold TreeR.natR at hb
    have hp := TreeR.lt_of_le_of_lt (omegaHaarCompletion_energy_nonneg p x) hb
    rw [← ofQ_zero] at hp
    have hbq := TreeR.lt_of_ofQ_lt hp
    apply (r73_haarConverges_iff_sqDist _ _ _).mpr
    intro i
    let ε : QStar := TOField.eps i * inv (natCast b)
    have hε : 𝟘 < ε := TOField.mul_pos (TOField.eps_pos _) (TOField.inv_pos hbq)
    refine ⟨cutoff (evenBudget n) ε, fun k hk => ?_⟩
    rw [← r86C_haarDist_square,r87C_haarDist_comm,r86C_haarDist_square]
    have hpos : (𝟘 : F) < ofQ ε := by
        rw [← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ hε
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) (TreeR.le_of_lt hb)
    have hprod : ε * natCast b = TOField.eps i := by
        unfold ε
        rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos hbq),mul_one]
    rw [← ofQ_mul,hprod] at h
    exact TreeR.le_trans (even_small n ε hε k (M k) hk (hM k) p x) h

end LocalStar.Rootless.StarTail
