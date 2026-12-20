import Phase3_0228.CL226OutwardStar

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.LateWords
open Energy Ground FTree OutwardStar

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => r73HaarSqDist p
local notation "pin" => omegaHaarNamedEnergyCompletion_pinned p
local notation "diff" => omegaHaarCompletion_difference p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "B" => omegaHaarCompletion_pair p
local notation "s" => TreeN.succ


structure Still (k : TreeN) (U : H → H) : Prop where
  fixed : ∀ x, U (P (p3dotOut k) x) = P (p3dotOut k) x
  pair : ∀ x y, B (U x) (U y) = B x y

theorem comp (k : TreeN) (U V : H → H) (h : Still p k U) (g : Still p k V) :
    Still p k (fun x => U (V x)) := by
  constructor
  · intro x
    rw [g.fixed,h.fixed]
  · intro x y
    rw [h.pair,g.pair]

theorem old_read (k : TreeN) (U : H → H) (h : Still p k U) (x : H) :
    P (p3dotOut k) (U x) = P (p3dotOut k) x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint]
  exact (congrArg (fun z => B z (U x)) (h.fixed u).symm).trans (h.pair _ _)

theorem distance (k : TreeN) (U : H → H) (h : Still p k U) (x y : H) :
    D (U x) (U y) = D x y := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,h.pair]

private theorem triangle (X Y W : H) : D X Y ≤ omegaRealTwo * D X W + omegaRealTwo * D Y W := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact p (diff X Y)).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [omegaHaarCompletion_difference_pinned]
  have ht := omegaRealEnergyOn_difference_triangle (pin X).potential
    (pin Y).potential (pin W).potential F
  rw [← omegaHaarCompletion_difference_pinned p X W,← omegaHaarCompletion_difference_pinned p Y W] at ht
  exact TreeR.le_trans ht (TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      ((omegaHaarCompletion_energy_exact p (diff X W)).1 _ ⟨F,hF,rfl⟩))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg
      ((omegaHaarCompletion_energy_exact p (diff Y W)).1 _ ⟨F,hF,rfl⟩)))

theorem uniform (x : H) (a : TreeN) :
    ∃ k, ∀ U, Still p k U → D x (U x) ≤ ofQ (eps (K := QStar) a) := by
  obtain ⟨k,hk⟩ := p3dot_out_energy_modulus p x (s (s a))
  have hb : D x (P (p3dotOut k) x) ≤ ofQ (eps (K := QStar) (s (s a))) :=
    hk k (TreeN.le_refl k)
  refine ⟨k,?_⟩
  intro U h
  have hd := distance p k U h x (P (p3dotOut k) x)
  rw [h.fixed] at hd
  apply TreeR.le_trans (triangle p x (U x) (P (p3dotOut k) x))
  rw [hd,← omegaRealFourEps_shift a]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)



inductive Late (p : OmegaNode TreeN.zero) (j : TreeN) : (OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) → Prop where
  | empty : Late p j (fun x => x)
  | turn (n m : TreeN) (h : TreeN.PathLE j n) (g : TreeN.PathLE n m) : Late p j (out p n m)
  | join (U V : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) (h : Late p j U) (g : Late p j V) : Late p j (fun x => U (V x))

theorem earlier (k j : TreeN) (hkj : TreeN.PathLT k j) (U : H → H) (h : Late p j U) :
    Still p k U := by
  induction h with
  | empty => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | turn n m hn hm => exact ⟨out_fixed p k n m (TreeN.lt_of_lt_of_le hkj hn) hm,out_pair p n m⟩
  | join U V _ _ h g => exact comp p k U V h g

theorem all_late (x : H) (a : TreeN) :
    ∃ j, ∀ n, TreeN.PathLE j n → ∀ U, Late p n U →
      D x (U x) ≤ ofQ (eps (K := QStar) a) := by
  obtain ⟨k,hk⟩ := uniform p x a
  exact ⟨s k,fun n hn U h => hk U (earlier p k n (TreeN.lt_of_succ_le hn) U h)⟩

theorem strong (U : TreeN → H → H) (h : ∀ j, Late p j (U j)) (x : H) :
    OmegaHaarCompletionConverges p (fun j => U j x) x := by
  apply (r73_haarConverges_iff_sqDist p _ _).mpr
  intro a
  obtain ⟨j,hj⟩ := all_late p x a
  exact ⟨j,fun n hn => hj n hn _ (h n)⟩

local notation "E" => omegaHaarCompletion_energy p
local notation "o" => TreeN.zero
local notation "A" => p3dotOut

def History (X : TreeN → H) : Prop :=
  ∀ j, ∃ U, Late p j U ∧ X (s j) = U (X j)

theorem late_pair (j : TreeN) (U : H → H) (h : Late p j U) (x y : H) :
    B (U x) (U y) = B x y := by
  induction h generalizing x y with
  | empty => rfl
  | turn n m _ _ => exact out_pair p n m x y
  | join _ _ _ _ h g => rw [h,g]

variable (X : TreeN → OmegaHaarNamedEnergyCompletion p) (hx : History p X)
include hx

theorem budget (j : TreeN) : E (X j) = E (X o) := by
  induction j with
  | nil => rfl
  | cons c j h =>
    cases c
    obtain ⟨U,hu,he⟩ := hx j
    change E (X (s j)) = _
    rw [he,← omegaHaarCompletion_pair_self,late_pair p j U hu,
      omegaHaarCompletion_pair_self,h]

theorem record (k n : TreeN) (h : TreeN.PathLE (s k) n) :
    P (A k) (X n) = P (A k) (X (s k)) := by
  obtain ⟨r,rfl⟩ := TreeN.exists_of_le h
  clear h
  induction r with
  | nil => rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]
  | cons c r ih =>
    cases c
    let j := s k + r
    obtain ⟨U,hu,he⟩ := hx j
    have hkj : TreeN.PathLT k j := TreeN.lt_of_succ_le (TreeN.le_add _ _)
    change P (A k) (X (s k + s r)) = _
    rw [TreeN.add_succ]
    change P (A k) (X (s j)) = _
    rw [he,old_read p k _ (earlier p k j hkj U hu)]
    exact ih

theorem necessary (y : H) (hy : OmegaHaarCompletionConverges p X y) :
    E y = E (X o) ∧ ∀ k, P (A k) y = P (A k) (X (s k)) := by
  constructor
  · have hc : TreeR.ConvergesTo (fun n => E (X n)) (E y) := by
      induction y using Quotient.ind with
      | _ Y =>
        exact omegaPinnedRealStrong_supData_energy_converges
          (fun n => pin (X n)) (omegaHaarNamedEnergyLimit p Y) hy
          (fun n => E (X n)) (fun n => omegaHaarCompletion_energy_exact p (X n))
          (omegaPrimitiveTruncation_supData p _ (omegaHaarNamedEnergyLimit_truncation p Y))
    apply TreeR.limit_unique hc
    intro k
    refine ⟨o,?_⟩
    intro n _
    dsimp only
    rw [budget p X hx n]
    have h := TreeR.add_le_add (TreeR.le_refl (E (X o)))
      (TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps (K := QStar) k))
    rw [add_zero] at h
    exact ⟨h,h⟩
  · intro k
    apply r77C_eq_of_sqDist_small
    intro a
    obtain ⟨b,hb⟩ := (r73_haarConverges_iff_sqDist p _ _).mp hy a
    let n := TreeN.maxN (s k) b
    rw [← record p X hx k n (TreeN.le_maxN_left _ _)]
    exact TreeR.le_trans (r73_sqDist_reminimize_le p _ _ _) (hb n (TreeN.le_maxN_right _ _))

theorem limit_iff (y : H) : OmegaHaarCompletionConverges p X y ↔
    E y = E (X o) ∧ ∀ k, P (A k) y = P (A k) (X (s k)) := by
  constructor
  · exact necessary p X hx y
  · rintro ⟨he,hp⟩
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro a
    obtain ⟨k,hk⟩ := p3dot_out_energy_modulus p y (s (s a))
    refine ⟨s k,?_⟩
    intro n hn
    have ht := (hp k).trans (record p X hx k n hn).symm
    have hu := he.trans (budget p X hx n).symm
    rw [omegaHaarCompletion_reminimize_pythagoras p (A k) y,
      omegaHaarCompletion_reminimize_pythagoras p (A k) (X n),ht] at hu
    have hd : D y (P (A k) y) = D (X n) (P (A k) (X n)) := CRing.add_left_cancel hu
    have hb : D y (P (A k) y) ≤ ofQ (eps (K := QStar) (s (s a))) := hk k (TreeN.le_refl k)
    apply TreeR.le_trans (triangle p y (X n) (P (A k) y))
    have hg : D (X n) (P (A k) y) = D y (P (A k) y) :=
      (congrArg (D (X n)) ht).trans hd.symm
    rw [hg,← omegaRealFourEps_shift a]
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb)

end LocalStar.Rootless.LateWords
