import WordBoundDraft
import MaskLimitDraft

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SwitchBudget
open Energy FTree Ground OtherRoot SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "Z" => omegaHaarCompletion_zero
local notation "F" => TreeR QStar
local notation "L" => TreeN.PathLE
local notation "t" => omegaRealTwo

variable (p : N) {J : Type} (W : J → H p → H p)

def Preserves : Prop := ∀ j x y, B p (W j x) (W j y) = B p x y

theorem native (u : J → N) (a b : J → TreeN) :
    Preserves p (fun j => move p (u j) (a j) (b j)) :=
  fun j => move_pair p (u j) (a j) (b j)

def displacement (j : J) (x : H p) := D p (W j x) x

theorem own (h : Preserves p W) (j : J) (x : H p) :
    displacement p W j (W j x) = displacement p W j x :=
  iso p _ (h j) (W j x) x

theorem common_output (j k : J) (x z : H p)
    (hj : W j x = z) (hk : W k x = z) :
    displacement p W j x = displacement p W k x := by
  rw [displacement,displacement,hj,hk]

theorem compromise (j k : J) (x z : H p) :
    D p (W j x) (W k x) ≤ t * D p (W j x) z + t * D p (W k x) z := by
  rw [sq_symm p (W k x) z]
  exact p3j_sqdist_triangle_bound p _ _ _

theorem zero_distance (x : H p) : D p x (Z p) = E p x := by
  have he : omegaHaarCompletion_difference p x (Z p) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
      neg_zero,add_zero]
  rw [r73HaarSqDist,he]

theorem ceiling (h : Preserves p W) (j : J) (x : H p) :
    displacement p W j x ≤ t * E p x + t * E p x := by
  have hu := p3j_sqdist_triangle_bound p (W j x) (Z p) x
  rw [sq_symm p (Z p) x,zero_distance,zero_distance,
    ← omegaHaarCompletion_pair_self p (W j x),h,omegaHaarCompletion_pair_self] at hu
  exact hu

variable (X : TreeN → H p) (a : TreeN → J)

def Executes : Prop := ∀ n, X (s n) = W (a n) (X n)

def Maximal : Prop := ∀ n j,
  displacement p W j (X n) ≤ displacement p W (a n) (X n)

def selected (n : TreeN) := displacement p W (a n) (X n)

def margin (n : TreeN) :=
  selected p W X a (s n) + -displacement p W (a n) (X (s n))

def total : TreeN → F
  | [] => 𝟘
  | _ :: n => total n + margin p W X a n

variable (h : Preserves p W) (hx : Executes p W X a) (ha : Maximal p W X a)

include h hx in
theorem unchanged (n : TreeN) :
    displacement p W (a n) (X (s n)) = selected p W X a n := by
  rw [hx,own p W h]
  rfl

include h hx in
theorem conserved (n : TreeN) : E p (X n) = E p (X o) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change E p (X (s n)) = _
    rw [hx,← omegaHaarCompletion_pair_self,h,omegaHaarCompletion_pair_self,ih]

include h hx in
theorem bounded (n : TreeN) :
    selected p W X a n ≤ t * E p (X o) + t * E p (X o) := by
  have hu := ceiling p W h (a n) (X n)
  rw [conserved p W X a h hx n] at hu
  exact hu

include h hx in
theorem balance (n : TreeN) :
    selected p W X a o + total p W X a n = selected p W X a n := by
  induction n with
  | nil => exact add_zero _
  | cons c n ih =>
    cases c
    change _ + (total p W X a n + margin p W X a n) = selected p W X a (s n)
    rw [← add_assoc,ih,margin,unchanged p W X a h hx,add_comm _ (-selected p W X a n),
      ← add_assoc,add_neg_cancel,zero_add]

include ha in
theorem nonnegative (n : TreeN) : 𝟘 ≤ margin p W X a n := by
  have hu := TreeR.add_le_add_right (-displacement p W (a n) (X (s n))) (ha (s n) (a n))
  rw [add_neg_cancel] at hu
  exact hu

include h hx ha in
theorem monotone (i j : TreeN) (hij : L i j) :
    selected p W X a i ≤ selected p W X a j := by
  obtain ⟨k,rfl⟩ := (TreeN.le_iff_exists_add i j).1 hij
  clear hij
  induction k with
  | nil =>
    change _ ≤ selected p W X a (i + o)
    rw [TreeN.add_zero]
    exact TreeR.le_refl _
  | cons c k ih =>
    cases c
    change _ ≤ selected p W X a (i + s k)
    rw [TreeN.add_succ]
    apply TreeR.le_trans ih
    rw [← unchanged p W X a h hx (i+k)]
    exact ha _ _

include h hx ha in
theorem return_tie (i j k : TreeN) (hij : L i j) (hjk : L (s j) k) (hr : X k = X i) :
    selected p W X a (s j) = displacement p W (a j) (X (s j)) := by
  apply TreeR.le_antisymm _ (ha _ _)
  rw [unchanged p W X a h hx]
  have hu : selected p W X a k ≤ selected p W X a i := by
    unfold selected
    rw [hr]
    exact ha _ _
  exact TreeR.le_trans (monotone p W X a h hx ha _ _ hjk)
    (TreeR.le_trans hu (monotone p W X a h hx ha _ _ hij))

include h hx ha in
theorem no_return (i j k : TreeN) (hij : L i j) (hjk : L (s j) k)
    (hg : displacement p W (a j) (X (s j)) < selected p W X a (s j)) :
    X k ≠ X i := by
  intro hr
  rw [return_tie p W X a h hx ha i j k hij hjk hr] at hg
  exact TreeR.lt_irrefl _ hg

def Often (δ : F) : Prop := ∀ n, ∃ k, L n k ∧ δ ≤ margin p W X a k

include h hx ha in
theorem accumulate (δ : F) (ho : Often p W X a δ) (m : TreeN) :
    ∃ n, selected p W X a o + δ * natR m ≤ selected p W X a n := by
  induction m with
  | nil =>
    refine ⟨o,?_⟩
    change _ + δ * natR o ≤ _
    rw [natR_zero,mul_zero,add_zero]
    exact TreeR.le_refl _
  | cons c m ih =>
    cases c
    obtain ⟨n,hn⟩ := ih
    obtain ⟨k,hk,hg⟩ := ho n
    refine ⟨s k,?_⟩
    have hu := TreeR.add_le_add (TreeR.le_trans hn (monotone p W X a h hx ha n k hk)) hg
    rw [margin,unchanged p W X a h hx,add_comm _ (-selected p W X a k),
      ← add_assoc (selected p W X a k),add_neg_cancel,zero_add] at hu
    change _ + δ * natR (s m) ≤ _
    rw [← TreeN.add_one,natR_add,natR_one,left_distrib,mul_one,← add_assoc]
    exact hu

theorem finite_scale (δ b : F) (hd : 𝟘 < δ) : ∃ m, b < δ * natR m := by
  obtain ⟨c,hc,k,l,hkl⟩ := (TreeR.pos_iff δ).1 hd
  let w : TreeR.RPosW δ := ⟨c,hc,⟨k,l,hkl⟩⟩
  obtain ⟨m,hm⟩ := TreeR.archimedean (TreeR.rinvPos δ w * b)
  have hu := TreeR.mul_lt_mul_of_pos_left hd hm
  rw [← mul_assoc,TreeR.mul_rinvPos,one_mul] at hu
  exact ⟨m,hu⟩

include h hx ha in
theorem no_persistent_margin (δ : F) (hd : 𝟘 < δ) : ¬ Often p W X a δ := by
  intro ho
  obtain ⟨m,hm⟩ := finite_scale δ (t * E p (X o) + t * E p (X o)) hd
  obtain ⟨n,hn⟩ := accumulate p W X a h hx ha δ ho m
  have he : 𝟘 ≤ selected p W X a o := omegaHaarCompletion_energy_nonneg p _
  have hu := TreeR.add_le_add_right (δ * natR m) he
  rw [zero_add] at hu
  exact TreeR.not_lt_of_le (TreeR.le_trans hu
    (TreeR.le_trans hn (bounded p W X a h hx n))) hm

include hx in
theorem observed (n : TreeN) :
    D p (X (s n)) (X n) = selected p W X a n := by
  rw [hx]
  rfl

include h hx in
theorem no_contraction_step (n : TreeN)
    (hg : displacement p W (a n) (X (s n)) < selected p W X a (s n)) :
    ¬ ∃ U : H p → H p, (∀ x y, D p (U x) (U y) ≤ D p x y) ∧
      U (X n) = X (s n) ∧ U (X (s n)) = X (s (s n)) := by
  rintro ⟨U,hu,h₀,h₁⟩
  have he := hu (X (s n)) (X n)
  rw [h₁,h₀,observed p W X a hx,observed p W X a hx] at he
  rw [unchanged p W X a h hx] at hg
  exact TreeR.not_lt_of_le he hg

include h hx ha in
theorem convergence_forces_zero (z : H p) (hz : OmegaHaarCompletionConverges p X z)
    (i : TreeN) : selected p W X a i = 𝟘 := by
  apply TreeR.le_antisymm _ (omegaHaarCompletion_energy_nonneg p _)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  rw [zero_add]
  obtain ⟨n,hn⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hz (s (s k))
  let m := TreeN.maxN n i
  have hm : L n m := TreeN.le_maxN_left _ _
  have hi : L i m := TreeN.le_maxN_right _ _
  apply TreeR.le_trans (monotone p W X a h hx ha i m hi)
  rw [← observed p W X a hx]
  apply MaskLimit.close p _ _ z k
  · rw [sq_symm]
    exact hn _ (TreeN.le_trans hm (TreeN.le_succ m))
  · rw [sq_symm]
    exact hn m hm

include h hx ha in
theorem convergence_iff :
    (∃ z, OmegaHaarCompletionConverges p X z) ↔ ∀ j, W j (X o) = X o := by
  constructor
  · rintro ⟨z,hz⟩ j
    apply r77C_eq_of_sqDist_small
    intro k
    apply TreeR.le_trans (ha o j)
    change selected p W X a o ≤ _
    rw [convergence_forces_zero p W X a h hx ha z hz]
    exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)
  · intro hm
    have hc (n : TreeN) : X n = X o := by
      induction n with
      | nil => rfl
      | cons c n ih =>
        cases c
        change X (s n) = _
        rw [hx,ih,hm]
    refine ⟨X o,(r73_haarConverges_iff_sqDist _ _ _).mpr ?_⟩
    intro k
    refine ⟨o,?_⟩
    intro n _
    rw [hc n,r73HaarSqDist,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]
    exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)

end LocalStar.Rootless.SwitchBudget
