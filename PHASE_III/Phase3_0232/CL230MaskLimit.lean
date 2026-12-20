import Phase3_0231.CL229SignMask
import Phase3_0229.CL227EdgeLift

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.MaskLimit
open SignMask

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "J" => OmegaOrientedEdge TreeN.zero
local notation "U" => r163EdgeUnit
local notation "G" => omegaHaarCompletion_neg
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r73HaarSqDist
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "L" => TreeN.PathLE
local notation "epsR" k => ofQ (eps (K := QStar) k)

def Strong (p : N) (A : TreeN → H p → H p) (V : H p → H p) :=
  ∀ x, OmegaHaarCompletionConverges p (fun n => A n x) (V x)

def Near (p : N) (A C : TreeN → H p → H p) :=
  ∀ x k, ∃ j, ∀ n, L j n → D p (A n x) (C n x) ≤ epsR k

def Matches (f : TreeN → N → Bool) (g : N → Bool) :=
  ∀ u, ∃ j, ∀ n, L j n → f n u = g u

def Signs (p : N) (f : TreeN → N → Bool) (n : TreeN) := flip p (f n)

theorem close (p : N) (x y w : H p) (k : TreeN)
    (hx : D p x w ≤ epsR (s (s k))) (hy : D p y w ≤ epsR (s (s k))) :
    D p x y ≤ epsR k := by
  apply TreeR.le_trans (p3cl_sqDist_triangle p x y w)
  rw [← omegaRealFourEps_shift k]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hx)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hy)

theorem approx (p : N) (A C : TreeN → H p → H p)
    (ha : ∀ i x y, B p (A i x) (A i y) = B p x y)
    (hc : ∀ i x y, B p (C i x) (C i y) = B p x y)
    (he : ∀ (e : J) k, ∃ j, ∀ n, L j n → D p (A n (U p e)) (C n (U p e)) ≤ epsR k) :
    Near p A C :=
  EdgeLift.from_edges p L A C (fun _ _ _ h g => TreeN.le_trans h g) ha hc he

theorem symmetry (p : N) (A C : TreeN → H p → H p) (h : Near p A C) : Near p C A := by
  intro x k
  obtain ⟨j,hj⟩ := h x k
  refine ⟨j,?_⟩
  intro n hn
  rw [sq_symm]
  exact hj n hn

theorem transfer (p : N) (A C : TreeN → H p → H p) (V : H p → H p)
    (h : Near p A C) (ha : Strong p A V) : Strong p C V := by
  intro x
  apply (r73_haarConverges_iff_sqDist _ _ _).mpr
  intro k
  obtain ⟨j,hj⟩ := h x (s (s k))
  obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (ha x) (s (s k))
  refine ⟨TreeN.maxN j l,?_⟩
  intro n hn
  apply close p _ _ (A n x) k (hl n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn))
  rw [sq_symm]
  exact hj n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)

theorem unique (p : N) (A : TreeN → H p → H p) (V W : H p → H p)
    (h : Strong p A V) (g : Strong p A W) : V = W := by
  funext x
  apply r77C_eq_of_sqDist_small
  intro k
  obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h x) (s (s k))
  obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (g x) (s (s k))
  exact close p _ _ (A (TreeN.maxN j l) x) k (hj _ (TreeN.le_maxN_left _ _))
    (hl _ (TreeN.le_maxN_right _ _))

theorem square_limit (p : N) (f : TreeN → N → Bool) (V : H p → H p)
    (h : Strong p (Signs p f) V) (x : H p) : V (V x) = x := by
  apply r77C_eq_of_sqDist_small
  intro k
  obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h (V x)) (s (s k))
  obtain ⟨l,hl⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h x) (s (s k))
  let n := TreeN.maxN j l
  apply close p _ _ (flip p (f n) (V x)) k (hj n (TreeN.le_maxN_left _ _))
  rw [sq_symm,← iso p (flip p (f n)) (SignMask.pair p (f n)),SignMask.square]
  exact hl n (TreeN.le_maxN_right _ _)

private theorem four_large : ¬ ((𝟙 : F) + 𝟙) + (𝟙 + 𝟙) ≤ 𝟙 := by
  intro h
  have hp := TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))
  have hs := TreeR.add_le_add (TreeR.le_refl (𝟙 : F)) hp
  rw [add_zero] at hs
  have hz := TreeR.add_le_add hp hp
  rw [zero_add] at hz
  have hh := TreeR.add_le_add (TreeR.le_refl ((𝟙 : F) + 𝟙)) hz
  rw [add_zero] at hh
  have he := TreeR.le_antisymm (TreeR.le_trans hh h) hs
  have bad : (𝟙 : F) = 𝟘 := CRing.add_left_cancel (he.trans (add_zero _).symm)
  have hv := TreeR.zero_lt_one (K := QStar)
  rw [bad] at hv
  exact TreeR.lt_irrefl _ hv

theorem distinguish (p : N) (f g : N → Bool) (a : N)
    (h : D p (flip p f (U p (a,o))) (flip p g (U p (a,o))) ≤ epsR o) : f a = g a := by
  rw [edge,edge,eps_zero,ofQ_one] at h
  change D p (if f a then _ else _) (if g a then _ else _) ≤ _ at h
  cases hf : f a <;> cases hg : g a
  · rfl
  · rw [hf,hg] at h
    apply False.elim
    apply four_large
    rw [← unit_gap p (a,o)]
    exact h
  · rw [hf,hg,sq_symm] at h
    apply False.elim
    apply four_large
    rw [← unit_gap p (a,o)]
    exact h
  · rfl

theorem stable (p : N) (f : TreeN → N → Bool) (V : H p → H p)
    (h : Strong p (Signs p f) V) (a : N) :
    ∃ j, ∀ n m, L j n → L j m → f n a = f m a := by
  obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h (U p (a,o))) (s (s o))
  refine ⟨j,?_⟩
  intro n m hn hm
  exact distinguish p _ _ a (close p _ _ (V (U p (a,o))) o
    (by rw [sq_symm]; exact hj n hn) (by rw [sq_symm]; exact hj m hm))

theorem exact (p : N) (f : TreeN → N → Bool) (g : N → Bool) :
    Strong p (Signs p f) (flip p g) ↔ Matches f g := by
  constructor
  · intro h a
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp (h (U p (a,o))) o
    exact ⟨j,fun n hn => (distinguish p g (f n) a (hj n hn)).symm⟩
  · intro h
    have hc : Near p (fun _ => flip p g) (Signs p f) := by
      apply approx p _ _ (fun _ => SignMask.pair p g) (fun n => SignMask.pair p (f n))
      intro e k
      obtain ⟨j,hj⟩ := h e.1
      refine ⟨j,?_⟩
      intro n hn
      rw [edge,edge,hj n hn,← r86C_haarDist_square,(r86C_haarDist_zero_iff p _ _).mpr rfl,zero_mul]
      exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps _)
    intro x
    exact (r73_haarConverges_iff_sqDist p _ _).mpr (hc x)

theorem criterion (p : N) (A : TreeN → H p → H p) (f : TreeN → N → Bool)
    (h : Near p A (Signs p f)) (g : N → Bool) :
    Strong p A (flip p g) ↔ Matches f g :=
  Iff.trans ⟨transfer p _ _ _ h,transfer p _ _ _ (symmetry p _ _ h)⟩ (exact p f g)

def Attained (p : N) (V : H p → H p) : Prop :=
  ∃ (A : TreeN → H p → H p) (f : TreeN → N → Bool), Near p A (Signs p f) ∧ Strong p A V

theorem involutive (p : N) (V : H p → H p) (h : Attained p V) (x : H p) : V (V x) = x := by
  obtain ⟨A,f,g,c⟩ := h
  exact square_limit p f V (transfer p A _ V g c) x

theorem half (p : N) (T V : H p → H p) (h : Attained p V) (ht : ∀ x, T x = V (V x)) :
    T = fun x => x := by
  funext x
  exact (ht x).trans (involutive p V h x)

end LocalStar.Rootless.MaskLimit
