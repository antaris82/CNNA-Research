import Phase3_0232.CL230MaskLimit

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.MaskDisagreementEnergy

open SignMask MaskLimit Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => r73HaarSqDist
local notation "V" => omegaHaarCompletion_difference
local notation "U" => r163EdgeUnit
local notation "S" => omegaHaarCompletion_scale
local notation "t" => omegaRealTwo
def tol (k : TreeN) : F := ofQ (eps (K := QStar) k)

def marked (p : N) (f : N → Bool) (x : H p) :=
  p3cmEdgeMask p (fun e => f e.fst) x

def disagree (p : N) (f g : N → Bool) (x : H p) :=
  marked p (fun a => xor (f a) (g a)) x

theorem flip_difference (p : N) (f : N → Bool) (x : H p) :
    V p x (flip p f x) = S p t (marked p f x) := by
  apply r164EdgeCoord_ext p
  intro e
  have hd : r164EdgeCoord p (V p x (flip p f x)) e =
    r164EdgeCoord p x e + -r164EdgeCoord p (flip p f x) e := by
    change B p (V p x (flip p f x)) (U p e) = _
    rw [omegaHaarCompletion_pair_difference_left]
    rfl
  have hs : r164EdgeCoord p (S p t (marked p f x)) e = t*r164EdgeCoord p (marked p f x) e := by
    change B p (S p t (marked p f x)) (U p e) = _
    rw [omegaHaarCompletion_pair_scale_left]
    rfl
  rw [hd,hs,coord,marked,p3cm_edge_mask_coord]
  cases f e.fst with
  | false =>
      change r164EdgeCoord p x e + -r164EdgeCoord p x e = t*(𝟘 : F)
      rw [add_neg_cancel,mul_zero]
  | true =>
      change r164EdgeCoord p x e + -(-r164EdgeCoord p x e) = t*r164EdgeCoord p x e
      rw [neg_neg,omegaRealTwo_mul_eq_add]

theorem exact_error (p : N) (f g : N → Bool) (x : H p) :
    D p (flip p f x) (flip p g x) = (t*t)*E p (disagree p f g x) := by
  rw [← iso p (flip p f) (SignMask.pair p f),square,combine]
  unfold r73HaarSqDist disagree
  rw [flip_difference,omegaHaarCompletion_energy_scale]

private theorem four_pos : (𝟘 : F) < t*t := by
  have h : (𝟘 : F) < t := by
    have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hh
    exact TreeR.lt_trans TreeR.zero_lt_one hh
  exact TreeR.mul_pos h h

theorem budget_iff (p : N) (f g : N → Bool) (x : H p) (e : F) :
    D p (flip p f x) (flip p g x) ≤ (t*t)*e ↔ E p (disagree p f g x) ≤ e := by
  rw [exact_error]
  constructor
  · intro h
    apply TreeR.le_of_not_lt
    intro hlt
    exact TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left four_pos hlt)
  · exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt four_pos)

private theorem fine (k : TreeN) : (t*t)*tol (s (s k)) = tol k := by
  rw [mul_assoc,omegaRealTwo_mul_eq_add (t*tol (s (s k)))]
  exact omegaRealFourEps_shift k

theorem strong_iff_energy (p : N) (f : TreeN → N → Bool) (g : N → Bool) :
    Strong p (Signs p f) (flip p g) ↔
      ∀ x : H p, ∀ k, ∃ j, ∀ n, TreeN.PathLE j n → E p (disagree p g (f n) x) ≤ tol k := by
  constructor
  · intro h x k
    obtain ⟨j,hj⟩ := (r73_haarConverges_iff_sqDist p _ _).mp (h x) k
    refine ⟨j,fun n hn => ?_⟩
    apply (budget_iff p g (f n) x (tol k)).mp
    have hh := hj n hn
    change D p (flip p g x) (flip p (f n) x) ≤ tol k at hh
    have hf : tol k ≤ (t*t) * tol k := by
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt four_pos)
        (TreeR.ofQ_le_ofQ (TOField.le_trans (TOField.eps_succ_le (K := QStar) (s k)) (TOField.eps_succ_le (K := QStar) k)))
      change (t*t)*tol (s (s k)) ≤ (t*t)*tol k at hh
      rw [fine] at hh
      exact hh
    exact TreeR.le_trans hh hf
  · intro h x
    apply (r73_haarConverges_iff_sqDist p _ _).mpr
    intro k
    obtain ⟨j,hj⟩ := h x (s (s k))
    refine ⟨j,fun n hn => ?_⟩
    have hh := (budget_iff p g (f n) x (tol (s (s k)))).mpr (hj n hn)
    rw [fine] at hh
    exact hh

end LocalStar.Rootless.MaskDisagreementEnergy
