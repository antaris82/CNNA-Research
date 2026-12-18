import NativeResidualAccessDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition CNNA.PaperFResidualAccess
namespace CNNA.PaperFReturnWitness

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy

abbrev Step (k : TreeN) := (Ch k) × TreeN

def finish (k : TreeN) (A : Coeff) : List (Step k) → Coeff
  | [] => A
  | (i,n)::w => finish k (damp k i A (s n)) w

def onlyAt (k : TreeN) (j : Ch k) (A : Coeff) : List (Step k) → Prop
  | [] => True
  | (i,n)::w => (i ≠ j → lost k i A (s n) = 𝟘) ∧ onlyAt k j (damp k i A (s n)) w

def visits (k : TreeN) (j : Ch k) : List (Step k) → Prop
  | [] => False
  | (i,_)::w => i = j ∨ visits k j w

theorem finish_balanced (k : TreeN) (A : Coeff) (hA : balanced k A) (w : List (Step k)) :
    balanced k (finish k A w) := by
  induction w generalizing A with
  | nil => exact hA
  | cons c w ih =>
    exact ih _ (damp_balanced k c.1 _ hA (s c.2))

theorem compress (k : TreeN) (j : Ch k) (A : Coeff) (w : List (Step k))
    (h : onlyAt k j A w) :
    ∃ n : TreeN, finish k A w = damp k j A n ∧
      (visits k j w → ∃ m : TreeN, n = s m) := by
  induction w generalizing A with
  | nil => exact ⟨o,(damp_initial k j A).symm,fun h => False.elim h⟩
  | cons c w ih =>
    obtain ⟨i,t⟩ := c
    rw [onlyAt] at h
    obtain ⟨n,he,hn⟩ := ih _ h.2
    rw [finish,he]
    by_cases hij : i = j
    · subst i
      rw [damp_add,TreeN.add_succ]
      exact ⟨s (n+t),rfl,fun _ => ⟨n+t,rfl⟩⟩
    · have hz := (loss_zero_iff k i A t).mp (h.1 hij)
      rw [silent_step k i A _ hz]
      refine ⟨n,rfl,fun hv => hn ?_⟩
      exact Or.resolve_left hv hij

theorem constant_residual (k : TreeN) (j : Ch k) (A : Coeff) (w : List (Step k))
    (h : onlyAt k j A w) :
    remove k j (finish k A w) = remove k j A := by
  obtain ⟨n,he,_⟩ := compress k j A w h
  rw [he,damp_residual]

theorem survives (k : TreeN) (j : Ch k) (A : Coeff) (w : List (Step k))
    (h : onlyAt k j A w) (hj : A j.idx ≠ 𝟘) :
    finish k A w j.idx ≠ 𝟘 := by
  obtain ⟨n,he,_⟩ := compress k j A w h
  rw [he,damp_selected]
  exact TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (decay_interval k n).1) hj

theorem return_after_dark (p : N) (k : TreeN) (j i : Ch k) (hi : i ≠ j)
    (A : Coeff) (w : List (Step k)) (n : TreeN)
    (hz : A i.idx = 𝟘) (hj : A j.idx ≠ 𝟘) (h : onlyAt k j A w) (hv : visits k j w) :
    𝟘 < E p (radiation p k i (finish k A w) (s n)) := by
  obtain ⟨m,he,hn⟩ := compress k j A w h
  obtain ⟨t,ht⟩ := hn hv
  have hh : finish k A w i.idx ≠ 𝟘 := by
    rw [he,ht,damp_neighbor k j i hi,hz,zero_add]
    exact TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (coupling_interval k t).1) hj
  rw [outlet_loss,← ofQ_zero]
  exact ofQ_lt_ofQ (lost_positive k i _ hh n)

theorem no_exclusive_bracket (k : TreeN) (j i : Ch k) (hi : i ≠ j)
    (A : Coeff) (w tail : List (Step k)) (m n : TreeN)
    (hj : A j.idx ≠ 𝟘) (hv : visits k j w) :
    ¬ onlyAt k j A ((i,m)::(w ++ (i,n)::tail)) := by
  intro h
  rw [onlyAt] at h
  have hz := (loss_zero_iff k i A m).mp (h.1 hi)
  have he := h.2
  rw [silent_step k i A _ hz] at he
  have split (B : Coeff) (xs ys : List (Step k)) (hh : onlyAt k j B (xs ++ ys)) :
      onlyAt k j B xs ∧ onlyAt k j (finish k B xs) ys := by
    induction xs generalizing B with
    | nil => exact ⟨True.intro,hh⟩
    | cons c xs ih =>
      obtain ⟨r,t⟩ := c
      rw [List.cons_append,onlyAt] at hh
      obtain ⟨hu,hy⟩ := ih _ hh.2
      exact ⟨⟨hh.1,hu⟩,hy⟩
  obtain ⟨hw,hf⟩ := split _ _ _ he
  rw [onlyAt] at hf
  obtain ⟨r,hu,hr⟩ := compress k j A w hw
  obtain ⟨t,ht⟩ := hr hv
  have h0 := (loss_zero_iff k i _ n).mp (hf.1 hi)
  rw [hu,ht,damp_neighbor k j i hi,hz,zero_add] at h0
  exact TField.mul_ne_zero' (LocalStar.ne_zero_of_pos (coupling_interval k t).1) hj h0

end CNNA.PaperFReturnWitness
