import Phase3_0234.CL232ReturnedHistory

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RecurrentVisitBudget
open Frontier MaskLimit OtherRoot SignMask

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "D" => r73HaarSqDist
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => TreeN.PathLE
local notation "epsR" k => ofQ (eps (K := QStar) k)

variable (p : N) (a : TreeN → N) (b m : TreeN → TreeN) (X : TreeN → H p)

def Tracks : Prop :=
    ∀ k, ∃ t, ∀ n, L t n → D p (X (s n)) (pulse p a b m n (X n)) ≤ epsR k

theorem visit_budget (y : H p) (n k : TreeN)
    (h0 : D p y (X (s n)) ≤ epsR (s (s (s (s k)))))
    (ht : D p (X (s n)) (pulse p a b m n (X n)) ≤ epsR (s (s (s (s k)))))
    (h1 : D p (X n) y ≤ epsR (s (s (s (s k)))))
    (hf : D p (pulse p a b m n y) (flip p (row (a n)) y) ≤ epsR (s (s (s (s k))))) :
    D p y (flip p (row (a n)) y) ≤ epsR k := by
    apply close p _ _ (pulse p a b m n (X n)) k
    · exact close p _ _ (X (s n)) _ h0 (by rw [sq_symm]; exact ht)
    · apply close p _ _ (pulse p a b m n y)
      · rw [sq_symm]; exact hf
      · change D p (move p (a n) (b n) (m n) (X n)) (move p (a n) (b n) (m n) y) ≤ _
        rw [SignMask.iso p _ (move_pair p (a n) (b n) (m n))]
        exact h1

theorem eventual_visit_budget (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (ht : Tracks p a b m X) (y : H p) (k : TreeN) :
    ∃ t, ∀ n, L t n →
      (D p (X n) y ≤ epsR (s (s (s (s k))))) →
      (D p (X (s n)) y ≤ epsR (s (s (s (s k))))) →
      D p y (flip p (row (a n)) y) ≤ epsR k := by
    obtain ⟨j,hj⟩ := Frontier.one p a b m hb hm y (s (s (s (s k))))
    obtain ⟨l,hl⟩ := ht (s (s (s (s k))))
    refine ⟨TreeN.maxN j l,?_⟩
    intro n hn h0 h1
    exact visit_budget p a b m X y n k (by rw [sq_symm]; exact h1)
      (hl n (TreeN.le_of_maxN_le_right hn)) h0 (hj n (TreeN.le_of_maxN_le_left hn))

theorem late_exclusion (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (ht : Tracks p a b m X) (y : H p) (u : N)
    (hu : ∀ i, ∃ n, L i n ∧ a n = u) (k : TreeN)
    (hgap : ¬ D p y (flip p (row u) y) ≤ epsR k) (i : TreeN) :
    ∃ n, L i n ∧ a n = u ∧
      ¬ ((D p (X n) y ≤ epsR (s (s (s (s k))))) ∧
          D p (X (s n)) y ≤ epsR (s (s (s (s k))))) := by
    obtain ⟨t,hh⟩ := eventual_visit_budget p a b m X hb hm ht y k
    obtain ⟨n,hn,he⟩ := hu (TreeN.maxN i t)
    refine ⟨n,TreeN.le_of_maxN_le_left hn,he,?_⟩
    rintro ⟨h0,h1⟩
    apply hgap
    rw [← he]
    exact hh n (TreeN.le_of_maxN_le_right hn) h0 h1

theorem recurrent_fixed (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (ht : Tracks p a b m X) (y : H p) (hy : OmegaHaarCompletionConverges p X y)
    (u : N) (hu : ∀ i, ∃ n, L i n ∧ a n = u) :
    y = flip p (row u) y := by
    apply r77C_eq_of_sqDist_small
    intro k
    obtain ⟨t,hh⟩ := eventual_visit_budget p a b m X hb hm ht y k
    obtain ⟨i,hi⟩ := (r73_haarConverges_iff_sqDist _ _ _).mp hy (s (s (s (s k))))
    obtain ⟨n,hn,he⟩ := hu (TreeN.maxN t i)
    have h := TreeN.le_of_maxN_le_right hn
    rw [← he]
    apply hh n (TreeN.le_of_maxN_le_left hn)
    · rw [sq_symm]
      exact hi n h
    · rw [sq_symm]
      exact hi _ (TreeN.le_trans h (TreeN.le_succ n))

theorem zero_limit (hb : Growing b) (hm : ∀ n, L (b n) (m n))
    (ha : Returns a) (ht : Tracks p a b m X)
    (y : H p) (hy : OmegaHaarCompletionConverges p X y) : y = Z p := by
    apply r164EdgeCoord_ext p
    rintro ⟨u,c⟩
    have he := congrArg (fun z => r164EdgeCoord p z (u,c))
      (recurrent_fixed p a b m X hb hm ht y hy u (ha u))
    rw [coord,sign,ite_eq_left (show row u (u,c).1 = true from decide_eq_true rfl)] at he
    let d := r164EdgeCoord p y (u,c)
    have hd : d + d = 𝟘 := by
      conv => lhs; rhs; rw [show d = -d from he]
      exact add_neg_cancel d
    have hz : d = 𝟘 := by
      rw [← one_mul d,← MeanResponse.half_sum,right_distrib,← left_distrib,hd,mul_zero]
    change d = _
    rw [hz]
    exact (omegaHaarCompletion_pair_zero_left p _).symm

end LocalStar.Rootless.RecurrentVisitBudget
