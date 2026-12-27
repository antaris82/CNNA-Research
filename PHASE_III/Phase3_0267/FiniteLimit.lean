import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)
local notation "child" => Child (r248Arity o)

def InBin (m : TreeN) (x : F) (e : Q) : Prop :=
  ofQ (cn m)+ofQ e ≤ x ∧ x+ofQ e < ofQ (cn m+𝟙)

def Safe (i early : Bool) (n k : TreeN) : Prop :=
  ∀ e : Q, e ≤ eps k → InBin (book i early n).1 (eval (input i early n)) e

private theorem left_strict {x y : F} (z : F) (h : x < y) : z+x < z+y := by
  rw [add_comm z x,add_comm z y]
  exact TreeR.add_lt_add_right z h

private theorem gap {x : F} (h : 𝟘 < x) : ∃ k, ofQ (eps k) < x := by
  obtain ⟨q,hq,hx⟩ := TreeR.exists_rat_between h
  rw [← ofQ_zero] at hq
  obtain ⟨k,hk⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hq)
  exact ⟨k,TreeR.lt_trans (ofQ_lt_ofQ hk) hx⟩

theorem single_margin (j : child) (i early : Bool) (n : TreeN) :
    ∃ k, Safe i early n k := by
  let r := eval (book i early n).2
  obtain ⟨hl,hu⟩ := contact_interior j i early n
  obtain ⟨a,ha⟩ := gap hl
  have hd : 𝟘 < 𝟙 + -r := by
    have hh := TreeR.add_lt_add_right (-r) hu
    change r + -r < 𝟙 + -r at hh
    rwa [add_neg_cancel] at hh
  obtain ⟨b,hb⟩ := gap hd
  refine ⟨TreeN.maxN a b,?_⟩
  intro e he
  have he₁ := ofQ_le_ofQ (TOField.le_trans he (eps_le_eps (TreeN.le_maxN_left a b)))
  have he₂ := ofQ_le_ofQ (TOField.le_trans he (eps_le_eps (TreeN.le_maxN_right a b)))
  have hm := TreeR.add_lt_add_right r (TreeR.lt_of_le_of_lt he₂ hb)
  rw [add_assoc,neg_add_cancel,add_zero,add_comm (ofQ e) r] at hm
  unfold InBin
  rw [← ledger,ofQ_add,ofQ_one,add_assoc]
  exact ⟨TreeR.add_le_add_left _ (TreeR.le_of_lt (TreeR.lt_of_le_of_lt he₁ ha)),left_strict _ hm⟩

private theorem pair_max {P : Bool → TreeN → Prop}
    (hm : ∀ i a b, TreeN.PathLE a b → P i a → P i b)
    (h : ∀ i, ∃ a, P i a) : ∃ k, ∀ i, P i k := by
  obtain ⟨a,ha⟩ := h false
  obtain ⟨b,hb⟩ := h true
  refine ⟨TreeN.maxN a b,?_⟩
  intro i
  cases i
  · exact hm _ _ _ (TreeN.le_maxN_left a b) ha
  · exact hm _ _ _ (TreeN.le_maxN_right a b) hb

private theorem window_max {P : TreeN → TreeN → Prop}
    (hm : ∀ i a b, TreeN.PathLE a b → P i a → P i b)
    (h : ∀ i, ∃ a, P i a) (N : TreeN) :
    ∃ k, ∀ i, TreeN.PathLE i N → P i k := by
  induction N with
  | nil =>
    obtain ⟨a,ha⟩ := h o
    refine ⟨a,?_⟩
    intro i hi
    have he := TreeN.le_antisymm hi (TreeN.zero_le i)
    rw [he]
    exact ha
  | cons d n ih =>
    cases d
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h (s n)
    refine ⟨TreeN.maxN a b,?_⟩
    intro i hi
    change TreeN.PathLE i (s n) at hi
    rcases TreeN.eq_or_lt_of_le hi with he|hl
    · rw [he]
      exact hm _ _ _ (TreeN.le_maxN_right a b) hb
    · exact hm _ _ _ (TreeN.le_maxN_left a b) (ha _ (TreeN.le_of_lt_succ hl))

theorem common_precision (P : Bool → Bool → TreeN → TreeN → Prop)
    (hm : ∀ i e n a b, TreeN.PathLE a b → P i e n a → P i e n b)
    (hp : ∀ i e n, ∃ k, P i e n k) (N : TreeN) :
    ∃ k, ∀ n, TreeN.PathLE n N → ∀ i e, P i e n k := by
  apply window_max (P := fun n k => ∀ i e, P i e n k) _ _ N
  · exact fun n a b h g i e => hm i e n a b h (g i e)
  · intro n
    apply pair_max (P := fun i k => ∀ e, P i e n k)
    · exact fun i a b h g e => hm i e n a b h (g e)
    · intro i
      exact pair_max (P := fun e k => P i e n k) (fun e => hm i e n) (fun e => hp i e n)

theorem all_contacts (j : child) (N : TreeN) :
    ∃ k, ∀ n, TreeN.PathLE n N → ∀ i early, Safe i early n k :=
  common_precision Safe (fun _ _ _ _ _ h g e he => g e (TOField.le_trans he (eps_le_eps h)))
    (single_margin j) N

theorem approximate_trains (j : child) (N : TreeN) :
    ∃ k, ∀ n, TreeN.PathLE n N → ∀ i early xs qs e,
      ffDRPRealInputSum xs = eval (input i early n) →
      FFDRPRealApprox xs qs e → e ≤ eps k →
      (ffDRPCountTrain 𝟘 qs).1 = (book i early n).1 := by
  obtain ⟨k,hk⟩ := all_contacts j N
  refine ⟨k,?_⟩
  intro n hn i early xs qs e he hq hd
  obtain ⟨hl,hu⟩ := hk n hn i early e hd
  apply ff_drp_real_count_safe_bin hq 𝟘 (TOField.le_refl _) TOField.zero_lt_one
  · rwa [he,ofQ_zero,zero_add]
  · rwa [he,ofQ_zero,zero_add]

private theorem cancel_tail {a b c : F} (h : a+c ≤ b+c) : a ≤ b := by
  have hh := TreeR.add_le_add_right (-c) h
  rwa [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hh

theorem budget_count (m : TreeN) (x : F) (e : Q) (h : InBin m x e)
    (qs : List Q) (hp : ∀ q ∈ qs, 𝟘 ≤ q) (hc : RClose (ofQ (ffDRPCountInputSum qs)) x e) :
    (ffDRPCountTrain 𝟘 qs).1 = m := by
  let t := ffDRPCountInputSum qs
  have hl : cn m ≤ t := TreeR.le_of_ofQ_le (cancel_tail (TreeR.le_trans h.1 hc.2))
  have hu : t < cn m+𝟙 := TreeR.lt_of_ofQ_lt (TreeR.lt_of_le_of_lt hc.1 h.2)
  obtain ⟨hb,h0,h1⟩ := ff_drp_count_train_balance qs 𝟘 (TOField.le_refl _) TOField.zero_lt_one hp
  rw [zero_add] at hb
  have hv : t+ -cn m < 𝟙 := by
    have hh := TOField.add_lt_add_right (-cn m) hu
    rwa [add_comm (cn m) (𝟙 : Q),add_assoc,add_neg_cancel,add_zero] at hh
  have he : cn m+(t+ -cn m) = t := by
    rw [add_comm t,← add_assoc,add_neg_cancel,zero_add]
  exact (ff_drp_residue_rep_unique _ m _ (t+ -cn m) h0 h1
    (TOField.sub_nonneg_of_le hl) hv (hb.trans he.symm)).1

def Counts (q : Bool → Bool → TreeN → TreeN → List Q) (i early : Bool) (n k : TreeN) :=
  (ffDRPCountTrain 𝟘 (q i early n k)).1

theorem finite_trace_limit (j : child) (N : TreeN)
    (q : Bool → Bool → TreeN → TreeN → List Q)
    (hp : ∀ i e n k, ∀ a ∈ q i e n k, 𝟘 ≤ a)
    (hc : ∀ i e n, ConvergesTo (fun k => ofQ (ffDRPCountInputSum (q i e n k)))
      (eval (input i e n))) :
    ∃ K, ∀ k, TreeN.PathLE K k → ∀ n, TreeN.PathLE n N → ∀ i e,
      Counts q i e n k = (book i e n).1 := by
  obtain ⟨d,hd⟩ := all_contacts j N
  let P := fun i e n K => ∀ k, TreeN.PathLE K k →
    RClose (ofQ (ffDRPCountInputSum (q i e n k))) (eval (input i e n)) (eps d)
  obtain ⟨K,hK⟩ := common_precision P
    (fun _ _ _ _ _ h ht k hk => ht k (TreeN.le_trans h hk)) (fun i e n => hc i e n d) N
  exact ⟨K,fun k hk n hn i e => budget_count _ _ _ (hd n hn i e _ (TOField.le_refl _))
    _ (hp i e n k) (hK n hn i e k hk)⟩

end CNNA.PaperELimit
