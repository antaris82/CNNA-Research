import Phase3_0267.FiniteLimit
import Phase3_0267.BlankLogic

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)
local notation "child" => Child (r248Arity TreeN.zero)

theorem exact_real_margin (m : TreeN) (x y : F) (e : Q)
    (hs : InBin m x e) (hc : RClose y x e) :
    ffDRPExactRealDrainSpec y m (y + -ofQ (cn m)) := by
  have hlo := TreeR.le_trans hs.1 hc.2
  have hl := TreeR.add_le_add_right (-ofQ e) hlo
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hl
  have hu := TreeR.lt_of_le_of_lt hc.1 hs.2
  rw [ofQ_add,ofQ_one] at hu
  have low := TreeR.add_le_add_right (-ofQ (cn m)) hl
  rw [add_neg_cancel] at low
  have up := TreeR.add_lt_add_right (-ofQ (cn m)) hu
  rw [add_right_comm (ofQ (cn m)),add_neg_cancel,zero_add] at up
  refine ⟨?_,low,up⟩
  change ofQ (cn m) + (y + -ofQ (cn m)) = y
  rw [add_comm y,← add_assoc,add_neg_cancel,zero_add]

private theorem before_bin_end {x r : F} {n : TreeN}
    (h : ffDRPExactRealDrainSpec x n r) :
    ofQ (cn n) ≤ x ∧ x < ofQ (cn n) + 𝟙 := by
  obtain ⟨he,hl,hu⟩ := h
  change ofQ (cn n) + r = x at he
  have low := TreeR.add_le_add_left (ofQ (cn n)) hl
  rw [add_zero,he] at low
  have up := TreeR.add_lt_add_right (ofQ (cn n)) hu
  rw [add_comm r,he,add_comm 𝟙] at up
  exact ⟨low,up⟩

private theorem bin_order {x : F} {n m : TreeN}
    (hn : x < ofQ (cn n) + 𝟙) (hm : ofQ (cn m) ≤ x) :
    TreeN.PathLE m n := by
  rcases TreeN.le_or_lt m n with h|h
  · exact h
  · have hp := ofQ_le_ofQ (TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt h))
    rw [← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one] at hp
    exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hp hm) hn)

theorem real_drain_unique (x r t : F) (n m : TreeN)
    (hn : ffDRPExactRealDrainSpec x n r) (hm : ffDRPExactRealDrainSpec x m t) :
    n = m ∧ r = t := by
  have ha := before_bin_end hn
  have hb := before_bin_end hm
  have h := TreeN.le_antisymm (bin_order hb.2 ha.1) (bin_order ha.2 hb.1)
  refine ⟨h,?_⟩
  subst m
  exact CRing.add_left_cancel (hn.1.trans hm.1.symm)

theorem two_error_contacts (j : child) (N : TreeN) :
    ∃ k, ∀ n, TreeN.PathLE n N → ∀ i early (z y : F) (a b : Q),
      a + b ≤ eps k →
      RClose z (eval (input i early n)) a → RClose y z b →
      ffDRPExactRealDrainSpec y (book i early n).1
        (y + -ofQ (cn (book i early n).1)) := by
  obtain ⟨k,hk⟩ := all_contacts j N
  refine ⟨k,?_⟩
  intro n hn i early z y a b hab hz hy
  exact exact_real_margin _ _ _ _ (hk n hn i early (a+b) hab)
    (rclose_trans hy hz |> fun h => by rwa [add_comm b a] at h)

theorem finite_real_trace (j : child) (N : TreeN)
    (q : Bool → Bool → TreeN → TreeN → F)
    (hc : ∀ i e n, ConvergesTo (q i e n) (eval (input i e n))) :
    ∃ K, ∀ k, TreeN.PathLE K k → ∀ n, TreeN.PathLE n N → ∀ i e,
      ffDRPExactRealDrainSpec (q i e n k) (book i e n).1
        (q i e n k + -ofQ (cn (book i e n).1)) := by
  obtain ⟨d,hd⟩ := all_contacts j N
  let P := fun i e n K => ∀ k, TreeN.PathLE K k →
    RClose (q i e n k) (eval (input i e n)) (eps d)
  obtain ⟨K,hK⟩ := common_precision P
    (fun _ _ _ _ _ h ht k hk => ht k (TreeN.le_trans h hk)) (fun i e n => hc i e n d) N
  exact ⟨K,fun k hk n hn i e =>
    exact_real_margin _ _ _ _ (hd n hn i e _ (TOField.le_refl _)) (hK n hn i e k hk)⟩

end CNNA.PaperELimit
