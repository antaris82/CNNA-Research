import Phase3_0270.PortWindows
import Phase3_0270.TailCounts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperELimit.PortWindows
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cn" => (natCast : TreeN → QStar)

private theorem ordered_bins {m n : TreeN} {r t y : F}
    (h : ffDRPExactRealDrainSpec y m r) (g : ffDRPExactRealDrainSpec y n t) :
    TreeN.PathLE m n := by
  rcases TreeN.le_or_lt m n with hl|hl
  · exact hl
  have hs := ofQ_le_ofQ (TOField.natCast_le (K := QStar) (TreeN.succ_le_of_lt hl))
  rw [← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one] at hs
  have hm := TreeR.add_le_add_left (ofQ (cn m)) h.2.1
  rw [add_zero] at hm
  have ht := TreeR.add_lt_add_right (ofQ (cn n)) g.2.2
  rw [add_comm t,add_comm 𝟙] at ht
  have he : ofQ (cn m) + r = ofQ (cn n) + t := h.1.trans g.1.symm
  rw [he] at hm
  exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hs hm) ht)

theorem exact_bin_unique {m n : TreeN} {r t y : F}
    (h : ffDRPExactRealDrainSpec y m r) (g : ffDRPExactRealDrainSpec y n t) :
    m = n ∧ r = t := by
  have he := TreeN.le_antisymm (ordered_bins h g) (ordered_bins g h)
  subst n
  exact ⟨rfl,add_left_cancel (h.1.trans g.1.symm)⟩

theorem deep_identification (p : OmegaNode o) (d : Deep p) (H : TreeN) :
    ∃ K, ∀ j, TreeN.PathLE K j → ∀ n, TreeN.PathLE n H → ∀ i,
      ∃ r, ∀ m t, ffDRPExactRealDrainSpec (integrated p d i j (s n)) m t ↔
        m = (run 𝟘 (feed i) (s n)).1 ∧ t = r := by
  obtain ⟨k,hk⟩ := deep_counts p d H
  refine ⟨k,?_⟩
  intro j hj n hn i
  obtain ⟨r,hr⟩ := hk j hj n hn i
  refine ⟨r,?_⟩
  intro m t
  exact ⟨fun h => exact_bin_unique h hr,by rintro ⟨rfl,rfl⟩; exact hr⟩

theorem translated_irrational (m h : TreeN) (i : Bool) (q : QStar) :
    account (s m) i (s h) ≠ ofQ q := by
  have hh (b : Bool) : account (s m) b (s h) = eval (weightPrefix (stream (s m) b) (s h)) := by
    unfold account
    dsimp only
    rw [run_ledger,ofQ_zero,zero_add]
  rw [hh]
  cases i
  · exact window_irrational m h q
  · intro hn
    have hg := joint_prefix (translated_pair (s m)) (s h)
    rw [hn] at hg
    apply window_irrational m h (cn (s h)+ -q)
    rw [ofQ_add,ofQ_neg,← hg,add_assoc,add_neg_cancel,add_zero]

theorem no_merger (m h n : TreeN) (i : Bool) :
    (run 𝟘 (stream (s m) i) (s h+n)).2 ≠ (run 𝟘 (stream (s (s m+h)) i) n).2 := by
  intro he
  let a := run 𝟘 (stream (s m) i) (s h+n)
  let b := run 𝟘 (stream (s (s m+h)) i) n
  have ht := increment (s m) h n i
  have hh : account (s m) i (s h+n) + -account (s (s m+h)) i n =
      account (s m) i (s h) := by
    rw [← ht,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  apply translated_irrational m h i (cn a.1 + -cn b.1)
  rw [← hh,ofQ_add,ofQ_neg]
  change ofQ (cn a.1)+eval a.2 + -(ofQ (cn b.1)+eval b.2) = _
  change a.2 = b.2 at he
  rw [he,add_sub_add_right]

end CNNA.PaperELimit
