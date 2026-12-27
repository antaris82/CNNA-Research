import Phase3_0270.Carry

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperELimit LocalStar.Rootless.PortBridge
namespace CNNA.IntrinsicCounter

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "cn" => (natCast : TreeN → QStar)
local notation "embed" => (TreeR.natR : TreeN → F)
local notation "Spec" => ffDRPExactRealDrainSpec

def Greatest (y : F) (m : TreeN) : Prop :=
  embed m ≤ y ∧ ∀ k, embed k ≤ y → TreeN.PathLE k m

def gap (z : Quad) (m : TreeN) := qadd z (qconst (-cn m))

theorem gap_eval (z : Quad) (m : TreeN) : eval (gap z m) = eval z + -embed m := by
  rw [gap,eval_add,eval_const,ofQ_neg]
  rfl

def available (z : Quad) (m : TreeN) : Decidable (embed m ≤ eval z) := by
  letI := decideNonneg (gap z m)
  exact decidable_of_iff (𝟘 ≤ eval (gap z m)) (by
    rw [gap_eval,TreeR.le_def,neg_zero,add_zero,TreeR.le_def])

def select (z : Quad) : TreeN → TreeN
  | [] => o
  | _::n =>
    letI := available z (s n)
    if embed (s n) ≤ eval z then s n else select z n

private theorem next_nat (m : TreeN) : embed (s m) = embed m + 𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

private theorem zero_nat : embed o = 𝟘 := rfl

private theorem nat_le {a b : TreeN} (h : TreeN.PathLE a b) : embed a ≤ embed b :=
  ofQ_le_ofQ (TOField.natCast_le h)

private theorem nat_lt {a b : TreeN} (h : TreeN.PathLT a b) : embed a < embed b :=
  ofQ_lt_ofQ (TOField.natCast_lt h)

private theorem strict {z : Quad} {k : TreeN} (h : ¬ embed k ≤ eval z) :
    eval z < embed k := by
  have hn : eval (gap z k) ≠ 𝟘 := by
    intro hz
    rw [gap_eval] at hz
    have he : eval z = embed k := add_right_cancel (hz.trans (add_neg_cancel _).symm)
    exact h (he ▸ TreeR.le_refl _)
  rcases eval_apart_zero _ hn with ha | ha
  · have hh := TreeR.add_lt_add_right (embed k) ha
    rwa [gap_eval,add_assoc,neg_add_cancel,add_zero,zero_add] at hh
  · have hh := TreeR.add_le_add_right (embed k) (TreeR.le_of_lt ha)
    rw [gap_eval,add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    exact False.elim (h hh)

theorem maximal_unique {y : F} {m k : TreeN} (hm : Greatest y m) (hk : Greatest y k) :
    m = k := TreeN.le_antisymm (hk.2 m hm.1) (hm.2 k hk.1)

theorem paid {y r : F} {m : TreeN} (h : Spec y m r) : Greatest y m := by
  have hl := TreeR.add_le_add_left (embed m) h.2.1
  rw [add_zero,h.1] at hl
  refine ⟨hl,?_⟩
  intro k hk
  apply TreeN.le_of_not_lt
  intro ht
  have hu := TreeR.add_lt_add_right (embed m) h.2.2
  rw [add_comm r,h.1,add_comm 𝟙,← next_nat] at hu
  exact TreeR.not_lt_of_le (TreeR.le_trans (nat_le (TreeN.succ_le_of_lt ht)) hk) hu

theorem maximal_iff (z : Quad) (m : TreeN) :
    Greatest (eval z) m ↔ Spec (eval z) m (eval (gap z m)) := by
  refine ⟨?_,paid⟩
  intro hm
  have hl := TreeR.add_le_add_right (-embed m) hm.1
  rw [add_neg_cancel] at hl
  have hu : eval z < embed (s m) :=
    strict (fun h => TreeN.not_lt_of_le (hm.2 (s m) h) (TreeN.lt_succ_self m))
  have hb := TreeR.add_lt_add_right (-embed m) hu
  rw [next_nat,add_comm (embed m) 𝟙,add_assoc,add_neg_cancel,add_zero] at hb
  rw [gap_eval]
  refine ⟨?_,hl,hb⟩
  rw [add_left_comm,add_neg_cancel,add_zero]

theorem selected (z : Quad) (N : TreeN) (hl : 𝟘 ≤ eval z) (hu : eval z < embed (s N)) :
    Greatest (eval z) (select z N) := by
  induction N with
  | nil =>
    change Greatest (eval z) o
    rw [← zero_nat] at hl
    refine ⟨hl,?_⟩
    intro k hk
    exact TreeN.le_of_not_lt (fun h =>
      TreeR.not_lt_of_le (TreeR.le_trans (nat_le (TreeN.succ_le_of_lt h)) hk) hu)
  | cons d n ih =>
    cases d
    letI := available z (s n)
    change Greatest (eval z) (if embed (s n) ≤ eval z then s n else select z n)
    by_cases h : embed (s n) ≤ eval z
    · rw [ite_eq_left h]
      refine ⟨h,?_⟩
      intro k hk
      exact TreeN.le_of_not_lt (fun hg =>
        TreeR.not_lt_of_le (TreeR.le_trans (nat_le (TreeN.succ_le_of_lt hg)) hk) hu)
    · rw [ite_eq_right h]
      exact ih (strict h)

theorem full_range (w : TreeN → Quad)
    (hw : ∀ n, 𝟘 ≤ eval (w n) ∧ eval (w n) ≤ 𝟙) (n : TreeN) :
    𝟘 ≤ eval (weightPrefix w n) ∧ eval (weightPrefix w n) ≤ embed n := by
  induction n with
  | nil =>
    change 𝟘 ≤ eval (qconst 𝟘) ∧ eval (qconst 𝟘) ≤ embed o
    rw [eval_const,ofQ_zero,zero_nat]
    exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
  | cons d n ih =>
    cases d
    have hl := TreeR.add_le_add ih.1 (hw n).1
    rw [zero_add] at hl
    change 𝟘 ≤ eval (qadd (weightPrefix w n) (w n)) ∧ eval (qadd (weightPrefix w n) (w n)) ≤ embed (s n)
    rw [eval_add,next_nat]
    exact ⟨hl,TreeR.add_le_add ih.2 (hw n).2⟩

def pick (i : Bool) (n : TreeN) := select (weightPrefix (feed i) n) n

def carry (i : Bool) (n : TreeN) := gap (weightPrefix (feed i) n) (pick i n)

theorem identified (i : Bool) (n : TreeN) :
    Greatest (eval (weightPrefix (feed i) n)) (pick i n) := by
  obtain ⟨hl,hu⟩ := full_range _ (feed_bound apparatus.out i) n
  exact selected _ n hl (TreeR.lt_of_le_of_lt hu (nat_lt (TreeN.lt_succ_self n)))

theorem identify (i : Bool) (n : TreeN) (y : F) (hy : y = eval (weightPrefix (feed i) n))
    (m : TreeN) : Greatest y m ↔ m = pick i n := by
  rw [hy]
  exact ⟨fun h => maximal_unique h (identified i n),fun h => h ▸ identified i n⟩

theorem calibrated (i : Bool) (n : TreeN) : Spec (eval (weightPrefix (feed i) n)) (pick i n)
    (eval (carry i n)) := (maximal_iff _ _).mp (identified i n)

theorem drain_iff (i : Bool) (n : TreeN) (m : TreeN) (r : F) :
    Spec (eval (weightPrefix (feed i) n)) m r ↔ m = pick i n ∧ r = eval (carry i n) := by
  refine ⟨fun h => exact_bin_unique h (calibrated i n),?_⟩
  rintro ⟨rfl,rfl⟩
  exact calibrated i n

def Update (m : TreeN) (r w : F) (n : TreeN) (t : F) : Prop :=
  (r+w < 𝟙 ∧ n = m ∧ t = r+w) ∨ (𝟙 ≤ r+w ∧ n = s m ∧ t = r+w+ -𝟙)

private theorem update_valid {x r w t : F} {m n : TreeN}
    (h : Spec x m r) (hw : 𝟘 ≤ w ∧ w ≤ 𝟙) (hz : Update m r w n t) :
    Spec (x+w) n t := by
  rcases hz with ⟨hl,he,hv⟩|⟨hh,he,hv⟩
  · have hn := TreeR.add_le_add h.2.1 hw.1
    rw [zero_add] at hn
    rw [he,hv]
    exact ⟨by rw [← add_assoc,h.1],hn,hl⟩
  · rw [he,hv]
    have hn := TreeR.add_le_add_right (-(𝟙:F)) hh
    rw [add_neg_cancel] at hn
    have hu := TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right w h.2.2)
      (TreeR.add_le_add_left 𝟙 hw.2)
    have ht := TreeR.add_lt_add_right (-(𝟙:F)) hu
    rw [add_assoc 𝟙,add_neg_cancel,add_zero] at ht
    refine ⟨?_,hn,ht⟩
    rw [next_nat,add_assoc (embed m) 𝟙,add_left_comm 𝟙 (r+w),add_neg_cancel,add_zero,
      ← add_assoc,h.1]

theorem step_forced {x r w t : F} {m n : TreeN} (h : Spec x m r)
    (hw : 𝟘 ≤ w ∧ w ≤ 𝟙) (hn : Spec (x+w) n t) :
    Update m r w n t := by
  have hc : x ≤ x+w := by
    have hh := TreeR.add_le_add_left x hw.1
    rwa [add_zero] at hh
  have hmn := (paid hn).2 m (TreeR.le_trans (paid h).1 hc)
  rcases TreeN.eq_or_lt_of_le hmn with he|hl
  · subst n
    have hv : t = r+w := by
      apply add_left_cancel (a := embed m)
      rw [hn.1,← add_assoc,h.1]
    exact Or.inl ⟨hv ▸ hn.2.2,rfl,hv⟩
  · have hh := TreeR.le_trans (nat_le (TreeN.succ_le_of_lt hl)) (paid hn).1
    rw [next_nat,← h.1,add_assoc] at hh
    have hg := TreeR.add_le_add_left (-embed m) hh
    rw [← add_assoc,← add_assoc,neg_add_cancel,zero_add,zero_add] at hg
    have ha := update_valid h hw (n := s m) (t := r+w+ -𝟙) (Or.inr ⟨hg,rfl,rfl⟩)
    exact Or.inr ⟨hg,exact_bin_unique hn ha⟩

theorem update_iff {x r w t : F} {m n : TreeN} (h : Spec x m r)
    (hw : 𝟘 ≤ w ∧ w ≤ 𝟙) : Spec (x+w) n t ↔ Update m r w n t :=
  ⟨step_forced h hw,update_valid h hw⟩

theorem pick_update (i : Bool) (n : TreeN) :
    Update (pick i n) (eval (carry i n)) (eval (feed i n)) (pick i (s n)) (eval (carry i (s n))) := by
  apply step_forced (calibrated i n) (feed_bound apparatus.out i n)
  rw [← eval_add]
  exact calibrated i (s n)

theorem no_initial_offset (i : Bool) : pick i o = o ∧ eval (carry i o) = 𝟘 := by
  have hl := (calibrated i o).1
  change embed o+eval (carry i o) = eval (qconst 𝟘) at hl
  rw [zero_nat,zero_add,eval_const,ofQ_zero] at hl
  exact ⟨rfl,hl⟩

theorem agreement {r w : Quad} {m n : TreeN} {t : F}
    (h : Update m (eval r) (eval w) n t) :
    n = m + (countStep r w).1 ∧ t = eval (countStep r w).2 := by
  unfold countStep
  letI := decideGEOne (qadd r w)
  rcases h with ⟨hl,he,hv⟩|⟨hh,he,hv⟩
  · have hn : ¬𝟙 ≤ eval (qadd r w) := by
      rw [eval_add]
      exact fun ha => TreeR.not_lt_of_le ha hl
    rw [ite_eq_right hn]
    change n = m+o ∧ t = eval (qadd r w)
    rw [TreeN.add_zero,eval_add]
    exact ⟨he,hv⟩
  · have hn : 𝟙 ≤ eval (qadd r w) := by rwa [eval_add]
    rw [ite_eq_left hn]
    change n = m+u ∧ t = eval (qadd (qadd r w) (qconst (-𝟙)))
    rw [TreeN.add_one,eval_add,eval_add,eval_const,ofQ_neg,ofQ_one]
    exact ⟨he,hv⟩

theorem coincides (i : Bool) (n : TreeN) :
    pick i n = (run 𝟘 (feed i) n).1 ∧ eval (carry i n) = eval (run 𝟘 (feed i) n).2 := by
  induction n with
  | nil =>
    change pick i o = o ∧ eval (carry i o) = eval (qconst 𝟘)
    rw [eval_const,ofQ_zero]
    exact no_initial_offset i
  | cons d n ih =>
    cases d
    have hu := pick_update i n
    rw [ih.1,ih.2] at hu
    exact agreement hu

theorem pick_run (i : Bool) (n : TreeN) :
    pick i n = (run 𝟘 (feed i) n).1 := (coincides i n).1

theorem step_exact (i : Bool) (n : TreeN) (m k : TreeN) (r t : F)
    (h : Spec (eval (weightPrefix (feed i) n)) m r)
    (g : Spec (eval (weightPrefix (feed i) (s n))) k t) :
    let a := countStep (carry i n) (feed i n)
    k = m+a.1 ∧ t = eval a.2 := by
  obtain ⟨_,hr⟩ := (drain_iff i n m r).1 h
  have hg := step_forced h (feed_bound apparatus.out i n) (n := k) (t := t) (by
    rw [← eval_add]
    exact g)
  rw [hr] at hg
  exact agreement hg

def contact_pick (i early : Bool) (n : TreeN) := select (input i early n) (s n)
def contact_rest (i early : Bool) (n : TreeN) :=
  eval (gap (input i early n) (contact_pick i early n))

private theorem part_bound (i : Bool) (n : TreeN) {a b : QStar}
    (ha : 𝟘 < a) (hb : 𝟘 < b) (hs : a+b = 𝟙) :
    𝟘 ≤ eval (portion a (feed i n)) ∧ eval (portion a (feed i n)) ≤ 𝟙 := by
  have hw := feed_bound apparatus.out i n
  have hl : 𝟘 ≤ ofQ a := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt ha)
  have hu : ofQ a ≤ 𝟙 := by
    rw [← ofQ_one,← hs]
    exact ofQ_le_ofQ (TOField.le_add_of_nonneg_right (TOField.le_of_lt hb))
  have hg := TreeR.mul_le_mul_of_nonneg_left hl hw.2
  rw [mul_one] at hg
  rw [portion_eval]
  exact ⟨r84C_mul_nonneg hl hw.1,TreeR.le_trans hg hu⟩

theorem substep_spec (i early : Bool) (n : TreeN) :
    Spec (eval (input i early n)) (contact_pick i early n) (contact_rest i early n) := by
  cases early
  · exact calibrated i (s n)
  · obtain ⟨hx,hy⟩ := full_range _ (feed_bound apparatus.out i) n
    obtain ⟨ha,hb⟩ := part_bound i n splitQ_pos.1 splitQ_pos.2 splitQ
    have hl := TreeR.add_le_add hx ha
    rw [zero_add,← eval_add] at hl
    have hu := TreeR.add_le_add hy hb
    rw [← next_nat,← eval_add] at hu
    exact (maximal_iff _ _).mp (selected _ (s n) hl
      (TreeR.lt_of_le_of_lt hu (nat_lt (TreeN.lt_succ_self _))))

theorem substep_forced (i : Bool) (n : TreeN) :
    Update (pick i n) (eval (carry i n)) (eval (portion earlyQ (feed i n)))
      (contact_pick i true n) (contact_rest i true n) ∧
    Update (contact_pick i true n) (contact_rest i true n) (eval (portion lateQ (feed i n)))
      (pick i (s n)) (eval (carry i (s n))) := by
  constructor
  · apply step_forced (calibrated i n) (part_bound i n splitQ_pos.1 splitQ_pos.2 splitQ)
    rw [← eval_add]
    exact substep_spec i true n
  · have hs : lateQ+earlyQ = 𝟙 := (add_comm _ _).trans splitQ
    apply step_forced (substep_spec i true n) (part_bound i n splitQ_pos.2 splitQ_pos.1 hs)
    change Spec (eval (qadd (weightPrefix (feed i) n) (portion earlyQ (feed i n))) +
      eval (portion lateQ (feed i n))) _ _
    rw [eval_add,add_assoc,← eval_add,shares,← eval_add]
    exact calibrated i (s n)

theorem contact_book (i early : Bool) (n : TreeN) :
    contact_pick i early n = (book i early n).1 ∧ contact_rest i early n = eval (book i early n).2 := by
  obtain ⟨hl,hu⟩ := contact_interior apparatus.out i early n
  exact exact_bin_unique (substep_spec i early n) ⟨ledger i early n,TreeR.le_of_lt hl,hu⟩

end CNNA.IntrinsicCounter
