import Phase3_0267.WriteCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
namespace CNNA.PaperETemporal.Substep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "child" => Child (r248Arity o)

def first (w : TreeN → Quad) (k : TreeN) :=
  countStep (run 𝟘 w k).2 (portion earlyQ (w k))

def second (w : TreeN → Quad) (k : TreeN) :=
  countStep (first w k).2 (portion lateQ (w k))

def earlyCount (k : TreeN) := (first weight k).1 + (first counterWeight k).1

def lateCount (k : TreeN) := (second weight k).1 + (second counterWeight k).1

def boundarySum (k : TreeN) := eval (run 𝟘 weight k).2 + eval (run 𝟘 counterWeight k).2

def middleSum (k : TreeN) := eval (first weight k).2 + eval (first counterWeight k).2

theorem middle_ledger (k : TreeN) :
    ofQ (natCast (earlyCount k)) + middleSum k = boundarySum k + ofQ earlyQ := by
  unfold earlyCount middleSum first boundarySum
  rw [natCast_add,ofQ_add,add_add_add_comm,countStep_ledger,countStep_ledger,
      add_add_add_comm (eval (run 𝟘 weight k).2),portion_eval,portion_eval,
      ← left_distrib,← eval_add (weight k),weights_complement,eval_const,ofQ_one,mul_one]

theorem regroup (k : TreeN) : earlyCount k + lateCount k =
    (refined weight k).1 + (refined counterWeight k).1 := by
  unfold earlyCount lateCount
  rw [TreeN.add_assoc,TreeN.add_left_comm (first counterWeight k).1,← TreeN.add_assoc]
  rfl

private theorem partition (a b : TreeN) (he : a+b = u) :
    (a = o ∧ b = u) ∨ (a = u ∧ b = o) := by
  cases a with
  | nil => exact Or.inl ⟨rfl,he⟩
  | cons i a =>
    cases i
    have e : a+b = o := TreeN.succ_injective he
    have ha := TreeN.eq_zero_of_add_eq_zero_left e
    have hb := TreeN.eq_zero_of_add_eq_zero_right e
    rw [ha,hb]
    exact Or.inr ⟨rfl,rfl⟩

theorem resolution (j : child) (n : TreeN) :
    boundarySum (s n) = 𝟙 ∧
    ((earlyCount (s n) = o ∧ lateCount (s n) = u ∧ middleSum (s n) = 𝟙 + ofQ earlyQ) ∨
     (earlyCount (s n) = u ∧ lateCount (s n) = o ∧ middleSum (s n) = ofQ earlyQ)) ∧
    boundarySum (s (s n)) = 𝟙 := by
  have hb : boundarySum (s n) = 𝟙 := complementary_after_zero j n
  have h := middle_ledger (s n)
  rw [hb] at h
  refine ⟨hb,?_,complementary_after_zero j (s n)⟩
  rcases partition _ _ ((regroup (s n)).trans (one_in_four j n)) with l | r
  · rw [l.1,show (natCast o : QStar) = 𝟘 from rfl,ofQ_zero,zero_add] at h
    exact Or.inl ⟨l.1,l.2,h⟩
  · rw [r.1,natCast_one,ofQ_one] at h
    exact Or.inr ⟨r.1,r.2,CRing.add_left_cancel h⟩

theorem startup (j : child) :
    boundarySum o = 𝟘 ∧ earlyCount o = o ∧ lateCount o = o ∧
      middleSum o = ofQ earlyQ ∧ boundarySum u = 𝟙 := by
  have h (w : TreeN → Quad) (e : run 𝟘 w (s o) = (o,qconst halfQ))
      (v : refined w o = countStep (run 𝟘 w o).2 (w o)) :
      (refined w o).1 = o := by
    rw [v]
    exact congrArg Prod.fst e
  have h0 := regroup o
  rw [h weight zero_first.1 (native_refinement j o).1,
      h counterWeight zero_first.2 (native_refinement j o).2,TreeN.zero_add] at h0
  have ha := TreeN.eq_zero_of_add_eq_zero_left h0
  have hb := TreeN.eq_zero_of_add_eq_zero_right h0
  have he : boundarySum o = 𝟘 := by
    change eval (qconst 𝟘) + eval (qconst 𝟘) = 𝟘
    rw [eval_const,ofQ_zero,zero_add]
  have hm := middle_ledger o
  rw [ha,show (natCast o : QStar) = 𝟘 from rfl,ofQ_zero,zero_add,he,zero_add] at hm
  exact ⟨he,ha,hb,hm,complementary_after_zero j o⟩

theorem never_middle (j : child) (k : TreeN) : middleSum k ≠ 𝟙 := by
  have hn : ofQ earlyQ ≠ 𝟙 := by
    rw [← ofQ_one]
    intro he
    have hh := splitQ
    rw [ofQ_injective he] at hh
    exact (TOField.ne_of_lt splitQ_pos.2) (CRing.add_left_cancel ((add_zero 𝟙).trans hh.symm))
  cases k with
  | nil =>
    change middleSum o ≠ 𝟙
    rw [(startup j).2.2.2.1]
    exact hn
  | cons i k =>
    cases i
    change middleSum (s k) ≠ 𝟙
    rcases (resolution j k).2.1 with h | h
    · rw [h.2.2,← ofQ_one,← ofQ_add]
      intro he
      exact (TOField.ne_of_lt splitQ_pos.1)
        (CRing.add_left_cancel ((add_zero 𝟙).trans (ofQ_injective he).symm))
    · rw [h.2.2]
      exact hn

end CNNA.PaperETemporal.Substep
