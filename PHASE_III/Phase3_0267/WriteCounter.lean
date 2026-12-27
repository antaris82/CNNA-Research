import Phase3_0267.TimeCorrelation
import Phase3_0267.SeedGap
import Phase3_0267.WriteWeights

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
namespace CNNA.PaperETemporal

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "child" => Child (r248Arity o)

def portion (q : QStar) (a : Quad) : Quad := (q*a.1,q*a.2)

theorem portion_eval (q : QStar) (a : Quad) : eval (portion q a) = ofQ q * eval a := by
  unfold portion eval
  dsimp only
  rw [ofQ_mul,ofQ_mul,left_distrib,mul_assoc]

theorem shares (a : Quad) : qadd (portion earlyQ a) (portion lateQ a) = a := by
  apply Prod.ext
  · change earlyQ*a.1+lateQ*a.1 = a.1
    rw [← right_distrib,splitQ,one_mul]
  · change earlyQ*a.2+lateQ*a.2 = a.2
    rw [← right_distrib,splitQ,one_mul]

def twoWrites (r a b : Quad) : TreeN × Quad :=
  let v := countStep r a
  let w := countStep v.2 b
  (v.1+w.1,w.2)

private theorem add_pair (r a b : Quad) : qadd (qadd r a) b = qadd r (qadd a b) := by
  unfold qadd
  dsimp only
  rw [add_assoc,add_assoc]

private theorem step_up (r a : Quad) (h : 𝟙 ≤ eval (qadd r a)) :
    countStep r a = (TreeN.one,qadd (qadd r a) (qconst (-𝟙))) := by
  unfold countStep
  rw [ite_eq_left h]

private theorem step_low (r a : Quad) (h : ¬ (𝟙 ≤ eval (qadd r a))) :
    countStep r a = (o,qadd r a) := by
  unfold countStep
  rw [ite_eq_right h]

theorem refine_step (r a b : Quad) (hb : 𝟘 ≤ eval b)
    (ht : eval r + eval (qadd a b) < 𝟙+𝟙) :
    twoWrites r a b = countStep r (qadd a b) := by
  unfold twoWrites
  letI := decideGEOne (qadd r a)
  by_cases h : 𝟙 ≤ eval (qadd r a)
  · have hc : 𝟙 ≤ eval (qadd r (qadd a b)) := by
      rw [← add_pair,eval_add]
      have hh := TreeR.add_le_add h hb
      rwa [add_zero] at hh
    have he : qadd (qadd (qadd r a) (qconst (-𝟙))) b =
        qadd (qadd r (qadd a b)) (qconst (-𝟙)) := by
      rw [← add_pair]
      unfold qadd
      dsimp only
      rw [add_right_comm (r.1+a.1),add_right_comm (r.2+a.2)]
    have hl : ¬ (𝟙 ≤ eval (qadd (qadd (qadd r a) (qconst (-𝟙))) b)) := by
      rw [he,eval_add,eval_const,ofQ_neg,ofQ_one,eval_add]
      have hh := TreeR.add_lt_add_right (-(𝟙 : F)) ht
      rw [add_assoc (𝟙 : F),add_neg_cancel,add_zero] at hh
      exact fun he => TreeR.not_lt_of_le he hh
    rw [step_up _ _ h,step_up _ _ hc]
    dsimp only
    rw [step_low _ _ hl,he]
    rfl
  · rw [step_low _ _ h]
    dsimp only
    have he : countStep (qadd r a) b = countStep r (qadd a b) := by
      unfold countStep
      rw [add_pair r a b]
    rw [he]
    rfl

theorem interior (j : child) (n : TreeN) :
    𝟘 < residue n ∧ residue n < 𝟙 := by
  have hb := rest_bounds j n
  have h : residue n ≠ 𝟘 ∧ residue n ≠ 𝟙 := by
    cases n with
    | nil =>
      change eval (run 𝟘 weight (s o)).2 ≠ 𝟘 ∧ eval (run 𝟘 weight (s o)).2 ≠ 𝟙
      rw [zero_first.1]
      change eval (qconst halfQ) ≠ 𝟘 ∧ eval (qconst halfQ) ≠ 𝟙
      rw [eval_const,← ofQ_zero,← ofQ_one]
      exact ⟨fun h => TOField.ne_of_lt ff_ew_half_facts.2.1 (ofQ_injective h).symm,
        fun h => TOField.ne_of_lt ff_ew_half_facts.2.2 (ofQ_injective h)⟩
    | cons d n =>
      cases d
      rw [← ofQ_zero,← ofQ_one]
      exact ⟨left_irrational j 𝟘 n 𝟘,left_irrational j 𝟘 n 𝟙⟩
  refine ⟨eval_strict_pos _ hb.1 h.1,?_⟩
  let a := qadd (qconst 𝟙) (qneg (run 𝟘 weight (s n)).2)
  have he : eval a = 𝟙 + -residue n := by
    unfold a residue
    rw [eval_add,eval_const,ofQ_one,eval_neg]
  have hu : 𝟘 ≤ eval a := by
    rw [he]
    have hi := TreeR.add_le_add_right (-residue n) hb.2
    rwa [add_neg_cancel] at hi
  have hn : eval a ≠ 𝟘 := by
    intro ht
    rw [he] at ht
    have hi := congrArg (fun x : F => x + residue n) ht
    change 𝟙 + -residue n + residue n = 𝟘 + residue n at hi
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hi
    exact h.2 hi.symm
  have hi := TreeR.add_lt_add_right (residue n) (eval_strict_pos a hu hn)
  rwa [he,add_assoc,neg_add_cancel,add_zero,zero_add] at hi

theorem two_interiors (j : child) (n : TreeN) :
    eval (run 𝟘 weight n).2 < 𝟙 ∧ eval (run 𝟘 counterWeight n).2 < 𝟙 := by
  cases n with
  | nil =>
    change eval (qconst 𝟘) < 𝟙 ∧ eval (qconst 𝟘) < 𝟙
    rw [eval_const,ofQ_zero]
    exact ⟨TreeR.zero_lt_one,TreeR.zero_lt_one⟩
  | cons d n =>
    cases d
    have h := TreeR.add_lt_add_right (eval (run 𝟘 counterWeight (s n)).2) (interior j n).1
    unfold residue at h
    rw [zero_add,complementary_after_zero j n] at h
    exact ⟨(interior j n).2,h⟩

def refined (w : TreeN → Quad) (n : TreeN) :=
  twoWrites (run 𝟘 w n).2 (portion earlyQ (w n)) (portion lateQ (w n))

theorem split_step (r w : Quad) (hr : eval r < 𝟙) (hw : 𝟘 ≤ eval w ∧ eval w ≤ 𝟙) :
    twoWrites r (portion earlyQ w) (portion lateQ w) = countStep r w := by
  have hp : 𝟘 ≤ eval (portion lateQ w) := by
    rw [portion_eval]
    exact r84C_mul_nonneg (by rw [← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt splitQ_pos.2)) hw.1
  have ht : eval r + eval w < 𝟙+𝟙 :=
    TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right (eval w) hr)
      (TreeR.add_le_add_left 𝟙 hw.2)
  rw [refine_step _ _ _ hp (by rw [shares]; exact ht),shares]

theorem native_refinement (j : child) (n : TreeN) :
    refined weight n = countStep (run 𝟘 weight n).2 (weight n) ∧
    refined counterWeight n = countStep (run 𝟘 counterWeight n).2 (counterWeight n) :=
  ⟨split_step _ _ (two_interiors j n).1 (weights_bounds j n).1,
   split_step _ _ (two_interiors j n).2 (weights_bounds j n).2⟩

theorem one_in_four (j : child) (n : TreeN) :
    (refined weight (s n)).1 + (refined counterWeight (s n)).1 = TreeN.one := by
  rw [(native_refinement j (s n)).1,(native_refinement j (s n)).2]
  change pulse weight n + pulse counterWeight n = TreeN.one
  rcases pulse_pair j n with h|h
  · rw [h.1,h.2,TreeN.add_zero]
  · rw [h.1,h.2,TreeN.zero_add]

end CNNA.PaperETemporal
