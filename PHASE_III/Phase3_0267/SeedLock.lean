import Phase3_0267.SeedGap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFNativeBinary.SeedInvariant

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

def fire (a : Q) (w : TreeN → Quad) (n : TreeN) : TreeN :=
    (countStep (run a w n).2 (w n)).1

def Exclusive (a b : Q) (u v : TreeN → Quad) (n : TreeN) : Prop :=
    (fire a u n = TreeN.one ∧ fire b v n = o) ∨ (fire a u n = o ∧ fire b v n = TreeN.one)

theorem fire_binary (a : Q) (w : TreeN → Quad) (n : TreeN) :
    fire a w n = o ∨ fire a w n = TreeN.one := by
  let t := qadd (run a w n).2 (w n)
  letI := decideGEOne t
  unfold fire countStep
  by_cases h : 𝟙 ≤ eval t
  · rw [ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_right h]; exact Or.inl rfl

theorem one_step_ledger (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN) :
    (ofQ (cn (fire a u n)) + ofQ (cn (fire b v n))) + residueSum a b u v (s n) =
    𝟙 + residueSum a b u v n := by
  let l := (run a u n).2
  let r := (run b v n).2
  change (ofQ (cn (countStep l (u n)).1) + ofQ (cn (countStep r (v n)).1)) +
    (eval (countStep l (u n)).2 + eval (countStep r (v n)).2) = 𝟙 + (eval l + eval r)
  rw [add_add_add_comm,countStep_ledger,countStep_ledger,add_add_add_comm,hw,add_comm]

private theorem cast_o : cn o = 𝟘 := rfl

theorem exclusive_iff (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN) :
    Exclusive a b u v n ↔ residueSum a b u v (s n) = residueSum a b u v n := by
  have h := one_step_ledger a b hw n
  constructor
  · intro he
    rcases he with hl | hr
    · rw [hl.1,hl.2,natCast_one,cast_o,ofQ_zero,ofQ_one,add_zero] at h
      exact add_left_cancel h
    · rw [hr.1,hr.2,natCast_one,cast_o,ofQ_zero,ofQ_one,zero_add] at h
      exact add_left_cancel h
  · intro he
    rw [he] at h
    have hh := add_right_cancel h
    rcases fire_binary a u n with hl | hl <;> rcases fire_binary b v n with hr | hr
    · rw [hl,hr,cast_o,ofQ_zero,zero_add] at hh
      exact False.elim (TreeR.zero_ne_one hh)
    · exact Or.inr ⟨hl,hr⟩
    · exact Or.inl ⟨hl,hr⟩
    · rw [hl,hr,natCast_one,ofQ_one] at hh
      have hh' : (𝟙 : F) + 𝟙 = 𝟙 + 𝟘 := by rw [add_zero]; exact hh
      exact False.elim (TreeR.zero_ne_one (add_left_cancel hh').symm)

theorem tail_iff (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN) :
    (∀ k, Exclusive a b u v (n+k)) ↔
    (∀ k, residueSum a b u v (n+k) = residueSum a b u v n) := by
  constructor
  · intro h k
    induction k with
    | nil => exact congrArg (residueSum a b u v) (TreeN.add_zero n)
    | cons d k ih =>
      cases d
      change residueSum a b u v (n+s k) = _
      rw [TreeN.add_succ,(exclusive_iff a b hw _).mp (h k),ih]
  · intro h k
    apply (exclusive_iff a b hw _).mpr
    rw [← TreeN.add_succ,h,h]

private theorem cast_next (n : TreeN) : cn (s n) = cn n + 𝟙 := by
  rw [add_comm]; rfl

private theorem residue_binary {k q : TreeN} {r : F} {t : Q}
    (h : ofQ (cn k) + r = ofQ (cn q + t))
    (hr : 𝟘 ≤ r ∧ r ≤ 𝟙+𝟙) (ht : 𝟘 < t ∧ t < 𝟙) :
    r = ofQ t ∨ r = 𝟙 + ofQ t := by
  rcases TreeN.lt_or_eq_or_gt k q with hlt | he | hgt
  · rcases TreeN.lt_or_eq_or_gt (s k) q with hlt' | he' | hgt'
    · have hq := ofQ_le_ofQ (TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hlt'))
      rw [cast_next,cast_next,ofQ_add,ofQ_add,ofQ_one,add_assoc] at hq
      have hh := TreeR.le_trans (TreeR.add_le_add_left _ hr.2) hq
      rw [h] at hh
      exact False.elim (TreeR.not_lt_of_le hh (ofQ_lt_ofQ (TOField.lt_add_of_pos_right ht.1)))
    · rw [← he',cast_next,ofQ_add,ofQ_add,ofQ_one,add_assoc] at h
      exact Or.inr (add_left_cancel h)
    · exact False.elim (TreeN.not_lt_of_le (TreeN.succ_le_of_lt hlt) hgt')
  · rw [he,ofQ_add] at h
    exact Or.inl (add_left_cancel h)
  · have hq := ofQ_le_ofQ (TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hgt))
    have hr' := TreeR.add_le_add_left (ofQ (cn k)) hr.1
    rw [add_zero,h] at hr'
    rw [cast_next] at hq
    exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hq hr')
      (ofQ_lt_ofQ (TOField.add_lt_add_left _ ht.2)))

def Below (a t : Q) (n : TreeN) : Prop := eval (run a weight n).2 ≤ ofQ t

private theorem not_two : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
  intro h
  have hh := TreeR.add_le_add_right (𝟙 : F) (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [zero_add,h] at hh
  exact TreeR.not_lt_of_le hh TreeR.zero_lt_one

theorem jump_up (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN)
    (h : residueSum a b u v (s n) = 𝟙 + residueSum a b u v n) :
    fire a u n = o ∧ fire b v n = o := by
  have hl := one_step_ledger a b hw n
  rw [h] at hl
  have hh := add_right_cancel (hl.trans (zero_add _).symm)
  rcases fire_binary a u n with ha | ha <;> rcases fire_binary b v n with hb | hb
  · exact ⟨ha,hb⟩
  · rw [ha,hb,natCast_one,cast_o,ofQ_zero,ofQ_one,zero_add] at hh
    exact False.elim (TreeR.zero_ne_one hh.symm)
  · rw [ha,hb,natCast_one,cast_o,ofQ_zero,ofQ_one,add_zero] at hh
    exact False.elim (TreeR.zero_ne_one hh.symm)
  · rw [ha,hb,natCast_one,ofQ_one] at hh
    exact False.elim (not_two hh)

theorem jump_down (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN)
    (h : residueSum a b u v n = 𝟙 + residueSum a b u v (s n)) :
    fire a u n = TreeN.one ∧ fire b v n = TreeN.one := by
  have hl := one_step_ledger a b hw n
  rw [h,← add_assoc 𝟙 𝟙] at hl
  have hh := add_right_cancel hl
  rcases fire_binary a u n with ha | ha <;> rcases fire_binary b v n with hb | hb
  · rw [ha,hb,cast_o,ofQ_zero,zero_add] at hh
    exact False.elim (not_two hh.symm)
  · rw [ha,hb,natCast_one,cast_o,ofQ_zero,ofQ_one] at hh
    exact False.elim (TreeR.zero_ne_one (add_right_cancel hh))
  · rw [ha,hb,natCast_one,cast_o,ofQ_zero,ofQ_one] at hh
    exact False.elim (TreeR.zero_ne_one (add_left_cancel hh))
  · exact ⟨ha,hb⟩

section
variable (c : Child (r248Arity o)) (a b : Q)
    (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hb : 𝟘 ≤ b ∧ b ≤ 𝟙)
    (j : TreeN) (t : Q) (ht : 𝟘 < t ∧ t < 𝟙) (he : a+b = cn j + t)
include c ha hb ht he

theorem two_branches (n : TreeN) :
    (residueSum a b weight counterWeight (s (s n)) = ofQ t ∧ Below a t (s (s n))) ∨
    (residueSum a b weight counterWeight (s (s n)) = 𝟙 + ofQ t ∧ ¬Below a t (s (s n))) := by
  let x := eval (run a weight (s (s n))).2
  let y := eval (run b counterWeight (s (s n))).2
  have hx : 𝟘 ≤ x ∧ x ≤ 𝟙 := run_bounds a weight ha (fun i => (weights_bounds c i).1) _
  have hy : 𝟘 ≤ y ∧ y ≤ 𝟙 := run_bounds b counterWeight hb (fun i => (weights_bounds c i).2) _
  have h0 := TreeR.add_le_add hx.1 hy.1
  rw [zero_add] at h0
  have h := joint_ledger a b rotor_input (s (s n))
  rw [he,← add_assoc,← natCast_add] at h
  rcases residue_binary h ⟨h0,TreeR.add_le_add hx.2 hy.2⟩ ht with hl | hr
  · refine Or.inl ⟨hl,?_⟩
    change x+y = ofQ t at hl
    have hh := TreeR.add_le_add_left x hy.1
    rw [add_zero,hl] at hh
    exact hh
  · refine Or.inr ⟨hr,?_⟩
    intro he'
    change x+y = 𝟙 + ofQ t at hr
    have hh := TreeR.add_le_add_left x hy.2
    rw [hr,add_comm x 𝟙,TreeR.le_def,add_sub_add_left] at hh
    exact left_irrational c a n t (TreeR.le_antisymm he' hh)

omit c ha hb ht he in
private theorem distinct (t : Q) : ofQ t ≠ 𝟙 + ofQ t := by
  intro h
  have hh : (𝟘 : F) + ofQ t = 𝟙 + ofQ t := by rw [zero_add]; exact h
  exact TreeR.zero_ne_one (add_right_cancel hh)

theorem same_branch (n m : TreeN) :
    residueSum a b weight counterWeight (s (s n)) = residueSum a b weight counterWeight (s (s m))
      ↔ (Below a t (s (s n)) ↔ Below a t (s (s m))) := by
  rcases two_branches c a b ha hb j t ht he n with hn | hn <;>
    rcases two_branches c a b ha hb j t ht he m with hm | hm
  · exact ⟨fun _ => ⟨fun _ => hm.2,fun _ => hn.2⟩,fun _ => hn.1.trans hm.1.symm⟩
  · rw [hn.1,hm.1]
    exact ⟨fun h => False.elim (distinct t h),fun h => False.elim (hm.2 (h.mp hn.2))⟩
  · rw [hn.1,hm.1]
    exact ⟨fun h => False.elim (distinct t h.symm),fun h => False.elim (hn.2 (h.mpr hm.2))⟩
  · exact ⟨fun _ => ⟨fun h => False.elim (hn.2 h),fun h => False.elim (hm.2 h)⟩,
      fun _ => hn.1.trans hm.1.symm⟩

theorem crossing_test (n : TreeN) :
    Exclusive a b weight counterWeight (s (s n)) ↔
      (Below a t (s (s (s n))) ↔ Below a t (s (s n))) :=
    (exclusive_iff a b rotor_input _).trans (same_branch c a b ha hb j t ht he (s n) n)

theorem rising_silent (n : TreeN)
    (h : Below a t (s (s n))) (h' : ¬Below a t (s (s (s n)))) :
    fire a weight (s (s n)) = o ∧ fire b counterWeight (s (s n)) = o := by
  apply jump_up a b rotor_input
  rcases two_branches c a b ha hb j t ht he n with hn | hn
  · rcases two_branches c a b ha hb j t ht he (s n) with hm | hm
    · exact False.elim (h' hm.2)
    · rw [hn.1,hm.1]
  · exact False.elim (hn.2 h)

theorem falling_double (n : TreeN)
    (h : ¬Below a t (s (s n))) (h' : Below a t (s (s (s n)))) :
    fire a weight (s (s n)) = TreeN.one ∧ fire b counterWeight (s (s n)) = TreeN.one := by
  apply jump_down a b rotor_input
  rcases two_branches c a b ha hb j t ht he n with hn | hn
  · exact False.elim (h hn.2)
  · rcases two_branches c a b ha hb j t ht he (s n) with hm | hm
    · rw [hn.1,hm.1]
    · exact False.elim (hm.2 h')

theorem sustained_test (n : TreeN) :
    (∀ k, Exclusive a b weight counterWeight (s (s n)+k)) ↔
      (∀ k, Below a t (s (s (n+k))) ↔ Below a t (s (s n))) := by
  rw [tail_iff a b rotor_input]
  constructor
  · intro h k
    exact (same_branch c a b ha hb j t ht he (n+k) n).mp (h k)
  · intro h k
    exact (same_branch c a b ha hb j t ht he (n+k) n).mpr (h k)

end

theorem quarter_unreachable (c : Child (r248Arity o)) (n : TreeN)
    (q : Q) (hq : q = quarterQ ∨ q = threeQuarterQ) :
    eval (run 𝟘 weight n).2 ≠ ofQ q ∧ eval (run 𝟘 counterWeight n).2 ≠ ofQ q := by
  cases n with
  | nil =>
    have hp : (𝟘 : Q) < q := by
      rcases hq with rfl | rfl
      · exact quarter_pos
      · exact threeQuarter_pos
    change eval (qconst 𝟘) ≠ ofQ q ∧ eval (qconst 𝟘) ≠ ofQ q
    rw [eval_const]
    have hn : ofQ (𝟘 : Q) ≠ ofQ q := fun h => TOField.ne_of_lt hp (ofQ_injective h)
    exact ⟨hn,hn⟩
  | cons d n =>
    cases d
    cases n with
    | nil =>
      have hn : halfQ ≠ q := by
        rcases hq with rfl | rfl
        · have hh : quarterQ < quarterQ + quarterQ := TOField.lt_add_of_pos_right quarter_pos
          rw [quarter_double] at hh
          exact Ne.symm (TOField.ne_of_lt hh)
        · unfold threeQuarterQ
          rw [add_comm]
          exact TOField.ne_of_lt (TOField.lt_add_of_pos_right quarter_pos)
      have hh : ofQ halfQ ≠ ofQ q := fun h => hn (ofQ_injective h)
      change eval (run 𝟘 weight (s o)).2 ≠ ofQ q ∧ eval (run 𝟘 counterWeight (s o)).2 ≠ ofQ q
      rw [zero_first.1,zero_first.2]
      change eval (qconst halfQ) ≠ ofQ q ∧ eval (qconst halfQ) ≠ ofQ q
      rw [eval_const]
      exact ⟨hh,hh⟩
    | cons e n =>
      cases e
      refine ⟨left_irrational c 𝟘 n q,?_⟩
      intro h
      have hh := complementary_after_zero c (s n)
      change eval (run 𝟘 counterWeight (s (s n))).2 = ofQ q at h
      rw [h] at hh
      apply left_irrational c 𝟘 n (𝟙 + -q)
      rw [ofQ_add,ofQ_one,ofQ_neg,← hh,add_assoc,add_neg_cancel,add_zero]

end CNNA.PaperFNativeBinary.SeedInvariant
