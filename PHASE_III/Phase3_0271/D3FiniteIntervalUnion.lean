import Phase3_0271.D3ClosedIntervalMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ArcIntervals CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.ClosedIntervalMean

namespace CNNA.PaperEWaiting.FiniteIntervalUnion

local notation "F" => TreeR QStar
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def Interval.inter (I J : Interval) : Interval :=
  ⟨vmax I.lower J.lower,vmin I.upper J.upper,
    ⟨TreeR.le_trans I.lower_range.1 (max_left _ _),max_le I.lower_range.2 J.lower_range.2⟩,
    ⟨le_min I.upper_range.1 J.upper_range.1,TreeR.le_trans (min_left _ _) I.upper_range.2⟩⟩

def Interval.unit : Interval :=
  ⟨𝟘,𝟙,⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩,⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩⟩

theorem inter_interior (I J : Interval) (x : F) : (Interval.inter I J).interior x ↔ I.interior x ∧ J.interior x := by
  constructor
  · intro h
    exact ⟨⟨TreeR.lt_of_le_of_lt (max_left _ _) h.1,TreeR.lt_of_lt_of_le h.2 (min_left _ _)⟩,
      ⟨TreeR.lt_of_le_of_lt (max_right _ _) h.1,TreeR.lt_of_lt_of_le h.2 (min_right _ _)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨max_lt_iff.2 ⟨a.1,b.1⟩,lt_min_iff.2 ⟨a.2,b.2⟩⟩

theorem inter_closure (I J : Interval) (x : F) : (Interval.inter I J).closure x ↔ I.closure x ∧ J.closure x := by
  constructor
  · intro h
    exact ⟨⟨TreeR.le_trans (max_left _ _) h.1,TreeR.le_trans h.2 (min_left _ _)⟩,
      ⟨TreeR.le_trans (max_right _ _) h.1,TreeR.le_trans h.2 (min_right _ _)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨max_le a.1 b.1,le_min a.2 b.2⟩

structure Coded (j : TreeN) where
  interval : Interval
  f : TreeN→F
  spec : interval.code j f

private theorem zero_ne_one (h : (𝟘:F)=𝟙) : False := TreeR.lt_irrefl _ (h ▸ TreeR.zero_lt_one)

theorem product_code {j : TreeN} (I J : Coded j) :
    (Interval.inter I.interval J.interval).code j (fun n=>I.f n*J.f n) := by
  intro n
  have a:=I.spec n
  have b:=J.spec n
  change (I.f n*J.f n=𝟘 ∨ I.f n*J.f n=𝟙) ∧
    (I.f n*J.f n=𝟙 → (Interval.inter I.interval J.interval).closure (phaseAt j n)) ∧
    ((Interval.inter I.interval J.interval).lower<phaseAt j n →
      phaseAt j n<(Interval.inter I.interval J.interval).upper → I.f n*J.f n=𝟙)
  refine ⟨?_,?_,?_⟩
  · rcases a.1 with x|x <;> rcases b.1 with y|y
    · left; rw [x,zero_mul]
    · left; rw [x,zero_mul]
    · left; rw [y,mul_zero]
    · right; rw [x,y,one_mul]
  · intro h
    rcases a.1 with x|x <;> rcases b.1 with y|y
    · rw [x,zero_mul] at h; exact False.elim (zero_ne_one h)
    · rw [x,zero_mul] at h; exact False.elim (zero_ne_one h)
    · rw [y,mul_zero] at h; exact False.elim (zero_ne_one h)
    · exact (inter_closure _ _ _).2 ⟨a.2.1 x,b.2.1 y⟩
  · intro hl hu
    obtain ⟨ha,hb⟩ := (inter_interior I.interval J.interval _).1 ⟨hl,hu⟩
    rw [a.2.2 ha.1 ha.2,b.2.2 hb.1 hb.2,one_mul]

def Coded.inter {j : TreeN} (I J : Coded j) : Coded j :=
  ⟨Interval.inter I.interval J.interval,fun n=>I.f n*J.f n,product_code I J⟩

def Coded.unit (j : TreeN) : Coded j :=
  ⟨Interval.unit,fun _=>𝟙,fun _=>⟨Or.inr rfl,(fun _=>d_range _),fun _ _=>rfl⟩⟩

def joinVal (a b : F) : F := a+b+ -(a*b)

theorem join_val_zero_right (a : F) : joinVal a 𝟘=a := by rw [joinVal,mul_zero,neg_zero,add_zero,add_zero]
theorem join_val_zero_left (b : F) : joinVal 𝟘 b=b := by rw [joinVal,zero_mul,neg_zero,zero_add,add_zero]
theorem join_val_one_left (b : F) : joinVal 𝟙 b=𝟙 := by rw [joinVal,one_mul,add_assoc,add_neg_cancel,add_zero]
theorem join_val_one_right (a : F) : joinVal a 𝟙=𝟙 := by rw [joinVal,mul_one,add_right_comm,add_neg_cancel,zero_add]

def unionCode {j : TreeN} : List (Coded j)→TreeN→F
  | [],_ => 𝟘
  | I::l,n => joinVal (I.f n) (unionCode l n)

def unionLength : List Interval→Interval→F
  | [],_ => 𝟘
  | I::l,B => (Interval.inter B I).length+unionLength l B+ -(unionLength l (Interval.inter B I))

theorem union_bit {j : TreeN} (l : List (Coded j)) (n : TreeN) : unionCode l n=𝟘 ∨ unionCode l n=𝟙 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons I l ih =>
    change joinVal (I.f n) (unionCode l n)=𝟘 ∨ joinVal (I.f n) (unionCode l n)=𝟙
    rcases (I.spec n).1 with a|a
    · rw [a,join_val_zero_left]; exact ih
    · right; rw [a,join_val_one_left]

theorem union_code_mean_aux {j : TreeN} (l : List (Coded j)) (B : Coded j) :
    Mean (fun n=>B.f n*unionCode l n) (unionLength (l.map Coded.interval) B.interval) := by
  induction l generalizing B with
  | nil =>
    have h:=Mean.const (𝟘 : F)
    exact h.congr (fun n=>by change 𝟘=B.f n*𝟘; rw [mul_zero])
  | cons I l ih =>
    have hI:=arbitrary_interval_mean (B.inter I).interval j (B.inter I).f (B.inter I).spec
    have hB:=ih B
    have hBI:=ih (B.inter I)
    have m:=(hI.plus hB).plus hBI.negate
    apply m.congr
    intro n
    change B.f n*I.f n+B.f n*unionCode l n+ -((B.f n*I.f n)*unionCode l n)=
      B.f n*joinVal (I.f n) (unionCode l n)
    rw [joinVal,left_distrib,left_distrib,mul_neg,mul_assoc]

theorem union_code_mean {j : TreeN} (l : List (Coded j)) :
    Mean (unionCode l) (unionLength (l.map Coded.interval) Interval.unit) := by
  apply (union_code_mean_aux l (Coded.unit j)).congr
  intro n
  change (𝟙:F)*unionCode l n=unionCode l n
  rw [one_mul]

end CNNA.PaperEWaiting.FiniteIntervalUnion
