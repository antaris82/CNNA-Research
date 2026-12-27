import Phase3_0271.D3FiniteIntervalUnion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ArcIntervals CNNA.PaperEWaiting.RealLattice CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEWaiting.FiniteIntervalUnion CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.FiniteUnionBounds

local notation "F" => TreeR QStar
local notation "H" => c109Half
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

theorem interval_near_self (I : Interval) (ε : F) (h : 𝟘≤ε) : IntervalNear I I ε :=
  ⟨near_self _ _ h,near_self _ _ h⟩

theorem interval_near_symm {I J : Interval} {e : F} (h : IntervalNear I J e) : IntervalNear J I e :=
  ⟨near_symm h.1,near_symm h.2⟩

theorem inter_near {I J A B : Interval} {e : F} (h : IntervalNear I J e) (g : IntervalNear A B e)
    : IntervalNear (Interval.inter I A) (Interval.inter J B) e :=
  ⟨near_max h.1 g.1,near_min h.2 g.2⟩

theorem length_near {I J : Interval} {e : F} (h : IntervalNear I J e) (he : 𝟘≤e) :
    Near I.length J.length (e+e) :=
  near_max (near_sub h.2 h.1) (near_self 𝟘 _ (by
    have r:=TreeR.add_le_add he he
    rwa [zero_add] at r))

inductive ListsNear (e : F) : List Interval→List Interval→Prop
  | nil : ListsNear e [] []
  | cons {I J : Interval} {l m : List Interval} : IntervalNear I J e → ListsNear e l m → ListsNear e (I::l) (J::m)

def err : List Interval→F→F
  | [],_ => 𝟘
  | _::l,e => (e+e)+err l e+err l e

theorem err_mono (l : List Interval) {e d : F} (h : e≤d) : err l e≤err l d := by
  induction l with
  | nil => exact TreeR.le_refl _
  | cons I l ih =>
    exact TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add h h) ih) ih

theorem union_near {e : F} {l m : List Interval} (h : ListsNear e l m) (he : 𝟘≤e) (I J : Interval)
    (hI : IntervalNear I J e) : Near (unionLength l I) (unionLength m J) (err l e) := by
  induction h generalizing I J with
  | nil => exact near_self _ _ (TreeR.le_refl _)
  | @cons A B l m hA hL ih =>
    have hAB:=inter_near hI hA
    have h1:=length_near hAB he
    have h2:=ih I J hI
    have h3:=ih (Interval.inter I A) (Interval.inter J B) hAB
    exact near_sub (near_add h1 h2) h3

theorem small_err (l : List Interval) (δ : F) (hd : 𝟘<δ) : ∃ e : F, 𝟘<e ∧ err l e≤δ := by
  induction l generalizing δ with
  | nil => exact ⟨δ,hd,TreeR.le_of_lt hd⟩
  | cons I l ih =>
    let η:=H*(H*δ)
    have hη:𝟘<η:=TreeR.mul_pos c109_half_pos (TreeR.mul_pos c109_half_pos hd)
    obtain ⟨e0,he0,hE⟩:=ih η hη
    obtain ⟨e,he,he0',heη⟩:=smaller he0 hη
    have h1:=TreeR.le_trans (err_mono l (TreeR.le_of_lt he0')) hE
    have h2:=TreeR.le_of_lt heη
    refine ⟨e,he,?_⟩
    have t:=TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add h2 h2) h1) h1
    rw [add_assoc (η+η),half_split (H*δ),half_split] at t
    exact t

def anyInterior : List Interval→F→Prop
  | [],_ => False
  | I::l,x => I.interior x ∨ anyInterior l x

def anyClosure : List Interval→F→Prop
  | [],_ => False
  | I::l,x => I.closure x ∨ anyClosure l x

theorem union_bracket (j : TreeN) (l : List Interval) (e : F) (he : 𝟘<e) :
    ∃ lo hi : List (Coded j),
      ListsNear e (l.map Interval.normalized) (lo.map Coded.interval) ∧
      ListsNear e (l.map Interval.normalized) (hi.map Coded.interval) ∧
      (∀ n, unionCode lo n=𝟙 → anyInterior l (phaseAt j n)) ∧
      (∀ n, anyClosure l (phaseAt j n) → unionCode hi n=𝟙) := by
  induction l with
  | nil =>
    exact ⟨[],[],ListsNear.nil,ListsNear.nil,
      (fun _ h=>by change (𝟘:F)=𝟙 at h; exact TreeR.lt_irrefl _ (h ▸ TreeR.zero_lt_one)),fun _ h=>False.elim h⟩
  | cons I l ih =>
    obtain ⟨lo,hi,hlo,hhi,hls,hhs⟩:=ih
    obtain ⟨A,hA,hB⟩:=bracket_near I.normalized j e he (normalized_ordered I)
    let L : Coded j:=⟨A.lower,A.lo,A.loCode⟩
    let U : Coded j:=⟨A.upper,A.hi,A.hiCode⟩
    refine ⟨L::lo,U::hi,ListsNear.cons (interval_near_symm hA) hlo,
      ListsNear.cons (interval_near_symm hB) hhi,?_,?_⟩
    · intro n h
      change joinVal (A.lo n) (unionCode lo n)=𝟙 at h
      change I.interior (phaseAt j n) ∨ anyInterior l (phaseAt j n)
      rcases (A.loCode n).1 with z|z
      · rw [z,join_val_zero_left] at h
        exact Or.inr (hls n h)
      · exact Or.inl ((normalized_interior I _).1 (A.loStrong n z))
    · intro n h
      change I.closure (phaseAt j n) ∨ anyClosure l (phaseAt j n) at h
      change joinVal (A.hi n) (unionCode hi n)=𝟙
      rcases h with z|z
      · rw [A.hiStrong n (normalized_closure I _ z),join_val_one_left]
      · rw [hhs n z,join_val_one_right]

def unionMeasure (l : List Interval) : F := unionLength (l.map Interval.normalized) Interval.unit

theorem arbitrary_union_mean_nn (j : TreeN) (l : List Interval) (f : TreeN→F)
    (h : ∀ n, (f n=𝟘 ∨ f n=𝟙) ∧ (f n=𝟙 → ¬¬anyClosure l (phaseAt j n)) ∧
      (anyInterior l (phaseAt j n) → f n=𝟙)) :
    Mean f (unionMeasure l) := by
  apply arc_mean
  intro δ hd
  obtain ⟨e,he,hE⟩:=small_err (l.map Interval.normalized) δ hd
  obtain ⟨lo,hi,hL,hU,hlo,hhi⟩:=union_bracket j l e he
  have hbase:=interval_near_self Interval.unit e (TreeR.le_of_lt he)
  have h1:=union_near hL (TreeR.le_of_lt he) _ _ hbase
  have h2:=union_near hU (TreeR.le_of_lt he) _ _ hbase
  refine ⟨unionCode lo,unionCode hi,unionLength (lo.map Coded.interval) Interval.unit,
    unionLength (hi.map Coded.interval) Interval.unit,union_code_mean lo,union_code_mean hi,?_,
    TreeR.le_trans h1.1 (TreeR.add_le_add_left _ hE),
    TreeR.le_trans h2.2 (TreeR.add_le_add_left _ hE)⟩
  intro n
  constructor
  · rcases union_bit lo n with z|z
    · rw [z]
      rcases (h n).1 with w|w
      · rw [w]; exact TreeR.le_refl _
      · rw [w]; exact TreeR.le_of_lt TreeR.zero_lt_one
    · rw [z,(h n).2.2 (hlo n z)]
      exact TreeR.le_refl _
  · rcases (h n).1 with z|z
    · rw [z]
      rcases union_bit hi n with w|w
      · rw [w]; exact TreeR.le_refl _
      · rw [w]; exact TreeR.le_of_lt TreeR.zero_lt_one
    · rcases union_bit hi n with w|w
      · exact False.elim ((h n).2.1 z (fun hc=>by
          have e:=w.symm.trans (hhi n hc)
          exact TreeR.lt_irrefl _ (e ▸ TreeR.zero_lt_one)))
      · rw [z,w]; exact TreeR.le_refl _

theorem arbitrary_union_mean (j : TreeN) (l : List Interval) (f : TreeN→F)
    (h : ∀ n, (f n=𝟘 ∨ f n=𝟙) ∧ (f n=𝟙 → anyClosure l (phaseAt j n)) ∧
      (anyInterior l (phaseAt j n) → f n=𝟙)) :
    Mean f (unionMeasure l) :=
  arbitrary_union_mean_nn j l f (fun n => ⟨(h n).1,fun z hn=>hn ((h n).2.1 z),(h n).2.2⟩)

end CNNA.PaperEWaiting.FiniteUnionBounds
