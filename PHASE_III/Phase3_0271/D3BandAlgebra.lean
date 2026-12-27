import Phase3_0271.D3LinearBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperELag CNNA.PaperEWaiting CNNA.PaperEWaiting.ClosedIntervalMean
open CNNA.PaperEWaiting.FiniteIntervalUnion CNNA.PaperEWaiting.FiniteUnionBounds
open CNNA.PaperEWaiting.CosineBands CNNA.PaperEWaiting.LinearBands CNNA.PaperEWaiting.ActualIntervals

namespace CNNA.PaperEWaiting.BandAlgebra

local notation "F" => TreeR QStar
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

def interList (I : Interval) : List Interval→List Interval
  | [] => []
  | J::l => Interval.inter I J::interList I l

def crossList : List Interval→List Interval→List Interval
  | [],_ => []
  | I::l,m => interList I m++crossList l m

theorem append_interior (l m : List Interval) (x : F) :
    anyInterior (l++m) x ↔ anyInterior l x ∨ anyInterior m x := by
  induction l with
  | nil => exact ⟨Or.inr,fun h=>h.elim False.elim id⟩
  | cons I l ih =>
    change I.interior x ∨ anyInterior (l++m) x ↔ (I.interior x ∨ anyInterior l x) ∨ anyInterior m x
    rw [ih,or_assoc]

theorem append_closure (l m : List Interval) (x : F) :
    anyClosure (l++m) x ↔ anyClosure l x ∨ anyClosure m x := by
  induction l with
  | nil => exact ⟨Or.inr,fun h=>h.elim False.elim id⟩
  | cons I l ih =>
    change I.closure x ∨ anyClosure (l++m) x ↔ (I.closure x ∨ anyClosure l x) ∨ anyClosure m x
    rw [ih,or_assoc]

theorem interlist_interior (I : Interval) (l : List Interval) (x : F) :
    anyInterior (interList I l) x ↔ I.interior x ∧ anyInterior l x := by
  induction l with
  | nil => exact ⟨False.elim,fun h=>h.2.elim⟩
  | cons J l ih =>
    change (Interval.inter I J).interior x ∨ anyInterior (interList I l) x ↔ I.interior x ∧ (J.interior x ∨ anyInterior l x)
    rw [inter_interior,ih]
    constructor
    · rintro (a|a)
      · exact ⟨a.1,Or.inl a.2⟩
      · exact ⟨a.1,Or.inr a.2⟩
    · rintro ⟨a,b|b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩

theorem interlist_closure (I : Interval) (l : List Interval) (x : F) :
    anyClosure (interList I l) x ↔ I.closure x ∧ anyClosure l x := by
  induction l with
  | nil => exact ⟨False.elim,fun h=>h.2.elim⟩
  | cons J l ih =>
    change (Interval.inter I J).closure x ∨ anyClosure (interList I l) x ↔ I.closure x ∧ (J.closure x ∨ anyClosure l x)
    rw [inter_closure,ih]
    constructor
    · rintro (a|a)
      · exact ⟨a.1,Or.inl a.2⟩
      · exact ⟨a.1,Or.inr a.2⟩
    · rintro ⟨a,b|b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩

theorem cross_interior (l m : List Interval) (x : F) :
    anyInterior (crossList l m) x ↔ anyInterior l x ∧ anyInterior m x := by
  induction l with
  | nil => exact ⟨False.elim,fun h=>h.1.elim⟩
  | cons I l ih =>
    change anyInterior (interList I m++crossList l m) x ↔ (I.interior x ∨ anyInterior l x) ∧ anyInterior m x
    rw [append_interior,interlist_interior,ih]
    constructor
    · rintro (a|a)
      · exact ⟨Or.inl a.1,a.2⟩
      · exact ⟨Or.inr a.1,a.2⟩
    · rintro ⟨a|a,b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩

theorem cross_closure (l m : List Interval) (x : F) :
    anyClosure (crossList l m) x ↔ anyClosure l x ∧ anyClosure m x := by
  induction l with
  | nil => exact ⟨False.elim,fun h=>h.1.elim⟩
  | cons I l ih =>
    change anyClosure (interList I m++crossList l m) x ↔ (I.closure x ∨ anyClosure l x) ∧ anyClosure m x
    rw [append_closure,interlist_closure,ih]
    constructor
    · rintro (a|a)
      · exact ⟨Or.inl a.1,a.2⟩
      · exact ⟨Or.inr a.1,a.2⟩
    · rintro ⟨a|a,b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩

theorem nn_and {P Q : Prop} (hp : ¬¬P) (hq : ¬¬Q) : ¬¬(P∧Q) :=
  fun h => hp (fun p=>hq (fun q=>h ⟨p,q⟩))

theorem nn_map {P Q : Prop} (hp : ¬¬P) (h : P→Q) : ¬¬Q :=
  fun z=>hp (fun p=>z (h p))

theorem nn_bind {P Q : Prop} (hp : ¬¬P) (h : P→¬¬Q) : ¬¬Q :=
  fun z=>hp (fun p=>h p z)

theorem nn_not_and {P Q : Prop} (h : ¬(P∧Q)) : ¬¬(¬P∨¬Q) := by
  intro z
  exact nn_and (fun p=>z (Or.inl p)) (fun q=>z (Or.inr q)) h

structure Band (b : Bool) (P Q : TreeN→Prop) where
  list : List Interval
  inner : ∀ k, anyInterior list (D k) → P k ∧ onHalf b k
  outer : ∀ k, onHalf b k → Q k → ¬¬anyClosure list (D k)

def Band.and {b : Bool} {P Q R S : TreeN→Prop} (A : Band b P Q) (B : Band b R S) :
    Band b (fun k=>P k∧R k) (fun k=>Q k∧S k) :=
  ⟨crossList A.list B.list,fun k h=>by
    obtain ⟨a,c⟩:=(cross_interior _ _ _).1 h
    have x:=A.inner k a
    have y:=B.inner k c
    exact ⟨⟨x.1,y.1⟩,x.2⟩,
    fun k hs h=>nn_map (nn_and (A.outer k hs h.1) (B.outer k hs h.2)) (cross_closure _ _ _).2⟩

def Band.or {b : Bool} {P Q R S : TreeN→Prop} (A : Band b P Q) (B : Band b R S) :
    Band b (fun k=>P k∨R k) (fun k=>Q k∨S k) :=
  ⟨A.list++B.list,fun k h=>by
    rcases (append_interior _ _ _).1 h with z|z
    · have x:=A.inner k z; exact ⟨Or.inl x.1,x.2⟩
    · have x:=B.inner k z; exact ⟨Or.inr x.1,x.2⟩,
    fun k hs h=>by
      rcases h with z|z
      · exact nn_map (A.outer k hs z) (fun a=>(append_closure _ _ _).2 (Or.inl a))
      · exact nn_map (B.outer k hs z) (fun a=>(append_closure _ _ _).2 (Or.inr a))⟩

def Band.map {b : Bool} {P Q R S : TreeN→Prop} (A : Band b P Q)
    (h : ∀ k, onHalf b k → P k → R k) (g : ∀ k, onHalf b k → S k → ¬¬Q k) : Band b R S :=
  ⟨A.list,fun k z=>let a:=A.inner k z; ⟨h k a.2 a.1,a.2⟩,
    fun k hs act=>nn_bind (g k hs act) (A.outer k hs)⟩

def belowBand {b : Bool} {a d : F} (L : LinearPair b a d) :
    Band b (fun k=>a*phaseX k<d) (fun k=>a*phaseX k≤d) :=
  ⟨[L.below],fun k h=>by
    change L.below.interior (D k) ∨ False at h
    exact L.innerBelow k (h.elim id False.elim),
    fun k hs h=>fun hz=>hz (Or.inl (L.outerBelow k hs h))⟩

def aboveBand {b : Bool} {a d : F} (L : LinearPair b a d) :
    Band b (fun k=>d<a*phaseX k) (fun k=>d≤a*phaseX k) :=
  ⟨[L.above],fun k h=>by
    change L.above.interior (D k) ∨ False at h
    exact L.innerAbove k (h.elim id False.elim),
    fun k hs h=>fun hz=>hz (Or.inl (L.outerAbove k hs h))⟩

end CNNA.PaperEWaiting.BandAlgebra
