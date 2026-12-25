import D3ActualPauseBand
import TreeAnalysis.Canonicity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWaiting CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualCode
open CNNA.PaperECompletion CNNA.PaperEWaiting.ActualIntervals

namespace CNNA.PaperEWaiting.IntegerGrid

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "cn" => (natCast : TreeN → Q)
local notation "zq" => (TreeQ.ofZ : TreeZ → Q)
local notation "w" => r162SevenQ
local notation "child" => Child (r248Arity o)

def Grid (D : TreeN) (x : Q) : Prop :=
    ∃ z : TreeZ, cn D*x=zq z

theorem grid_zero (D : TreeN) : Grid D 𝟘 := ⟨𝟘,by rw [mul_zero,TreeQ.ofZ_zero]⟩
theorem grid_int (D : TreeN) (z : TreeZ) : Grid D (zq z) :=
  ⟨TreeZ.ofN D*z,by rw [TreeQ.natCast_eq_ofZ,TreeQ.ofZ_mul]⟩
theorem grid_nat (D n : TreeN) : Grid D (cn n) := by
  rw [TreeQ.natCast_eq_ofZ n]
  exact grid_int D _
theorem grid_one (D : TreeN) : Grid D 𝟙 := by
  rw [← TreeQ.ofZ_one]
  exact grid_int D _
theorem grid_add {D : TreeN} {x y : Q} (hx : Grid D x) (hy : Grid D y) : Grid D (x+y) := by
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  exact ⟨a+b,by rw [left_distrib,ha,hb,TreeQ.ofZ_add]⟩

theorem grid_neg {D : TreeN} {x : Q} (hx : Grid D x) : Grid D (-x) := by
  obtain ⟨a,ha⟩:=hx
  exact ⟨-a,by rw [mul_neg,ha,TreeQ.ofZ_neg]⟩

theorem grid_mul {D E : TreeN} {x y : Q} (hx : Grid D x) (hy : Grid E y) : Grid (D*E) (x*y) := by
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  exact ⟨a*b,by rw [natCast_mul,← mul_mul_mul_comm,ha,hb,TreeQ.ofZ_mul]⟩

theorem grid_pad {D : TreeN} {x : Q} (hx : Grid D x) (E : TreeN) : Grid (E*D) x := by
  obtain ⟨a,ha⟩:=hx
  exact ⟨TreeZ.ofN E*a,by rw [natCast_mul,mul_assoc,ha,TreeQ.natCast_eq_ofZ E,TreeQ.ofZ_mul]⟩

theorem grid_times_nat {D : TreeN} {x : Q} (hx : Grid D x) (n : TreeN) : Grid D (cn n*x) := by
  obtain ⟨a,ha⟩:=hx
  exact ⟨TreeZ.ofN n*a,by rw [mul_left_comm,ha,TreeQ.natCast_eq_ofZ n,TreeQ.ofZ_mul]⟩

theorem grid_sign (D : TreeN) (i : Bool) (q : Q) (hq : Grid D q) : Grid D (sign i q) := by
  cases i
  · exact hq
  · exact grid_neg hq

theorem rational_grid (x : Q) : ∃ D : TreeN, T o D ∧ Grid D x := by
  obtain ⟨f,hf⟩:=TreeQ.exists_ofF x
  exact ⟨f.den,f.pos,f.num,by rw [hf,TreeQ.natCast_eq_ofZ,TreeQ.ofZ_den_mul_ofF]⟩

theorem list_grid (xs : List Q) : ∃ D : TreeN, T o D ∧ ∀ x : Q, x∈xs → Grid D x := by
  induction xs with
  | nil => exact ⟨u,TreeN.zero_lt_succ _,fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    obtain ⟨D,hD,hx⟩:=rational_grid x
    obtain ⟨E,hE,hs⟩:=ih
    refine ⟨D*E,TreeN.mul_pos hD hE,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · rw [e,TreeN.mul_comm]
      exact grid_pad hx E
    · exact grid_pad (hs y e) D

def denomPow (D : TreeN) : TreeN → TreeN
  | [] => u
  | _::k => D*denomPow D k

theorem denomPow_pos {D : TreeN} (hD : T o D) (k : TreeN) : T o (denomPow D k) := by
  induction k with
  | nil => exact TreeN.zero_lt_succ _
  | cons a k ih =>
    cases a
    exact TreeN.mul_pos hD ih

theorem denomPow_eval (D k : TreeN) : TreeR.natR (denomPow D k)=(amplifier (TreeR.natR D) k : F) := by
  induction k with
  | nil => exact TreeR.natR_one
  | cons a k ih =>
    cases a
    change TreeR.natR (D*denomPow D k)=TreeR.natR D*amplifier (TreeR.natR D) k
    rw [TreeR.natR_mul,ih]

theorem orbit_grid (D : TreeN) (hA : Grid D phaseC) (hB : Grid D quarterQ)
    (hC : Grid D (quarterQ*w)) (k : TreeN) :
    Grid (denomPow D k) (phaseOrbit k).1 ∧ Grid (denomPow D k) (phaseOrbit k).2 := by
  induction k with
  | nil => exact ⟨grid_one u,grid_zero u⟩
  | cons a k ih =>
    cases a
    change Grid (D*denomPow D k) (phaseC*(phaseOrbit k).1 + -(quarterQ*w*(phaseOrbit k).2)) ∧
      Grid (D*denomPow D k) (quarterQ*(phaseOrbit k).1+phaseC*(phaseOrbit k).2)
    exact ⟨grid_add (grid_mul hA ih.1) (grid_neg (grid_mul hC ih.2)),
        grid_add (grid_mul hB ih.1) (grid_mul hA ih.2)⟩

def CoeffGrid (D : TreeN) : Prop :=
    Grid D phaseC ∧ Grid D quarterQ ∧ Grid D (quarterQ*w) ∧
    Grid D halfQ ∧ Grid D coeff ∧
    ∀ e : Bool, Grid D (share e*halfQ) ∧ Grid D (halfQ*share e + -quarterQ)

theorem common_coeff_grid : ∃ D : TreeN, T u D ∧ CoeffGrid D := by
  let xs : List Q := [phaseC,quarterQ,quarterQ*w,halfQ,coeff,share false*halfQ,
    share true*halfQ,halfQ*share false + -quarterQ,halfQ*share true + -quarterQ]
  obtain ⟨D,hD,h⟩:=list_grid xs
  let E:=TreeN.two*D
  have hbig : T u E := by
    have hh:=TreeN.mul_le_mul_left TreeN.two (TreeN.succ_le_of_lt hD)
    change L (TreeN.two*u) (TreeN.two*D) at hh
    rw [TreeN.mul_one] at hh
    exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hh
  have h' : ∀ x : Q, x∈xs → Grid E x := fun x hx => grid_pad (h x hx) TreeN.two
  refine ⟨E,hbig,h' _ (List.Mem.head _),h' _ (List.Mem.tail _ (List.Mem.head _)),
    h' _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
    h' _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    h' _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),?_⟩
  intro e
  cases e
  · constructor
    · apply h'
      simp only [xs,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))
    · apply h'
      simp only [xs,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))))
  · constructor
    · apply h'
      simp only [xs,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))
    · apply h'
      simp only [xs,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))))))

theorem actual_input_grid (j : child) (D : TreeN) (h : CoeffGrid D)
    (i e : Bool) (k : TreeN) :
    Grid (denomPow D (s (k+k))) (input i e k).1 ∧
      Grid (denomPow D (s (k+k))) (input i e k).2 := by
  obtain ⟨hA,hB,hC,hH,hcoeff,hE⟩:=h
  obtain ⟨hx,hy⟩:=orbit_grid D hA hB hC (k+k)
  have hp:=actual_profile j i e k
  dsimp only at hp
  rw [hp]
  change Grid (D*denomPow D (k+k)) (cn k*halfQ+share e*halfQ) ∧
    Grid (D*denomPow D (k+k)) (sign i (-coeff+coeff*C k+(halfQ*share e+ -quarterQ)*Y k))
  have hpad : ∀ x : Q, Grid D x → Grid (D*denomPow D (k+k)) x := by
    intro x hx
    rw [TreeN.mul_comm]
    exact grid_pad hx _
  exact ⟨hpad _ (grid_add (grid_times_nat hH k) (hE e).1),
    grid_sign _ i _ (grid_add (grid_add (hpad _ (grid_neg hcoeff))
      (grid_mul hcoeff hx)) (grid_mul (hE e).2 hy))⟩


theorem eval_injective (a b : Quad) (h : eval a=eval b) : a=b := by
  have he : eval (qadd a (qneg b))=𝟘 := by
    rw [eval_add,eval_neg,h,add_neg_cancel]
  obtain ⟨hx,hy⟩:=eval_injective_zero _ _ he
  apply Prod.ext
  · exact eq_of_add_neg_eq_zero hx
  · exact eq_of_add_neg_eq_zero hy

theorem book_eq (i e : Bool) (k : TreeN) :
    (book i e k).2 = ((input i e k).1 + -cn (book i e k).1,(input i e k).2) := by
  apply eval_injective
  have h:=ledger i e k
  have he:=congrArg (fun x : F => x+ -TreeR.natR (book i e k).1) h
  change ofQ (cn (book i e k).1)+eval (book i e k).2=eval (input i e k) at h
  change (ofQ (cn (book i e k).1)+eval (book i e k).2)+ -ofQ (cn (book i e k).1)=
     eval (input i e k)+ -ofQ (cn (book i e k).1) at he
  rw [add_right_comm,add_neg_cancel,zero_add] at he
  rw [he]
  unfold eval
  dsimp only
  rw [ofQ_add,ofQ_neg,add_right_comm]

theorem actual_excess_grid (j : child) (D : TreeN) (h : CoeffGrid D)
    (i e : Bool) (k : TreeN) :
    Grid (denomPow D (s (k+k))) (excessQ i e k).1 ∧
      Grid (denomPow D (s (k+k))) (excessQ i e k).2 := by
  unfold excessQ
  cases hs : starts i e k with
  | false =>
    rw [ite_eq_right (by decide : ¬ false=true)]
    exact ⟨grid_zero _,grid_zero _⟩
  | true =>
    rw [ite_eq_left rfl,book_eq]
    obtain ⟨hx,hy⟩:=actual_input_grid j D h i e k
    exact ⟨grid_add hx (grid_neg (grid_nat _ _)),hy⟩

end CNNA.PaperEWaiting.IntegerGrid
