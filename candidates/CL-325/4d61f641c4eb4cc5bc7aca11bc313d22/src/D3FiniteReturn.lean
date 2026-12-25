import D3FinitePause
import D3PhaseLipschitz

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperEWaiting CNNA.PaperEWaiting.PhaseLipschitz
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyLocal
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.FiniteReturn

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

def skip (j k : TreeN) : TreeN := if T k j then k else s k

theorem skip_ne (j k : TreeN) : skip j k ≠ j := by
  unfold skip
  split
  · intro h
    rename_i hk
    rw [h] at hk
    exact TreeN.lt_irrefl _ hk
  · intro h
    rename_i hk
    exact hk (h ▸ TreeN.lt_succ_self k)

theorem skip_lt {j k n : TreeN} (hk : T k n) : T (skip j k) (s n) := by
  unfold skip
  split
  · exact TreeN.lt_trans hk (TreeN.lt_succ_self _)
  · exact TreeN.PathLT.succ_lt _ _ hk

theorem skip_injective (j : TreeN) {k l : TreeN} (h : skip j k=skip j l) : k=l := by
  unfold skip at h
  split at h <;> split at h
  · exact h
  · rename_i hk hl
    have hkn:=TreeN.lt_trans (TreeN.lt_succ_self l) (h ▸ hk)
    exact False.elim (hl hkn)
  · rename_i hk hl
    have hkn:=TreeN.lt_trans (TreeN.lt_succ_self k) (h.symm ▸ hl)
    exact False.elim (hk hkn)
  · exact TreeN.succ_injective h

theorem finite_pigeonhole {X : Type} (xs : List X) (R : TreeN → X → Prop)
    (cover : ∀ k, T k (s (countL xs)) → ∃ x, InL x xs ∧ R k x) :
    ¬¬∃ k l x, T k (s (countL xs)) ∧ T l (s (countL xs)) ∧ k≠l ∧
      InL x xs ∧ R k x ∧ R l x := by
  induction xs generalizing R with
  | nil =>
    obtain ⟨x,hx,_⟩:=cover o (TreeN.zero_lt_succ _)
    exact False.elim hx
  | cons x xs ih =>
    intro no
    have hn : ∀ k l y, T k (s (s (countL xs))) → T l (s (s (countL xs))) →
        InL y (x::xs) → R k y → R l y → k=l := by
      intro k l y hk hl hy h1 h2
      cases TreeN.decEq k l with
      | isTrue h => exact h
      | isFalse h => exact False.elim (no ⟨k,l,y,hk,hl,h,hy,h1,h2⟩)
    have em : ¬¬ ((∃ k, T k (s (s (countL xs))) ∧ R k x) ∨
        ¬∃ k, T k (s (s (countL xs))) ∧ R k x) :=
      fun h => h (Or.inr (fun p => h (Or.inl p)))
    apply em
    intro choice
    rcases choice with ⟨j,hj,hjx⟩|hnx
    · have cover' : ∀ k, T k (s (countL xs)) → ∃ y, InL y xs ∧ R (skip j k) y := by
        intro k hk
        obtain ⟨y,hy,hr⟩:=cover (skip j k) (skip_lt hk)
        rcases hy with rfl|hy
        · exact False.elim (skip_ne j k (hn _ _ y (skip_lt hk) hj (Or.inl rfl) hr hjx))
        · exact ⟨y,hy,hr⟩
      apply ih (fun k y => R (skip j k) y) cover'
      rintro ⟨k,l,y,hk,hl,he,hy,hr,hr'⟩
      exact he (skip_injective j (hn _ _ y (skip_lt hk) (skip_lt hl) (Or.inr hy) hr hr'))
    · have cover' : ∀ k, T k (s (countL xs)) → ∃ y, InL y xs ∧ R k y := by
        intro k hk
        have hk':=TreeN.lt_trans hk (TreeN.lt_succ_self _)
        obtain ⟨y,hy,hr⟩:=cover k hk'
        rcases hy with rfl|hy
        · exact False.elim (hnx ⟨k,hk',hr⟩)
        · exact ⟨y,hy,hr⟩
      apply ih R cover'
      rintro ⟨k,l,y,hk,hl,he,hy,hr,hr'⟩
      exact he (hn _ _ y (TreeN.lt_trans hk (TreeN.lt_succ_self _))
        (TreeN.lt_trans hl (TreeN.lt_succ_self _)) (Or.inr hy) hr hr')


def ranks : TreeN → List TreeN
  | [] => []
  | _::n => n::ranks n

theorem ranks_count (n : TreeN) : countL (ranks n)=n := by
  induction n with
  | nil => rfl
  | cons i n ih =>
    cases i
    change s (countL (ranks n))=s n
    rw [ih]

def InBin (x : F) (k : TreeN) : Prop :=
    num k ≤ x ∧ x ≤ num (s k)+𝟙

private theorem num_next (k : TreeN) : num (s k)=num k+𝟙 := by
  rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]

theorem bin_cover (n : TreeN) (hn : T o n) (x : F) (hx : 𝟘≤x)
    (hu : x≤num n+𝟙) : ∃ k, InL k (ranks n) ∧ InBin x k := by
  induction n with
  | nil => exact False.elim (TreeN.lt_irrefl _ hn)
  | cons i n ih =>
    cases i
    cases n with
    | nil => exact ⟨o,Or.inl rfl,by rw [TreeR.natR_zero]; exact hx,hu⟩
    | cons i n =>
      cases i
      have hp : num (s n) < num (s n)+𝟙 := above TreeR.zero_lt_one
      rcases TreeR.lt_cotrans x hp with h|h
      · exact ⟨s n,Or.inl rfl,TreeR.le_of_lt h,hu⟩
      · obtain ⟨k,hk,hb⟩:=ih (TreeN.zero_lt_succ _) (TreeR.le_of_lt h)
        exact ⟨k,Or.inr hk,hb⟩

theorem same_bin {x y : F} {k : TreeN} (hx : InBin x k) (hy : InBin y k) :
    Tiny (y+ -x) (𝟙+𝟙) := by
  have hx2:=hx.2
  have hy2:=hy.2
  rw [num_next,add_assoc] at hx2 hy2
  have a:=TreeR.le_trans hy2 (TreeR.add_le_add_right (𝟙+𝟙) hx.1)
  have b:=TreeR.le_trans hx2 (TreeR.add_le_add_right (𝟙+𝟙) hy.1)
  have a':=TreeR.add_le_add_right (-x) a
  rw [add_right_comm x,add_neg_cancel,zero_add] at a'
  have b':=TreeR.add_le_add_right (-y) b
  rw [add_right_comm y,add_neg_cancel,zero_add] at b'
  have c:=TreeR.neg_le_neg b'
  change -(𝟙+𝟙) ≤ -(x + -y) at c
  rw [neg_add x,neg_neg,add_comm (-x)] at c
  exact ⟨c,a'⟩

private theorem pair_add (a t : TreeN) : (a+t)+(a+t)=(a+a)+(t+t) := by
  rw [TreeN.add_assoc,TreeN.add_left_comm t a,← TreeN.add_assoc]

theorem near_return (n : TreeN) (hn : T o n) :
    ¬¬∃ t : TreeN, T o t ∧ L t n ∧
      (num n*D (t+t)≤𝟙+𝟙 ∨ num n*(𝟙+ -D (t+t))≤𝟙+𝟙) := by
  let f := fun k => num n*D (k+k)
  have cf : ∀ k, T k (s (countL (ranks n))) →
      ∃ y, InL y (ranks n) ∧ InBin (f k) y := by
    intro k _
    have h0 : 𝟘≤num n := CNNA.PaperECompletion.num_nonneg _
    have h:=d_range (k+k)
    apply bin_cover n hn (f k) (r84C_mul_nonneg h0 h.1)
    have hu:=TreeR.mul_le_mul_of_nonneg_left h0 h.2
    rw [mul_one] at hu
    exact TreeR.le_trans hu (TreeR.le_of_lt (above TreeR.zero_lt_one))
  intro no
  apply finite_pigeonhole (ranks n) (fun k y => InBin (f k) y) cf
  rintro ⟨k,l,y,hk,hl,he,_,h1,h2⟩
  rw [ranks_count] at hk hl
  have direct : ∀ a t : TreeN, T o t → L (a+t) n →
      Tiny (f (a+t)+ -f a) (𝟙+𝟙) → False := by
    intro a t ht hab hh
    have htn : L t n := TreeN.le_trans (TreeN.le_add_left _ _) hab
    apply no
    refine ⟨t,ht,htn,?_⟩
    have e:=d_add (a+a) (t+t)
    rw [← pair_add] at e
    cases hcarry : CNNA.PaperECarry.carry (a+a) (t+t) with
    | false =>
      rw [hcarry,bit_zero,add_zero] at e
      have eq:=congrArg (fun v : F => v+ -D (a+a)) e
      rw [add_right_comm,add_neg_cancel,zero_add] at eq
      have hEq : num n*D (t+t)=f (a+t)+ -f a := by
        rw [eq,left_distrib,mul_neg]
      exact Or.inl (hEq.symm ▸ hh.2)
    | true =>
      rw [hcarry,bit_one] at e
      have eq' : 𝟙+ -D (t+t)=D (a+a)+ -D ((a+t)+(a+t)) := by
        have t':=congrArg (fun z : F => z+ -D ((a+t)+(a+t))) e
        rw [add_right_comm (D ((a+t)+(a+t))) 𝟙,add_neg_cancel,zero_add] at t'
        have t'':=congrArg (fun z : F => z+ -D (t+t)) t'
        rw [add_right_comm (D (a+a)) (D (t+t)),add_assoc,add_neg_cancel,add_zero] at t''
        exact t''.symm
      have eq'' : num n*(𝟙+ -D (t+t))= -(f (a+t)+ -f a) := by
        rw [eq',left_distrib,mul_neg,neg_add,neg_neg,add_comm]
      exact Or.inr (eq''.symm ▸ hh.negate.2)
  rcases TreeN.le_or_lt k l with h|h
  · obtain ⟨t,e⟩:=TreeN.exists_of_le h
    have ht : T o t := by
      cases t with
      | nil => change l=k+o at e; rw [TreeN.add_zero] at e; exact False.elim (he e.symm)
      | cons i t => exact TreeN.zero_lt_succ _
    exact direct k t ht (e ▸ TreeN.le_of_lt_succ hl) (e ▸ same_bin h1 h2)
  · obtain ⟨t,e⟩:=TreeN.exists_of_le (TreeN.le_of_lt h)
    have ht : T o t := by
      cases t with
      | nil => change k=l+o at e; rw [TreeN.add_zero] at e; exact False.elim (he e)
      | cons i t => exact TreeN.zero_lt_succ _
    exact direct l t ht (e ▸ TreeN.le_of_lt_succ hk) (e ▸ same_bin h2 h1)

end CNNA.PaperEWaiting.FiniteReturn
