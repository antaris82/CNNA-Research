import D2.Scalar

open Std Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Lean.Grind.Semiring.natCast
namespace CNNA.D2

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

attribute [local instance] decEqFromOrder decLtFromOrder

def chord (c : R → R) (u : R) := 2-2*c u

def inscribed (c : R → R) : Nat → R → R
    | 0, u => chord c u
    | j+1, u => 4 * inscribed c j (u/2)

structure Circle (R : Type) [Field R] [LE R] [LT R] where
    pi : R
    pi_pos : 0 < pi
    cos : R → R
    zero : cos 0 = 1
    mono : ∀ {u v}, 0 ≤ u → u ≤ v → v ≤ pi → cos v ≤ cos u
    quadrant : ∀ {u}, 0 ≤ u → 2*u ≤ pi → 0 ≤ cos u
    addition : ∀ a b, cos (a+b) + cos (a-b) = 2*cos a*cos b
    arc_upper : ∀ {u}, 0 ≤ u → u ≤ pi → ∀ j, inscribed cos j u ≤ u*u
    arc_least : ∀ {u}, 0 ≤ u → u ≤ pi → ∀ b, (∀ j, inscribed cos j u ≤ b) → u*u ≤ b

variable (C : Circle R)

theorem chord_mono {u v : R} (p : 0 ≤ u) (q : u ≤ v) (r : v ≤ C.pi) :
        chord C.cos u ≤ chord C.cos v := by
    have := C.mono p q r
    unfold chord
    (refine proveDec (fun hcontra => ?_); grind)

theorem chord_nonneg {u : R} (p : 0 ≤ u) (q : u ≤ C.pi) : 0 ≤ chord C.cos u := by
    have h := chord_mono C (u := 0) (by (refine proveDec (fun hcontra => ?_); grind)) p q
    unfold chord at h ⊢
    rw [C.zero] at h
    (refine proveDec (fun hcontra => ?_); grind)

theorem chord_bounds {u : R} (p : 0 ≤ u) (q : u ≤ C.pi) :
        chord C.cos u ≤ u*u ∧ u*u ≤ chord C.cos u + (u*u)*(u*u) := by
    refine ⟨C.arc_upper p q 0, C.arc_least p q _ ?_⟩
    intro j
    induction j generalizing u with
    | zero =>
        change chord C.cos u ≤ _
        have := sq (u*u)
        (refine proveDec (fun hcontra => ?_); grind)
    | succ j ih =>
        let a := u/2
        have ha : a*2=u := div_cancel (by (refine proveDec (fun hcontra => ?_); grind)) u
        have pa : 0 ≤ a := by (refine proveDec (fun hcontra => ?_); grind)
        have qa : a ≤ C.pi := by (refine proveDec (fun hcontra => ?_); grind)
        have add := C.addition a a
        rw [show a+a=u by (refine proveDec (fun hcontra => ?_); grind), show a-a=0 by (refine proveDec (fun hcontra => ?_); grind), C.zero] at add
        have e : 4*chord C.cos a = chord C.cos u + chord C.cos a*chord C.cos a := by
            unfold chord
            rw [show C.cos u = 2*C.cos a*C.cos a-1 by (refine proveDec (fun hcontra => ?_); grind)]
            (refine proveDec (fun hcontra => ?_); grind)
        have h : chord C.cos a ≤ a*a := C.arc_upper pa qa 0
        have g := chord_nonneg C pa qa
        have b := prod_order g h g h
        have r := ih pa qa
        have four : (u*u)*(u*u) = 16*((a*a)*(a*a)) := by rw [← ha]; (refine proveDec (fun hcontra => ?_); grind)
        have := sq (a*a)
        change 4*inscribed C.cos j a ≤ _
        (refine proveDec (fun hcontra => ?_); grind)

theorem exchange {x m y : R} (p : 0 ≤ x) (q : x ≤ m) (r : m ≤ y) (s : x+y ≤ C.pi) :
        chord C.cos m + chord C.cos (x+y-m) ≤ chord C.cos x + chord C.cos y := by
    let a := (x+y)/2
    let b := (y-x)/2
    have ha : a*2=x+y := div_cancel (by (refine proveDec (fun hcontra => ?_); grind)) _
    have hb : b*2=y-x := div_cancel (by (refine proveDec (fun hcontra => ?_); grind)) _
    have pa := C.quadrant (u := a) (by (refine proveDec (fun hcontra => ?_); grind)) (by (refine proveDec (fun hcontra => ?_); grind))
    have pb : b ≤ C.pi := by (refine proveDec (fun hcontra => ?_); grind)
    have m1 := mag_bounds (m-a)
    have m2 : mag (m-a) ≤ b := by apply mag_le <;> (refine proveDec (fun hcontra => ?_); grind)
    have l := C.mono m1.2.2 m2 pb
    have prod := scaleL l pa
    have hi := C.addition a b
    rw [show a+b=y by (refine proveDec (fun hcontra => ?_); grind), show a-b=x by (refine proveDec (fun hcontra => ?_); grind)] at hi
    have lo := C.addition a (mag (m-a))
    have low : C.cos m + C.cos (x+y-m) = 2*C.cos a*C.cos (mag (m-a)) := by
        rw [← lo]
        unfold mag
        split
        · rw [show a + -(m-a)=x+y-m by (refine proveDec (fun hcontra => ?_); grind), show a - -(m-a)=m by (refine proveDec (fun hcontra => ?_); grind)]
          (refine proveDec (fun hcontra => ?_); grind)
        · rw [show a+(m-a)=m by (refine proveDec (fun hcontra => ?_); grind), show a-(m-a)=x+y-m by (refine proveDec (fun hcontra => ?_); grind)]
    rw [Semiring.mul_assoc (2:R) (C.cos a)] at hi low
    unfold chord
    (refine proveDec (fun hcontra => ?_); grind)

inductive Chain (C : Circle R) : Nat → R → R → Prop where
    | empty : Chain C 0 0 0
    | step {n : Nat} {u k x : R} : 0 ≤ x → Chain C n u k →
        Chain C (n+1) (x+u) (chord C.cos x+k)

theorem chain_pos {n : Nat} {u k : R} (h : Chain C n u k) : 0 ≤ u := by
    induction h with
    | empty => exact Std.le_refl _
    | step hp _ ih => (refine proveDec (fun hcontra => ?_); grind)

theorem extract_step {n : Nat} {u k : R} (h : Chain C n u k) (a m : R)
        (lt : (n:R)*(a*m) < a*u) :
        ∃ x v w, 0 ≤ x ∧ a*m ≤ a*x ∧ u=x+v ∧ k=chord C.cos x+w ∧
            Chain C (n-1) v w := by
    induction h with
    | empty =>
        exfalso
        rw [Semiring.natCast_zero] at lt
        (refine proveDec (fun hcontra => ?_); grind)
    | @step n u k x hx hs ih =>
        rcases le_total (a := a*m) (b := a*x) with good | bad
        · exact ⟨x,u,k,hx,good,rfl,rfl,hs⟩
        · rw [Semiring.natCast_succ,
              show ((n:R)+1)*(a*m)=(n:R)*(a*m)+a*m by (refine proveDec (fun hcontra => ?_); grind),
              show a*(x+u)=a*x+a*u by (refine proveDec (fun hcontra => ?_); grind)] at lt
          have sub : (n:R)*(a*m)<a*u := by (refine proveDec (fun hcontra => ?_); grind)
          obtain ⟨y,v,w,hy,gy,eu,ek,rest⟩ := ih sub
          have ne : n ≠ 0 := by
              intro e
              subst n
              cases hs
              rw [Semiring.natCast_zero] at sub
              (refine proveDec (fun hcontra => ?_); grind)
          have eq : n-1+1=n := by omega
          have ins := Chain.step hx rest
          rw [eq] at ins
          exact ⟨y,x+v,chord C.cos x+w,hy,gy,by (refine proveDec (fun hcontra => ?_); grind),by (refine proveDec (fun hcontra => ?_); grind),ins⟩

theorem peel {n j : Nat} {u k : R} (h : Chain C n u k) (e : n=j+1) :
        ∃ v w x, 0 ≤ x ∧ Chain C j v w ∧ u=x+v ∧ k=chord C.cos x+w := by
    cases h with
    | empty => omega
    | @step i v w x hx hs =>
        have p : i=j := Nat.succ.inj e
        subst i
        exact ⟨v,w,x,hx,hs,rfl,rfl⟩

theorem equal_steps {n : Nat} {u k m : R} (h : Chain C n u k) (hm : 0 ≤ m)
        (ht : u ≤ C.pi) (eq : u=(n:R)*m) :
        (n:R)*chord C.cos m ≤ k := by
    induction n generalizing u k with
    | zero =>
        cases h
        rw [Semiring.natCast_zero]
        (refine proveDec (fun hcontra => ?_); grind)
    | succ n ih =>
        obtain ⟨v,w,x,hx,hs,eu,ek⟩ := peel C (j := n) h rfl
        subst eu
        subst ek
        rw [Semiring.natCast_succ, show ((n:R)+1)*m=(n:R)*m+m by (refine proveDec (fun hcontra => ?_); grind)] at eq
        rw [Semiring.natCast_succ,
            show ((n:R)+1)*chord C.cos m=(n:R)*chord C.cos m+chord C.cos m by (refine proveDec (fun hcontra => ?_); grind)]
        have next : x ≠ m → ∀ y b c, 0 ≤ y → v=y+b → w=chord C.cos y+c →
                Chain C (n-1) b c →
                (x ≤ m ∧ m ≤ y ∨ y ≤ m ∧ m ≤ x) →
                (n:R)*chord C.cos m+chord C.cos m ≤ chord C.cos x+w := by
            intro hxm y b c hy ev ew rest alt
            have ne : n ≠ 0 := by
                intro z
                subst n
                cases hs
                rw [Semiring.natCast_zero] at eq
                (refine proveDec (fun hcontra => ?_); grind)
            have nb := chain_pos C rest
            have uu : x+y ≤ C.pi := by (refine proveDec (fun hcontra => ?_); grind)
            have hpair : chord C.cos m+chord C.cos (x+y-m) ≤ chord C.cos x+chord C.cos y := by
                rcases alt with a | a
                · exact exchange C hx a.1 a.2 uu
                · have g := exchange C hy a.1 a.2 (by (refine proveDec (fun hcontra => ?_); grind))
                  rw [show y+x-m=x+y-m by (refine proveDec (fun hcontra => ?_); grind)] at g
                  (refine proveDec (fun hcontra => ?_); grind)
            have ins := Chain.step (x := x+y-m) (by (refine proveDec (fun hcontra => ?_); grind)) rest
            rw [show n-1+1=n by omega] at ins
            have step := ih ins (by (refine proveDec (fun hcontra => ?_); grind)) (by (refine proveDec (fun hcontra => ?_); grind))
            (refine proveDec (fun hcontra => ?_); grind)
        rcases tri x m with xm | xm | xm
        · have l : (n:R)*(1*m)<1*v := by (refine proveDec (fun hcontra => ?_); grind)
          obtain ⟨y,b,c,hy,g,ev,ew,rest⟩ := extract_step C hs 1 m l
          exact next (by (refine proveDec (fun hcontra => ?_); grind)) y b c hy ev ew rest (by (refine proveDec (fun hcontra => ?_); grind))
        · have a := ih hs (by (refine proveDec (fun hcontra => ?_); grind)) (by (refine proveDec (fun hcontra => ?_); grind))
          (refine proveDec (fun hcontra => ?_); grind)
        · have l : (n:R)*(-1*m)< -1*v := by
              rw [show (n:R)*(-1*m) = -((n:R)*m) by (refine proveDec (fun hcontra => ?_); grind)]
              (refine proveDec (fun hcontra => ?_); grind)
          obtain ⟨y,b,c,hy,g,ev,ew,rest⟩ := extract_step C hs (-1) m l
          exact next (by (refine proveDec (fun hcontra => ?_); grind)) y b c hy ev ew rest (by (refine proveDec (fun hcontra => ?_); grind))

end CNNA.D2
