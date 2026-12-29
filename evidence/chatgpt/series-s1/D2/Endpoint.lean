import D2.Energy
import D2.Arc

open Std Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Lean.Grind.Semiring.natCast
namespace CNNA.D2

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

attribute [local instance] decEqFromOrder decLtFromOrder

def total : List R → R
    | [] => 0
    | a::l => a + total l

def lengthSum : List R → R
    | [] => 0
    | a::l => mag a + lengthSum l

def bill (C : Circle R) : List R → R
    | [] => 0
    | a::l => chord C.cos (mag a) + bill C l

def boundedAngles (C : Circle R) (l : List R) : Prop := ∀ a ∈ l, mag a ≤ C.pi

def endsAt (C : Circle R) (t : R) (l : List R) : Prop :=
    boundedAngles C l ∧
    (total l = t ∨ ∃ j : Nat, total l = t+2*(((j+1:Nat):R)*C.pi) ∨
                                   total l = t-2*(((j+1:Nat):R)*C.pi))

variable (C : Circle R)

theorem triangle (l : List R) : mag (total l) ≤ lengthSum l := by
    induction l with
    | nil => rw [total,lengthSum,mag_zero]; (refine proveDec (fun hcontra => ?_); grind)
    | cons a l ih =>
        rw [total, lengthSum]
        have := mag_add a (total l)
        (refine proveDec (fun hcontra => ?_); grind)

theorem reach {t : R} {l : List R} (ht : mag t ≤ C.pi) (h : endsAt C t l) :
        mag t ≤ lengthSum l := by
    apply le_trans (b := mag (total l)) _ (triangle l)
    rcases h.2 with eq | ⟨j,eq⟩
    · rw [eq]
      (refine proveDec (fun hcontra => ?_); grind)
    · have a := mag_bounds t
      have b := mag_bounds (total l)
      have u := nn (natCast_nonneg (R := R) (a := j)) (Preorder.le_of_lt C.pi_pos)
      have d : (((j+1:Nat):R)*C.pi) = (j:R)*C.pi+C.pi := by
          rw [Semiring.natCast_succ]
          (refine proveDec (fun hcontra => ?_); grind)
      rcases eq with e | e <;> rw [d] at e <;> (refine proveDec (fun hcontra => ?_); grind)

theorem trim {l : List R} (h : boundedAngles C l) {u : R} (p : 0 ≤ u) (b : u ≤ lengthSum l) :
        ∃ w, Chain C l.length u w ∧ w ≤ bill C l := by
    induction l generalizing u with
    | nil =>
        rw [lengthSum] at b
        have eq : u=0 := by (refine proveDec (fun hcontra => ?_); grind)
        subst u
        exact ⟨0,.empty,by rw [bill]; (refine proveDec (fun hcontra => ?_); grind)⟩
    | cons a l ih =>
        have ha := h a List.mem_cons_self
        have tl : boundedAngles C l := fun x hx => h x (List.mem_cons_of_mem a hx)
        have nz := mag_bounds a
        have ll := triangle l
        have nl := (mag_bounds (total l)).2.2
        rw [lengthSum] at b
        rcases le_total (a := u) (b := mag a) with small | big
        · obtain ⟨w,hw,cw⟩ := ih tl (u := 0) (by (refine proveDec (fun hcontra => ?_); grind)) (by (refine proveDec (fun hcontra => ?_); grind))
          have head := chord_mono C p small ha
          refine ⟨chord C.cos u+w, ?_, ?_⟩
          · have st := Chain.step p hw
            rw [Semiring.add_zero] at st
            exact st
          · rw [bill]
            (refine proveDec (fun hcontra => ?_); grind)
        · have pp : 0 ≤ u-mag a := by (refine proveDec (fun hcontra => ?_); grind)
          obtain ⟨w,hw,cw⟩ := ih tl pp (by (refine proveDec (fun hcontra => ?_); grind))
          refine ⟨chord C.cos (mag a)+w, ?_, ?_⟩
          · have st := Chain.step nz.2.2 hw
            rw [show mag a+(u-mag a)=u by (refine proveDec (fun hcontra => ?_); grind)] at st
            exact st
          · rw [bill]
            (refine proveDec (fun hcontra => ?_); grind)

def angle (t : R) (n : Nat) := mag t / (n:R)

theorem mean_angle (t : R) {n : Nat} (hn : 0 < n) :
        0 ≤ angle t n ∧ (n:R)*angle t n = mag t ∧
        angle t n ≤ mag t ∧ mag (t/(n:R))=angle t n := by
    have np : 0 < (n:R) := pos_natCast_of_pos n hn
    have u := mag_bounds t
    have h : 0 ≤ angle t n := by
        unfold angle
        rw [Field.div_eq_mul_inv]
        exact nn u.2.2 (Preorder.le_of_lt (invPositive np))
    have v : (n:R)*angle t n=mag t := by
        rw [CommSemiring.mul_comm]
        exact div_cancel np _
    have a := natCast_le_natCast_of_le (R := R) 1 n hn
    rw [Semiring.natCast_one] at a
    have b := scaleR a h
    refine ⟨h,v,by (refine proveDec (fun hcontra => ?_); grind),?_⟩
    unfold angle
    rw [Field.div_eq_mul_inv, mag_mul, mag_of_nonneg (Preorder.le_of_lt (invPositive np)), Field.div_eq_mul_inv]

def optimum (C : Circle R) (t : R) (n : Nat) := (n:R) * chord C.cos (angle t n)

theorem constant_path (a : R) (n : Nat) :
        total (List.replicate n a) = (n:R)*a ∧
        bill C (List.replicate n a) = (n:R)*chord C.cos (mag a) := by
    induction n with
    | zero =>
        change (0:R) = ((0:Nat):R)*a ∧ (0:R) = ((0:Nat):R)*chord C.cos (mag a)
        rw [Semiring.natCast_zero]
        (refine proveDec (fun hcontra => ?_); grind)
    | succ n ih =>
        rw [List.replicate_succ, total, bill, ih.1, ih.2, Semiring.natCast_succ]
        constructor <;> (refine proveDec (fun hcontra => ?_); grind)

theorem theorem12_finite {t : R} {n : Nat} (ht : mag t ≤ C.pi) (hn : 0 < n) :
        endsAt C t (List.replicate n (t/(n:R))) ∧
        bill C (List.replicate n (t/(n:R))) = optimum C t n ∧
        ∀ l : List R, l.length=n → endsAt C t l → optimum C t n ≤ bill C l := by
    have a := mean_angle t hn
    have r := constant_path C (t/(n:R)) n
    refine ⟨⟨?_, Or.inl ?_⟩, ?_, ?_⟩
    · intro z hz
      have ha := (List.mem_replicate.mp hz).2
      have := a.2.2.2
      have := a.2.2.1
      (refine proveDec (fun hcontra => ?_); grind)
    · rw [r.1,CommSemiring.mul_comm,div_cancel (pos_natCast_of_pos n hn)]
    · exact r.2.trans (congrArg (fun w => (n:R)*chord C.cos w) a.2.2.2)
    · intro l len ok
      obtain ⟨w,hw,cw⟩ := trim C ok.1 (mag_bounds t).2.2 (reach C ht ok)
      rw [len] at hw
      exact le_trans (equal_steps C hw a.1 ht a.2.1.symm) cw

theorem relative_order {x d e : R} (h : Width x) (n : Nat) (he : d ≤ e) :
        relative x n d ≤ relative x n e := by
    have := rate_bounds h
    have a := scaleL he (show 0 ≤ keep x by (refine proveDec (fun hcontra => ?_); grind))
    unfold relative
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    apply scaleR _ (Preorder.le_of_lt (invPositive (positive_loss h)))
    (refine proveDec (fun hcontra => ?_); grind)

theorem endpoint_energy {x t : R} {n : Nat} (hx : Width x)
        (ht : mag t ≤ C.pi) (hn : 0 < n) :
        ∃ l : List R, l.length=n ∧ endsAt C t l ∧
            relative x n (bill C l) = relative x n (optimum C t n) ∧
            ∀ z : List R, z.length=n → endsAt C t z →
                relative x n (optimum C t n) ≤ relative x n (bill C z) := by
    have p := theorem12_finite C ht hn
    exact ⟨_,List.length_replicate,p.1,congrArg (relative x n) p.2.1,
        fun z hz he => relative_order hx n (p.2.2 z hz he)⟩

theorem finite_gap {t : R} {n : Nat} (ht : mag t ≤ C.pi) (hn : 0 < n) :
        mag ((n:R)*optimum C t n - t*t) ≤ (t*t)*(angle t n*angle t n) := by
    let a := angle t n
    have p := mean_angle t hn
    have g := chord_bounds C p.1 (le_trans p.2.2.1 ht)
    have h : ((n:R)*(n:R))*(a*a)=t*t := by
        rw [show ((n:R)*(n:R))*(a*a)=((n:R)*a)*((n:R)*a) by (refine proveDec (fun hcontra => ?_); grind),p.2.1]
        unfold mag
        split <;> (refine proveDec (fun hcontra => ?_); grind)
    have small := scaleL g.1 (sq (n:R))
    have big := scaleL g.2 (sq (n:R))
    rw [h] at small
    rw [h, show ((n:R)*(n:R))*(chord C.cos a+(a*a)*(a*a)) =
          ((n:R)*(n:R))*chord C.cos a + (((n:R)*(n:R))*(a*a))*(a*a) by (refine proveDec (fun hcontra => ?_); grind), h] at big
    have z := nn (sq t) (sq a)
    unfold optimum
    rw [← Semiring.mul_assoc]
    apply mag_le <;> (refine proveDec (fun hcontra => ?_); grind)

theorem theorem12_limit {t τ : R} {n : Nat → Nat} {x : Nat → R}
        (ht : mag t ≤ C.pi) (hn : ∀ i, 0 < n i) (hw : ∀ i, Width (x i))
        (hx : Tends x 0) (hτ : 0 < τ) (hs : Tends (fun i => time (x i) (n i)) τ) :
        Tends (fun i => relative (x i) (n i) (optimum C t (n i))) (4*τ + (t*t)/(16*τ)) := by
    let a := fun i => angle t (n i)
    let T := fun i => time (x i) (n i)
    let d := fun i => optimum C t (n i)
    have tp (i : Nat) : 0 < T i :=
        mul_pos (pos_natCast_of_pos _ (hn i)) (mul_pos (hw i).1 (hw i).1)
    have ha : Tends a 0 := by
        apply hs.cancel hτ
        have u := (fixed (mag t)).times (hx.times hx)
        rw [show (0:R)*τ=mag t*(0*0) by (refine proveDec (fun hcontra => ?_); grind)]
        apply u.same
        intro i
        have q : (n i:R)*a i=mag t := (mean_angle t (hn i)).2.1
        unfold time
        rw [← q]
        (refine proveDec (fun hcontra => ?_); grind)
    have b := (fixed (t*t)).times (ha.times ha)
    rw [show t*t*(0*0)=0 by (refine proveDec (fun hcontra => ?_); grind)] at b
    have g : Tends (fun i => (n i:R)*d i) (t*t) :=
        Tends.squeeze b (fun i => finite_gap C ht (hn i))
    have s := g.divided hs hτ tp
    have e : (t*t)/(16*τ) = ((t*t)/τ)/16 := by
        symm
        apply quotient (mul_pos (by (refine proveDec (fun hcontra => ?_); grind)) hτ)
        rw [← Semiring.mul_assoc, div_cancel (show (0:R)<16 by (refine proveDec (fun hcontra => ?_); grind)),div_cancel hτ]
    rw [e]
    apply relative_limit (n := n) (D := d) hw hx hs s
    intro i
    have q := div_cancel (tp i) ((n i:R)*d i)
    have np : 0 < (n i:R) := pos_natCast_of_pos _ (hn i)
    let z := ((n i:R)*d i)/T i
    have h : (n i:R)*(z*(x i*x i)) = (n i:R)*d i := by
        rw [show (n i:R)*(z*(x i*x i)) = z*T i by unfold T time; (refine proveDec (fun hcontra => ?_); grind)]
        exact q
    change z*(x i*x i)=d i
    have l := (pullL (a := z*(x i*x i)) (b := d i) np).mp (by (refine proveDec (fun hcontra => ?_); grind))
    have r := (pullL (b := z*(x i*x i)) (a := d i) np).mp (by (refine proveDec (fun hcontra => ?_); grind))
    (refine proveDec (fun hcontra => ?_); grind)

end CNNA.D2
