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

def UnitBand (z : R) : Prop := 0 ≤ z ∧ z ≤ 1

theorem unitPow {z : R} (h : UnitBand z) (n : Nat) : UnitBand (z^n) := by
    induction n with
    | zero =>
        rw [Semiring.pow_zero]
        exact ⟨zero_le_one, by (refine proveDec (fun hcontra => ?_); grind)⟩
    | succ n ih =>
        rw [Semiring.pow_succ]
        have p := prod_order ih.1 ih.2 h.1 h.2
        exact ⟨nn ih.1 h.1, by (refine proveDec (fun hcontra => ?_); grind)⟩

theorem complement {z : R} (h : UnitBand z) : UnitBand (1-z) := by
    unfold UnitBand at h ⊢
    (refine proveDec (fun hcontra => ?_); grind)

theorem power_gap {z w e : R} (a : UnitBand z) (b : UnitBand w)
        (he : 0 ≤ e) (hw : z ≤ w + e) (n : Nat) :
        z^n ≤ w^n + (n:R)*e := by
    induction n with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.natCast_zero]; (refine proveDec (fun hcontra => ?_); grind)
    | succ n ih =>
        have p := scaleL hw (unitPow a n).1
        have q := scaleR ih b.1
        have r := scaleR (unitPow a n).2 he
        have s := scaleL b.2 (nn (natCast_nonneg (a := n)) he)
        rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.natCast_succ]
        rw [show (w^n+(n:R)*e)*w=w^n*w+(n:R)*e*w by (refine proveDec (fun hcontra => ?_); grind)] at q
        rw [show z^n*(w+e)=z^n*w+z^n*e by (refine proveDec (fun hcontra => ?_); grind)] at p
        rw [show ((n:R)+1)*e=(n:R)*e+e by (refine proveDec (fun hcontra => ?_); grind)]
        (refine proveDec (fun hcontra => ?_); grind)

theorem euler_block {u : R} (hu : UnitBand u) (n : Nat) :
        1-(n:R)*u ≤ (1-u)^n ∧ (1-u)^n ≤ 1-(n:R)*u + ((n:R)*u)*((n:R)*u) := by
    have low (m : Nat) : 1-(m:R)*u ≤ (1-u)^m := by
        have p := power_gap (z := (1:R)) (w := 1-u) ⟨zero_le_one,by (refine proveDec (fun hcontra => ?_); grind)⟩
            (complement hu) hu.1 (by (refine proveDec (fun hcontra => ?_); grind)) m
        have one : ∀ k : Nat, (1:R)^k = 1 := by
            intro k
            induction k with
            | zero => rw [Semiring.pow_zero]
            | succ k ih => rw [Semiring.pow_succ, ih, Semiring.one_mul]
        rw [one m] at p
        (refine proveDec (fun hcontra => ?_); grind)
    refine ⟨low n, ?_⟩
    induction n with
    | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; (refine proveDec (fun hcontra => ?_); grind)
    | succ n ih =>
        have p := scaleR (low n) hu.1
        have t := nn (nn (natCast_nonneg (a := n)) hu.1) hu.1
        have r := sq u
        rw [Semiring.pow_succ, Semiring.natCast_succ]
        rw [show (1-u)^n*(1-u)=(1-u)^n-(1-u)^n*u by (refine proveDec (fun hcontra => ?_); grind)]
        rw [show (1-(n:R)*u)*u=u-(n:R)*u*u by (refine proveDec (fun hcontra => ?_); grind)] at p
        rw [show 1-((n:R)+1)*u+(((n:R)+1)*u)*(((n:R)+1)*u) =
            (1-(n:R)*u+((n:R)*u)*((n:R)*u))-u+2*((n:R)*u*u)+u*u by (refine proveDec (fun hcontra => ?_); grind)]
        (refine proveDec (fun hcontra => ?_); grind)

theorem refine_pow (a : R) (n m : Nat) : (a^n)^m = a^(m*n) := by
    induction m with
    | zero => rw [Nat.zero_mul, Semiring.pow_zero, Semiring.pow_zero]
    | succ k ih => rw [Semiring.pow_succ, ih, Nat.succ_mul, Semiring.pow_add]

theorem mesh_step {n : Nat} (hn : 0 < n) {x : R} (h : 0 ≤ x) (le : x ≤ (n:R)) :
        UnitBand (x / (n:R)) ∧ (n:R)*(x/(n:R)) = x := by
    have hn' : 0 < (n:R) := pos_natCast_of_pos n hn
    have p := div_cancel hn' x
    have a := (pullR (a := (0:R)) (b := x/(n:R)) hn').mp (by (refine proveDec (fun hcontra => ?_); grind))
    have b := (pullR (a := x/(n:R)) (b := (1:R)) hn').mp (by (refine proveDec (fun hcontra => ?_); grind))
    exact ⟨⟨a,b⟩,by rw [CommSemiring.mul_comm, p]⟩

theorem different_meshes {d e : R} (hd : UnitBand d) (he : UnitBand e)
        {n m : Nat} (_hn : 0 < n) (hm : 0 < m) (h : (n:R)*d = (m:R)*e) :
        (1-e)^m ≤ (1-d)^n + (n:R)*(d*d) := by
    have mp : (1:R) ≤ (m:R) := by
        have p := natCast_le_natCast_of_le (R := R) 1 m hm
        rw [Semiring.natCast_one] at p
        exact p
    have step := mesh_step hm hd.1 (le_trans hd.2 mp)
    let u := d / (m:R)
    have mu : (m:R)*u=d := step.2
    have nu : (n:R)*u=e := by
        have key : (n:R)*u*(m:R) = e*(m:R) := by
            rw [show (n:R)*u*(m:R)=(n:R)*((m:R)*u) by (refine proveDec (fun hcontra => ?_); grind),mu,h,CommSemiring.mul_comm (m:R) e]
        exact Std.le_antisymm
            ((pullR (pos_natCast_of_pos m hm)).mp (by rw [key]; exact Std.le_refl _))
            ((pullR (pos_natCast_of_pos m hm)).mp (by rw [key]; exact Std.le_refl _))
    have low := (euler_block step.1 n).1
    have high := (euler_block step.1 m).2
    rw [nu] at low
    rw [mu] at high
    have lhs := power_gap (complement he) (unitPow (complement step.1) n)
        (e := 0) (by (refine proveDec (fun hcontra => ?_); grind)) (by (refine proveDec (fun hcontra => ?_); grind)) m
    have rhs := power_gap (unitPow (complement step.1) m) (complement hd)
        (sq d) high n
    rw [refine_pow, Nat.mul_comm m n, Semiring.mul_zero, Semiring.add_zero] at lhs
    rw [refine_pow] at rhs
    exact le_trans lhs rhs

structure Complete (R : Type) [LE R] where
    sup : (R → Prop) → R
    upper : ∀ {P : R → Prop}, (∃ b, ∀ z, P z → z ≤ b) → ∀ z, P z → z ≤ sup P
    least : ∀ {P : R → Prop}, (∃ z, P z) → ∀ b, (∀ z, P z → z ≤ b) → sup P ≤ b

def Mesh (x z : R) : Prop :=
    z = 0 ∨ ∃ (n : Nat) (d : R), 0 < n ∧ UnitBand d ∧ (n:R)*d = x ∧ z = (1-d)^n

def expNeg (H : Complete R) (x : R) : R := H.sup (Mesh x)

theorem mesh_bound {x z : R} (h : Mesh x z) : z ≤ 1 := by
    rcases h with rfl | ⟨n,d,_,hd,_,rfl⟩
    · exact zero_le_one
    · exact (unitPow (complement hd) n).2

theorem mesh_le (H : Complete R) {x z : R} (h : Mesh x z) : z ≤ expNeg H x :=
    H.upper (P := Mesh x) ⟨1,fun _ => mesh_bound⟩ z h

theorem lip (H : Complete R) {x y b : R} (hy : 0 ≤ y) (hb : 0 ≤ b) (h : y ≤ x+b) :
        expNeg H x ≤ expNeg H y + b := by
    have pos := mesh_le H (x := y) (z := 0) (.inl rfl)
    apply H.least (P := Mesh x) ⟨0,.inl rfl⟩
    intro z hz
    rcases hz with rfl | ⟨n,d,hn,hd,hnx,rfl⟩
    · (refine proveDec (fun hcontra => ?_); grind)
    have np : 0 < (n:R) := pos_natCast_of_pos n hn
    rcases le_total (a := y) (b := (n:R)) with hy' | hy'
    · have step := mesh_step hn hy hy'
      let v := y / (n:R)
      have nv : (n:R)*v=y := step.2
      have bn : 0 ≤ b/(n:R) := by
          rw [Field.div_eq_mul_inv]
          exact nn hb (Preorder.le_of_lt (invPositive np))
      have bn' : (n:R)*(b/(n:R))=b := by rw [CommSemiring.mul_comm,div_cancel np]
      have hgap : 1-d ≤ 1-v + b/(n:R) := by
          apply (pullL np).mp
          rw [show (n:R)*(1-d)=(n:R)-(n:R)*d by (refine proveDec (fun hcontra => ?_); grind),
              show (n:R)*(1-v+b/(n:R))=(n:R)-(n:R)*v+(n:R)*(b/(n:R)) by (refine proveDec (fun hcontra => ?_); grind),hnx,nv,bn']
          (refine proveDec (fun hcontra => ?_); grind)
      have p := power_gap (complement hd) (complement step.1) bn hgap n
      rw [bn'] at p
      have q := mesh_le H (x := y) (z := (1-v)^n) (.inr ⟨n,v,hn,step.1,nv,rfl⟩)
      (refine proveDec (fun hcontra => ?_); grind)
    · cases n with
      | zero => omega
      | succ k =>
        rw [Semiring.pow_succ]
        have t := scaleR (unitPow (complement hd) k).2 (complement hd).1
        have u := nn (natCast_nonneg (R := R) (a := k)) (complement hd).1
        rw [Semiring.natCast_succ] at hy' hnx
        rw [show ((k:R)+1)*d=(k:R)*d+d by (refine proveDec (fun hcontra => ?_); grind)] at hnx
        rw [show (k:R)*(1-d)=(k:R)-(k:R)*d by (refine proveDec (fun hcontra => ?_); grind)] at u
        (refine proveDec (fun hcontra => ?_); grind)

theorem at_mass (H : Complete R) {d : R} (hd : UnitBand d) (n : Nat) :
        (1-d)^n ≤ expNeg H ((n:R)*d) ∧
        expNeg H ((n:R)*d) ≤ (1-d)^n+(n:R)*(d*d) := by
    cases n with
    | zero =>
        rw [Semiring.natCast_zero,Semiring.zero_mul,Semiring.zero_mul,
            Semiring.pow_zero,Semiring.add_zero]
        constructor
        · apply mesh_le
          right
          exact ⟨1,0,by decide,⟨by (refine proveDec (fun hcontra => ?_); grind),zero_le_one⟩,by (refine proveDec (fun hcontra => ?_); grind),by rw [Semiring.pow_one]; (refine proveDec (fun hcontra => ?_); grind)⟩
        · exact H.least (P := Mesh 0) ⟨0,.inl rfl⟩ 1 (fun _ => mesh_bound)
    | succ k =>
        refine ⟨mesh_le H (.inr ⟨k+1,d,by omega,hd,rfl,rfl⟩),?_⟩
        apply H.least (P := Mesh (((k+1:Nat):R)*d)) ⟨0,.inl rfl⟩
        intro z hz
        rcases hz with rfl | ⟨m,e,hm,he,eq,rfl⟩
        · have := (unitPow (complement hd) (k+1)).1
          have := nn (natCast_nonneg (a := k+1)) (sq d)
          (refine proveDec (fun hcontra => ?_); grind)
        · exact different_meshes hd he (by omega) hm eq.symm

def emission (d : R) (n : Nat) : R := 1 - (1-d)^n

theorem window_error (H : Complete R) {d y : R} (hd : UnitBand d) (n : Nat) (hy : 0 ≤ y) :
        mag (emission d n - (1-expNeg H y)) ≤ mag ((n:R)*d-y) + (n:R)*d*d := by
    let x := (n:R)*d
    have hx : 0 ≤ x := nn natCast_nonneg hd.1
    have a := mag_bounds (x-y)
    have p := lip H (x := x) hy a.2.2 (by (refine proveDec (fun hcontra => ?_); grind))
    have q := lip H (x := y) hx a.2.2 (by (refine proveDec (fun hcontra => ?_); grind))
    have w := at_mass H hd n
    have u := nn hx hd.1
    rw [Semiring.mul_assoc (n:R) d d]
    unfold emission
    change 0 ≤ (n:R)*d*d at u
    apply mag_le <;> (refine proveDec (fun hcontra => ?_); grind)

end CNNA.D2
