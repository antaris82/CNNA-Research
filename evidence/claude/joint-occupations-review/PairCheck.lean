import Joint
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_unit)
namespace CNNA.Joint.PairCheck
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Slot PolyId Energy Zorn
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale

/-! Two inputs: the table of a pair is the antisymmetric product of two one-input tables. -/
def minor (f g : Table) (a b : State) : F := f a*g b + -(f b*g a)
def wedge (f g : Table) : Table
    | (loaded,empty) => minor f g (matter,empty) (light,empty)
    | (matter,light) => minor f g (matter,empty) (empty,light)
    | (matter,matter) => minor f g (matter,empty) (empty,matter)
    | (light,light) => minor f g (light,empty) (empty,light)
    | (light,matter) => minor f g (light,empty) (empty,matter)
    | (empty,loaded) => minor f g (empty,light) (empty,matter)
    | _ => 𝟘

theorem lowFirst_cert : polyCheck
    (vv i0*(vv i2*vv i6 + -(vv i7*vv i4)) + -(vv i1*(vv i3*vv i6 + -(vv i7*vv i5))))
    ((vv i0*vv i2 + -(vv i1*vv i3))*vv i6 + -(vv i7*(vv i0*vv i4 + -(vv i1*vv i5)))) = true := by decide +kernel
theorem highFirst_cert : polyCheck
    (vv i1*(vv i2*vv i6 + -(vv i7*vv i4)) + vv i0*(vv i3*vv i6 + -(vv i7*vv i5)))
    ((vv i1*vv i2 + vv i0*vv i3)*vv i6 + -(vv i7*(vv i1*vv i4 + vv i0*vv i5))) = true := by decide +kernel
theorem lowLast_cert : polyCheck
    (vv i0*(vv i7*vv i4 + -(vv i2*vv i6)) + -(vv i1*(vv i7*vv i5 + -(vv i3*vv i6))))
    (vv i7*(vv i0*vv i4 + -(vv i1*vv i5)) + -((vv i0*vv i2 + -(vv i1*vv i3))*vv i6)) = true := by decide +kernel
theorem highLast_cert : polyCheck
    (vv i1*(vv i7*vv i4 + -(vv i2*vv i6)) + vv i0*(vv i7*vv i5 + -(vv i3*vv i6)))
    (vv i7*(vv i1*vv i4 + vv i0*vv i5) + -((vv i1*vv i2 + vv i0*vv i3)*vv i6)) = true := by decide +kernel
theorem area_cert : polyCheck
    ((vv i0*vv i2 + -(vv i1*vv i3))*(vv i1*vv i4 + vv i0*vv i5) + -((vv i1*vv i2 + vv i0*vv i3)*(vv i0*vv i4 + -(vv i1*vv i5))))
    ((vv i0*vv i0 + vv i1*vv i1)*(vv i2*vv i5 + -(vv i3*vv i4))) = true := by decide +kernel
theorem areaBack_cert : polyCheck
    ((vv i1*vv i2 + vv i0*vv i3)*(vv i0*vv i4 + -(vv i1*vv i5)) + -((vv i0*vv i2 + -(vv i1*vv i3))*(vv i1*vv i4 + vv i0*vv i5)))
    ((vv i0*vv i0 + vv i1*vv i1)*(vv i3*vv i4 + -(vv i2*vv i5))) = true := by decide +kernel

theorem lowFirst (c s u v x y a b : F) :
    c*(u*a + -(b*x)) + -(s*(v*a + -(b*y))) = (c*u + -(s*v))*a + -(b*(c*x + -(s*y))) :=
  polyCheck_sound (lookup [c,s,u,v,x,y,a,b]) lowFirst_cert
theorem highFirst (c s u v x y a b : F) :
    s*(u*a + -(b*x)) + c*(v*a + -(b*y)) = (s*u + c*v)*a + -(b*(s*x + c*y)) :=
  polyCheck_sound (lookup [c,s,u,v,x,y,a,b]) highFirst_cert
theorem lowLast (c s u v x y a b : F) :
    c*(b*x + -(u*a)) + -(s*(b*y + -(v*a))) = b*(c*x + -(s*y)) + -((c*u + -(s*v))*a) :=
  polyCheck_sound (lookup [c,s,u,v,x,y,a,b]) lowLast_cert
theorem highLast (c s u v x y a b : F) :
    s*(b*x + -(u*a)) + c*(b*y + -(v*a)) = b*(s*x + c*y) + -((s*u + c*v)*a) :=
  polyCheck_sound (lookup [c,s,u,v,x,y,a,b]) highLast_cert
theorem area {c s : F} (h : c*c+s*s = 𝟙) (u v x y : F) :
    (c*u + -(s*v))*(s*x + c*y) + -((s*u + c*v)*(c*x + -(s*y))) = u*y + -(v*x) :=
  (polyCheck_sound (lookup [c,s,u,v,x,y]) area_cert).trans
    ((congrArg (· * (u*y + -(v*x))) h).trans (one_mul _))
theorem areaBack {c s : F} (h : c*c+s*s = 𝟙) (u v x y : F) :
    (s*u + c*v)*(c*x + -(s*y)) + -((c*u + -(s*v))*(s*x + c*y)) = v*x + -(u*y) :=
  (polyCheck_sound (lookup [c,s,u,v,x,y]) areaBack_cert).trans
    ((congrArg (· * (v*x + -(u*y))) h).trans (one_mul _))

/-- The splitter on the table, written out. -/
def turned (c : F × F) (f : Table) : Table
    | (light,empty) => c.1*f (light,empty) + -(c.2*f (empty,light))
    | (empty,light) => c.2*f (light,empty) + c.1*f (empty,light)
    | (loaded,empty) => c.1*f (loaded,empty) + -(c.2*f (matter,light))
    | (matter,light) => c.2*f (loaded,empty) + c.1*f (matter,light)
    | (light,matter) => c.1*f (light,matter) + -(c.2*f (empty,loaded))
    | (empty,loaded) => c.2*f (light,matter) + c.1*f (empty,loaded)
    | (loaded,matter) => c.1*f (loaded,matter) + -(c.2*f (matter,loaded))
    | (matter,loaded) => c.2*f (loaded,matter) + c.1*f (matter,loaded)
    | j => f j
theorem splitTurned (k : F) (f : Table) (j : State) : applyFour split k f j = turned (turn k) f j := by
    rcases j with ⟨i,j⟩
    cases i <;> cases j <;> rfl
def slotTurn (c : F × F) (v : Slot → F) : Slot → F
    | empty => v empty
    | loaded => v loaded
    | light => c.1*v light + -(c.2*v matter)
    | matter => c.2*v light + c.1*v matter
theorem slotTurned (k : F) (v : Slot → F) (i : Slot) : rotateSlot k v i = slotTurn (turn k) v i := by
    cases i <;> rfl
theorem idle (c s : F) : c*𝟘 + -(s*𝟘) = 𝟘 ∧ s*𝟘 + c*𝟘 = 𝟘 := by
    simp only [mul_zero,neg_zero,add_zero,and_self]

theorem splitPair (k : F) (f g : Table) :
    applyFour split k (wedge f g) = wedge (applyFour split k f) (applyFour split k g) := by
    funext j
    have u : (turn k).1*(turn k).1+(turn k).2*(turn k).2 = 𝟙 := turn_unit k
    rcases j with ⟨i,j⟩
    rw [splitTurned]
    cases i <;> cases j <;> simp only [wedge,minor,splitTurned,turned] <;>
      first
      | rfl
      | exact (idle _ _).1
      | exact (idle _ _).2
      | exact (area u _ _ _ _).symm
      | exact lowFirst _ _ _ _ _ _ _ _
      | exact highFirst _ _ _ _ _ _ _ _
      | exact lowLast _ _ _ _ _ _ _ _
      | exact highLast _ _ _ _ _ _ _ _
theorem leftPair (k : F) (f g : Table) :
    applyFour left k (wedge f g) = wedge (applyFour left k f) (applyFour left k g) := by
    funext j
    have u : (turn k).1*(turn k).1+(turn k).2*(turn k).2 = 𝟙 := turn_unit k
    rcases j with ⟨i,j⟩
    rw [col,slotTurned]
    cases i <;> cases j <;> simp only [wedge,minor,col,slotTurned,slotTurn] <;>
      first
      | rfl
      | exact (idle _ _).1
      | exact (idle _ _).2
      | exact (areaBack u _ _ _ _).symm
      | exact lowFirst _ _ _ _ _ _ _ _
      | exact highFirst _ _ _ _ _ _ _ _
theorem rightPair (k : F) (f g : Table) :
    applyFour right k (wedge f g) = wedge (applyFour right k f) (applyFour right k g) := by
    funext j
    have u : (turn k).1*(turn k).1+(turn k).2*(turn k).2 = 𝟙 := turn_unit k
    rcases j with ⟨i,j⟩
    rw [row,slotTurned]
    cases i <;> cases j <;> simp only [wedge,minor,row,slotTurned,slotTurn] <;>
      first
      | rfl
      | exact (idle _ _).1
      | exact (idle _ _).2
      | exact (area u _ _ _ _).symm
      | exact lowLast _ _ _ _ _ _ _ _
      | exact highLast _ _ _ _ _ _ _ _

variable (p : OmegaNode TreeN.zero)
/-- At every time the pair table is the antisymmetric product of two one-input orbits. -/
theorem orbitPair {x y z : H p} (h : view p z = wedge (view p x) (view p y)) (k a b : F) (n : TreeN) :
    view p (path p k a b z n) = wedge (view p (path p k a b x n)) (view p (path p k a b y n)) := by
    induction n with
    | nil => exact h
    | cons i n ih =>
        cases i
        change view p (step p k a b (path p k a b z n)) =
          wedge (view p (step p k a b (path p k a b x n))) (view p (step p k a b (path p k a b y n)))
        simp only [step,readFour]
        rw [ih,splitPair,leftPair,rightPair]
theorem twoPair (t : F) :
    view p (two p t) = wedge (view p (single p t)) (view p (seed p (empty,light) 𝟙)) := by
    rw [two,single,seedRead,seedRead,seedRead]
    funext j
    rcases j with ⟨i,j⟩
    cases i <;> cases j <;> simp only [wedge,minor,Prod.mk.injEq,reduceCtorEq,and_self,and_true,and_false,
      ite_true,ite_false,mul_zero,mul_one,neg_zero,add_zero]
/-- The double record of two inputs, at every time, from the two single inputs. -/
theorem doubleRecord (k a b t : F) (n : TreeN) :
    let x := view p (path p k a b (single p t) n)
    let y := view p (path p k a b (seed p (empty,light) 𝟙) n)
    view p (path p k a b (two p t) n) (matter,matter) =
      x (matter,empty)*y (empty,matter) + -(x (empty,matter)*y (matter,empty)) :=
    congrFun (orbitPair p (twoPair p t) k a b n) (matter,matter)
/-- The stock skew operator of two Ω vectors, in pairings. No label enters. -/
theorem skewRead (x y z w : H p) :
    B p (r175SimpleAction p x y z) w = B p z y*B p x w + -(B p z x*B p y w) := by
    rw [r175SimpleAction,r169Frame_pair_left,neg_mul]
/-- It is carried along by every map that preserves pairings. -/
theorem skewCarried {U : H p → H p} (iso : ∀ x y, B p (U x) (U y) = B p x y) (x y z w : H p) :
    B p (r175SimpleAction p (U x) (U y) (U z)) (U w) = B p (r175SimpleAction p x y z) w := by
    rw [skewRead,skewRead,iso,iso,iso,iso]
/-- The double-record amplitude is a matrix element of that operator between the two material modes. -/
theorem doubleSkew (k a b t : F) (n : TreeN) :
    view p (path p k a b (two p t) n) (matter,matter) =
      B p (r175SimpleAction p (path p k a b (single p t) n) (path p k a b (seed p (empty,light) 𝟙) n)
        (mode p (empty,matter))) (mode p (matter,empty)) := by
    rw [doubleRecord,skewRead,omegaHaarCompletion_pair_comm p _ (mode p (matter,empty)),
      omegaHaarCompletion_pair_comm p _ (mode p (matter,empty))]
    dsimp only [view]
    rw [mul_comm (B p (mode p (matter,empty)) _)]
/-- A repeated input has no pair table. This is a property of the sign rule, not of the apparatus. -/
theorem repeated (f : Table) : wedge f f = fun _ => 𝟘 := by
    funext j
    rcases j with ⟨i,j⟩
    cases i <;> cases j <;> first | rfl | (simp only [wedge,minor]; rw [mul_comm]; exact add_neg_cancel _)

/-! Records in time. -/
/-- If a region never gives anything back, nothing recorded there is later found in a disjoint region. -/
theorem lasting {U P Q : H p → H p} (keep : ∀ x, P (U (P x)) = U (P x))
        (apart : ∀ x, Q (P x) = omegaHaarCompletion_zero p) (x : H p) (n : TreeN) :
    Q (UnaryPath.iterate U n (P x)) = omegaHaarCompletion_zero p := by
    have e : P (UnaryPath.iterate U n (P x)) = UnaryPath.iterate U n (P x) ∨ n = TreeN.zero := by
        induction n with
        | nil => exact .inr rfl
        | cons i n ih =>
            cases i
            left
            change P (U (UnaryPath.iterate U n (P x))) = U (UnaryPath.iterate U n (P x))
            rcases ih with e | e
            · rw [← e,keep]
            · subst n; exact keep x
    rcases e with e | e
    · rw [← e,apart]
    · subst n; exact apart x
/-- If such a region has no fresh room, it can never receive anything either. -/
theorem closed {U P : H p → H p} (iso : ∀ x y, B p (U x) (U y) = B p x y)
        (self : ∀ x y, B p (P x) y = B p x (P y)) (full : ∀ x, ∃ y, U (P y) = P x)
        {x : H p} (h : P x = omegaHaarCompletion_zero p) : P (U x) = omegaHaarCompletion_zero p := by
    have e : B p (P (U x)) (P (U x)) = 𝟘 := by
        rw [self]
        obtain ⟨y,hy⟩ := full (P (U x))
        rw [← hy,iso,← self,h,omegaHaarCompletion_pair_zero_left]
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p _).mp e).trans (omegaHaarCompletion_zero_pinned p).symm
end CNNA.Joint.PairCheck
