import ReturnCheck
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Shared
open CNNA.Return CNNA.Return.Port
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "L" => ffLateralLimit
variable (p : N)
def inlet (n : TreeN) := ffLateralIn p (g ext) n
def axis := A p (A p (out p a o) (out p b o)) (inlet p o)
def three := ((𝟙+𝟙)+𝟙 : QStar)
def kappa : R := ofQ (((𝟙+𝟙) : QStar)*inv three)
def collide := ffOutletRankReflection p kappa (axis p)
def evolve (x : H p) := L p (g ext) false (collide p x)
def undo (x : H p) := collide p (L p (g ext) true x)
def read (j : Port) (x : H p) := B p (out p j o) x
def input (x : H p) := B p (inlet p o) x
def q (x : H p) := read p a x + read p b x
def diff (x : H p) := read p a x + -read p b x
def kick (x : H p) := kappa*(q p x + input p x)

theorem inside (n : TreeN) : P p (cut ext) (inlet p n) = inlet p n :=
    liftCut p (sub ext).2.1 (show P p (AutoPhase.inlet (g ext)) (inlet p n) = inlet p n from
        ff_buffer_read_same p (g ext).node (g ext).arity (g ext).inlet n)
theorem gram : ffCycleGram p (inlet p) :=
    ff_buffer_arm_gram p (g ext).node (g ext).arity (g ext).inlet
theorem orth {j : Port} (h : j ≠ ext) (n : TreeN) :
    B p (out p j o) (inlet p n) = 𝟘 := apart p h (housed p j o) (inside p n)
theorem ab : B p (out p a o) (out p b o) = 𝟘 :=
    apart p (by decide) (housed p a o) (housed p b o)
theorem ai : B p (out p a o) (axis p) = 𝟙 ∧ B p (out p b o) (axis p) = 𝟙 ∧
    B p (inlet p o) (axis p) = 𝟙 := by
    have e := orth p (j:=a) (by decide) o
    have f := orth p (j:=b) (by decide) o
    have r := (omegaHaarCompletion_pair_comm p _ _).trans e
    have t := (omegaHaarCompletion_pair_comm p _ _).trans f
    have u := (omegaHaarCompletion_pair_comm p _ _).trans (ab p)
    simp only [axis,omegaHaarCompletion_pair_add_right,unit,ab,u,e,f,r,t,(gram p).1,
        add_zero,zero_add,and_self]

theorem gain : kappa*((𝟙+𝟙)+𝟙) = 𝟙+𝟙 := by
    have h : three ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
    have e := congrArg ofQ (mul_inv_cancel _ h)
    rw [ofQ_mul,ofQ_one] at e
    rw [kappa,ofQ_mul,ofQ_add,ofQ_one,mul_assoc,mul_comm (ofQ (inv three))]
    have f : ofQ three = ((𝟙+𝟙)+𝟙 : R) := by rw [three,ofQ_add,ofQ_add,ofQ_one]
    rw [← f,e,mul_one]

theorem norm : kappa*B p (axis p) (axis p) = 𝟙+𝟙 := by
    have h (x : H p) : B p (axis p) x = B p (out p a o) x + B p (out p b o) x +
        B p (inlet p o) x := by rw [axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left]
    rw [h,(ai p).1,(ai p).2.1,(ai p).2.2,gain]

theorem iso (x y : H p) : B p (evolve p x) (evolve p y) = B p x y := by
    rw [evolve,evolve,ff_lateral_limit_pair]
    exact ff_outlet_rank_pair p _ _ _ _ (norm p)
theorem reversible (x : H p) : undo p (evolve p x) = x ∧ evolve p (undo p x) = x := by
    have f (y : H p) : collide p (collide p y) = y := ff_outlet_rank_involutive p _ _ _ (norm p)
    unfold undo evolve
    rw [show L p (g ext) true (L p (g ext) false (collide p x)) = _ from
        ff_lateral_limit_inverse p (g ext) false _,f,f]
    exact ⟨rfl,ff_lateral_limit_inverse p (g ext) true x⟩

theorem still {j : Port} (h : j ≠ ext) :
    L p (g ext) false (out p j o) = out p j o := by
    apply ff_lateral_limit_off_bank
    intro n
    exact ⟨apart p (Ne.symm h) (housed p ext n) (housed p j o),
        apart p (Ne.symm h) (inside p n) (housed p j o)⟩

theorem before (v x : H p) :
    B p v (collide p x) = B p v x + -(kick p x * B p v (axis p)) := by
    have e : B p (axis p) x = q p x + input p x := by
        rw [axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left]
        rfl
    rw [collide,ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,e]
    rfl

def emitted (x : H p) := B p (out p ext o) (evolve p x)
theorem law (x : H p) :
    read p a (evolve p x) = read p a x + -kick p x ∧
    read p b (evolve p x) = read p b x + -kick p x ∧
    emitted p x = input p x + -kick p x := by
    have r (v : H p) : B p (L p (g ext) false v) (evolve p x) =
        B p v x + -(kick p x * B p v (axis p)) := by
        rw [evolve,ff_lateral_limit_pair,before]
    have l := r (out p a o)
    have t := r (out p b o)
    have u := r (inlet p o)
    rw [still p (by decide),(ai p).1,mul_one] at l
    rw [still p (by decide),(ai p).2.1,mul_one] at t
    rw [show L p (g ext) false (inlet p o) = out p ext o from
        (ff_lateral_limit_arrows p (g ext) o).1,(ai p).2.2,mul_one] at u
    exact ⟨l,t,u⟩

theorem diffFixed (x : H p) : diff p (evolve p x) = diff p x := by
    rw [diff,(law p x).1,(law p x).2.1,neg_add,neg_neg,add_add_add_comm,
        add_comm (-kick p x),add_neg_cancel,add_zero]
    rfl

theorem threeKick (x : H p) :
    kick p x + kick p x + kick p x = (q p x + input p x) + (q p x + input p x) := by
    have e (w : R) : kappa*w+kappa*w+kappa*w = w+w := by
        have h := gain
        rw [left_distrib,mul_one,left_distrib,mul_one] at h
        rw [← right_distrib,← right_distrib,h,right_distrib,one_mul]
    exact e _

local instance : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
local instance : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
theorem nextSum (x : H p) :
    let y := q p (evolve p x)
    y+y+y = -(q p x + ((input p x+input p x)+(input p x+input p x))) := by
    have e : q p (evolve p x) = q p x + -kick p x + -kick p x := by
        rw [q,(law p x).1,(law p x).2.1,add_add_add_comm,← add_assoc]
        rfl
    dsimp only
    rw [e]
    let z := q p x
    let d := kick p x
    have f : (z + -d + -d)+(z + -d + -d)+(z + -d + -d) =
        z+z+z + (-(d+d+d)+ -(d+d+d)) := by
        simp only [neg_add]
        ac_rfl
    rw [f,threeKick]
    simp only [neg_add]
    have h (t u : R) :
        t+t+t+((-t + -u + (-t + -u))+(-t + -u + (-t + -u))) =
        -t + (-u + -u + (-u + -u)) := by
        rw [show t+t+t+((-t + -u + (-t + -u))+(-t + -u + (-t + -u))) =
            (t+ -t)+(t+ -t)+(t+ -t)+(-t + (-u + -u + (-u + -u))) by ac_rfl]
        rw [add_neg_cancel,zero_add,zero_add,zero_add]
    exact h _ _

theorem arrive (x : H p) (j : TreeN) :
    B p (inlet p j) (evolve p x) = B p (inlet p (s j)) x := by
    have e : B p (inlet p (s j)) (axis p) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,axis,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_left,orth p (by decide),orth p (by decide),
            (gram p).2 _ _ (by intro h; cases h),zero_add,zero_add]
    have h : L p (g ext) false (inlet p (s j)) = inlet p j :=
        (ff_lateral_limit_arrows p (g ext) j).2.2.1
    rw [← h,evolve,ff_lateral_limit_pair,before,e,mul_zero,neg_zero,add_zero]

def series (f : TreeN → R) : TreeN → R
    | [] => 𝟘
    | _::n => f o*f o + series (fun j => f (s j)) n

theorem bessel (n : TreeN) (u : TreeN → H p) (h : ffCycleGram p u) (x : H p) :
    series (fun j => B p (u j) x) n ≤ E p x := by
    induction n generalizing u x with
    | nil => exact omegaHaarCompletion_energy_nonneg p x
    | cons k n ih =>
        cases k
        let t := B p (u o) x
        let y := D p x (S p t (u o))
        have g : ffCycleGram p (fun j => u (s j)) :=
            ⟨fun j => h.1 _,fun j l d => h.2 _ _ (by intro e; cases e; exact d rfl)⟩
        have r := ih _ g y
        have f : (fun j => B p (u (s j)) y) = (fun j => B p (u (s j)) x) := by
            funext j
            unfold y
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
                h.2 _ _ (by intro e; cases e),mul_zero,neg_zero,add_zero]
        rw [f] at r
        have z : B p (u o) y = 𝟘 := by
            unfold y t
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
                h.1,mul_one,add_neg_cancel]
        have w : E p y = E p x + -(t*t) := by
            rw [← omegaHaarCompletion_pair_self]
            have l : B p y y = B p x y := by
                change B p (D p x (S p t (u o))) y = _
                rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
                    z,mul_zero,neg_zero,add_zero]
            rw [l]
            unfold y
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
                omegaHaarCompletion_pair_comm p x (u o),omegaHaarCompletion_pair_self]
        have m := TreeR.add_le_add_left (t*t) r
        rw [w,add_comm (E p x),← add_assoc,add_neg_cancel,zero_add] at m
        exact m

def tri (x : R) := x+x+x
def six (x : R) := tri (x+x)
def many (x : R) := six ((x+x)+(x+x))
def stock (x : R) := tri x * tri x

open LocalStar.PolyId
local notation "u" => PE.var o
local notation "v" => PE.var (s o)
local notation "w" => v+v+(v+v)
local notation "d2" => u+ -(v+v)
local notation "u2" => u*u+u*u
local notation "v2" => v*v+v*v
local notation "v8" => (v2+v2)+(v2+v2)

theorem loss (x : H p) :
    six (q p x*q p x) + stock (q p (evolve p x)) ≤ stock (q p x) + many (input p x*input p x) := by
    have e (t : R) : 𝟘 ≤ t*t := by
        apply (TreeR.nonneg_iff _).2
        induction t using TreeR.ind_mkR with
        | h c =>
            apply TreeR.rnonneg_mk
            exact seqNonneg_of_eventually_nonneg o (fun n _ => mul_self_nonneg (c.seq n))
    let t := q p x + -(input p x+input p x)
    have h : six (q p x*q p x) + stock (q p (evolve p x)) + (t*t+t*t) =
        stock (q p x) + many (input p x*input p x) := by
        have l : tri (q p (evolve p x)) = -(q p x+((input p x+input p x)+(input p x+input p x))) :=
            nextSum p x
        rw [stock,l,neg_mul_neg]
        have f : polyCheck ((u2+u2+u2)+(u+w)*(u+w)+(d2*d2+d2*d2))
            ((u+u+u)*(u+u+u)+(v8+v8+v8)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [q p x,input p x]) f
    have m := TreeR.add_le_add (e t) (e t)
    rw [zero_add] at m
    have r := TreeR.add_le_add_left (six (q p x*q p x) + stock (q p (evolve p x))) m
    rw [add_zero,h] at r
    exact r

def path : TreeN → H p → H p
    | [], x => x
    | _::n, x => path n (evolve p x)
theorem invariant (x : H p) (n : TreeN) :
    diff p (path p n x) = diff p x ∧ E p (path p n x) = E p x := by
    induction n generalizing x with
    | nil => exact ⟨rfl,rfl⟩
    | cons h n ih =>
        cases h
        rw [path,(ih _).1,(ih _).2,diffFixed,← omegaHaarCompletion_pair_self,
            iso,omegaHaarCompletion_pair_self]
        exact ⟨rfl,rfl⟩

def trace (x : H p) (n : TreeN) := q p (path p n x)
def incoming (x : H p) (n : TreeN) := B p (inlet p n) x

theorem distribute (x y : R) :
    six (x+y) = six x + six y ∧ many (x+y) = many x + many y := by
    have e (a b : R) : six (a+b) = six a + six b := by unfold six tri; ac_rfl
    refine ⟨e x y,?_⟩
    unfold many
    rw [add_add_add_comm x y x y,add_add_add_comm,e]

theorem budget (n : TreeN) (x : H p) :
    six (series (trace p x) n) + stock (trace p x n) ≤
        stock (q p x) + many (series (incoming p x) n) := by
    induction n generalizing x with
    | nil =>
        change six 𝟘 + stock (q p x) ≤ stock (q p x) + many 𝟘
        simp only [many,six,tri,zero_add,add_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have f : (fun j => incoming p x (s j)) = incoming p (evolve p x) := by
            funext j
            exact (arrive p x j).symm
        have g : (fun j => trace p x (s j)) = trace p (evolve p x) := rfl
        rw [series,series,f,g,(distribute _ _).1,(distribute _ _).2,add_assoc]
        apply TreeR.le_trans (TreeR.add_le_add_left _ (ih (evolve p x)))
        rw [← add_assoc,← add_assoc]
        exact TreeR.add_le_add_right _ (loss p x)

theorem sq (x : R) : 𝟘 ≤ x*x := by
    apply (TreeR.nonneg_iff _).2
    induction x using TreeR.ind_mkR with
    | h c =>
        apply TreeR.rnonneg_mk
        exact seqNonneg_of_eventually_nonneg o (fun n _ => mul_self_nonneg (c.seq n))

theorem bound (n : TreeN) (x : H p) :
    six (series (trace p x) n) ≤ stock (q p x) + many (E p x) := by
    have e := bessel p n _ (gram p) x
    have f := TreeR.add_le_add e e
    have g := TreeR.add_le_add f f
    have h := TreeR.add_le_add g g
    have j := TreeR.add_le_add (TreeR.add_le_add h h) h
    have t := TreeR.add_le_add_left (six (series (trace p x) n)) (sq (tri (trace p x n)))
    rw [add_zero] at t
    exact TreeR.le_trans (TreeR.le_trans t (budget p n x)) (TreeR.add_le_add_left _ j)

theorem grows (z : R) (hz : 𝟘 < z) (m : R) :
    ∃ n : TreeN, m < z*TreeR.natR n := by
    obtain ⟨c,e,k,l,h⟩ := (TreeR.pos_iff z).1 hz
    let r : TreeR.RPosW z := ⟨c,e,⟨k,l,h⟩⟩
    obtain ⟨n,f⟩ := TreeR.archimedean (TreeR.rinvPos z r*m)
    have t := TreeR.mul_lt_mul_of_pos_left hz f
    rw [← mul_assoc,TreeR.mul_rinvPos,one_mul] at t
    exact ⟨n,t⟩

theorem lower (z : R) (f : TreeN → R) (h : ∀ n, z ≤ f n*f n) (n : TreeN) :
    z * TreeR.natR n ≤ series f n := by
    induction n generalizing f with
    | nil =>
        change z * ofQ 𝟘 ≤ 𝟘
        rw [ofQ_zero,mul_zero]
        exact TreeR.le_refl _
    | cons j n ih =>
        cases j
        have e : (TreeR.natR (s n) : R) = 𝟙 + TreeR.natR n := by
            change ofQ (𝟙+natCast n) = _
            rw [ofQ_add,ofQ_one]
            rfl
        change z * TreeR.natR (s n) ≤ _
        rw [e,left_distrib,mul_one]
        exact TreeR.add_le_add (h o) (ih (fun l => f (s l)) (fun l => h (s l)))

theorem noFloor (x : H p) (z : R) (hz : 𝟘 < z) :
    ¬ ∀ n, z ≤ trace p x n * trace p x n := by
    intro h
    obtain ⟨n,l⟩ := grows z hz (stock (q p x) + many (E p x))
    have r := lower z _ h n
    have t : 𝟘 ≤ z*TreeR.natR n := by
        have qn : (𝟘 : R) ≤ TreeR.natR n := by
            unfold TreeR.natR
            rw [← ofQ_zero]
            exact TreeR.ofQ_le_ofQ (natCast_nonneg n)
        have m := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hz) qn
        rw [mul_zero] at m
        exact m
    have e := TreeR.le_trans t r
    have k := TreeR.add_le_add r e
    have j := TreeR.add_le_add e e
    have m := TreeR.add_le_add (TreeR.add_le_add k j) j
    rw [zero_add,add_zero,add_zero,add_zero] at m
    exact TreeR.not_lt_of_le (TreeR.le_trans m (bound p n x)) l

def exclusive (x : H p) (z : R) :=
    (read p a x = 𝟘 ∧ z ≤ read p b x * read p b x) ∨
    (read p b x = 𝟘 ∧ z ≤ read p a x * read p a x)

theorem noLock (x : H p) (z : R) (hz : 𝟘 < z) (t : TreeN) :
    ¬ ∀ n, exclusive p (path p n (path p t x)) z := by
    intro h
    apply noFloor p (path p t x) z hz
    intro n
    unfold trace q
    cases h n with
    | inl l => rw [l.1,zero_add]; exact l.2
    | inr l => rw [l.1,add_zero]; exact l.2

def prepare (l r : R) := A p (S p l (out p a o)) (S p r (out p b o))
theorem prep (l r : R) :
    read p a (prepare p l r) = l ∧ read p b (prepare p l r) = r ∧
    E p (prepare p l r) = l*l + r*r ∧ ∀ n, incoming p (prepare p l r) n = 𝟘 := by
    have e := (omegaHaarCompletion_pair_comm p _ _).trans (ab p)
    have h : B p (S p l (out p a o)) (S p r (out p b o)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,ab,
            mul_zero,mul_zero]
    rw [prepare,Lab.sumEnergy p _ _ h,omegaHaarCompletion_energy_scale,
        omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (out p a o),
        ← omegaHaarCompletion_pair_self p (out p b o),unit,unit,mul_one,mul_one]
    refine ⟨?_,?_,rfl,?_⟩
    · rw [read,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,unit,ab,mul_zero,mul_one,add_zero]
    · rw [read,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,unit,e,mul_zero,mul_one,zero_add]
    · intro n
      rw [incoming,omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
          orth p (by decide),orth p (by decide),mul_zero,mul_zero,zero_add]

theorem dark (l : R) : evolve p (prepare p l (-l)) = prepare p l (-l) := by
    have h : collide p (prepare p l (-l)) = prepare p l (-l) := by
        apply ff_outlet_rank_pass
        obtain ⟨e,f,_,z⟩ := prep p l (-l)
        rw [axis,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left]
        change read p a _ + read p b _ + incoming p _ o = _
        rw [e,f,z,add_neg_cancel,zero_add]
    rw [evolve,h,prepare,ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
        still p (by decide),still p (by decide)]

def alone (x : H p) :=
    (read p a x ≠ 𝟘 ∧ read p b x = 𝟘) ∨ (read p a x = 𝟘 ∧ read p b x ≠ 𝟘)

theorem oneSquare (x : H p) (h : alone p x) :
    q p x*q p x = diff p x*diff p x ∧ diff p x ≠ 𝟘 := by
    unfold q diff
    cases h with
    | inl l =>
        rw [l.2,neg_zero,add_zero]
        exact ⟨rfl,l.1⟩
    | inr l =>
        rw [l.1,zero_add,zero_add,neg_mul_neg]
        refine ⟨rfl,?_⟩
        intro e
        have f := congrArg (fun z : R => -z) e
        rw [neg_neg,neg_zero] at f
        exact l.2 f

theorem noSelection (x : H p) (t : TreeN) :
    ¬ ∀ n, alone p (path p n (path p t x)) := by
    intro h
    let y := path p t x
    have d : diff p y ≠ 𝟘 := (oneSquare p y (h o)).2
    have r : diff p y*diff p y ≤ 𝟘 := by
        apply TreeR.le_of_not_lt
        intro hp
        apply noFloor p y _ hp
        intro n
        rw [trace,(oneSquare p _ (h n)).1,(invariant p y n).1]
        exact TreeR.le_refl _
    exact TreeR.mul_ne_zero' d d (TreeR.le_antisymm r (sq _))

theorem outlet (x : H p) (n : TreeN) :
    B p (out p ext (s n)) (evolve p x) = B p (out p ext n) x := by
    have d : B p (out p ext n) (inlet p o) = 𝟘 := by
        have f : P p (AutoPhase.inlet (g ext)) (inlet p o) = inlet p o :=
            ff_buffer_read_same p (g ext).node (g ext).arity (g ext).inlet o
        rw [← arm p ext n,← f]
        apply omegaHaarCompletion_reminimize_disjoint_pair_zero
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o (g ext).node o (s o) (by decide)
    have z : B p (out p ext n) (axis p) = 𝟘 := by
        rw [axis,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            apart p (by decide) (housed p ext n) (housed p a o),
            apart p (by decide) (housed p ext n) (housed p b o),d,zero_add,zero_add]
    have e : L p (g ext) false (out p ext n) = out p ext (s n) :=
        (ff_lateral_limit_arrows p (g ext) n).2.1
    rw [← e,evolve,ff_lateral_limit_pair,before,z,mul_zero,neg_zero,add_zero]

theorem hold (x : H p) :
    (read p a (evolve p x) = read p a x ∧ read p b (evolve p x) = read p b x) ↔
    input p x = -q p x := by
    rw [(law p x).1,(law p x).2.1]
    constructor
    · intro h
      have e := congrArg (fun z : R => z + -read p a x) h.1
      rw [add_comm (read p a x) (-kick p x),add_assoc,add_neg_cancel,add_zero] at e
      have t := congrArg (fun z : R => -z) e
      rw [neg_neg,neg_zero] at t
      have f := threeKick p x
      rw [t,zero_add,zero_add] at f
      have j := congrArg (fun z : R => Lab.half*z) f
      have d (z : R) : Lab.half*(z+z) = z := by
          have hu := Contact.halves z
          rw [omegaRealTwo,right_distrib,one_mul] at hu
          exact hu
      rw [mul_zero,d] at j
      have r := congrArg (fun z : R => z + -q p x) j.symm
      rw [add_comm (q p x) (input p x),add_assoc,add_neg_cancel,add_zero,zero_add] at r
      exact r
    · intro h
      rw [kick,h,add_neg_cancel,mul_zero,neg_zero,add_zero,add_zero]
      exact ⟨rfl,rfl⟩

def keeps (x : H p) : TreeN → Prop
    | [] => True
    | _::n => (read p a (evolve p x) = read p a x ∧ read p b (evolve p x) = read p b x) ∧
        keeps (evolve p x) n

theorem price (x : H p) (n : TreeN) (h : keeps p x n) :
    series (incoming p x) n = TreeR.natR n * (q p x * q p x) := by
    induction n generalizing x with
    | nil =>
        change 𝟘 = ofQ 𝟘 * _
        rw [ofQ_zero,zero_mul]
    | cons j n ih =>
        cases j
        have f : (fun k => incoming p x (s k)) = incoming p (evolve p x) := by
            funext k
            exact (arrive p x k).symm
        have e : (TreeR.natR (s n) : R) = 𝟙 + TreeR.natR n := by
            change ofQ (𝟙+natCast n) = _
            rw [ofQ_add,ofQ_one]
            rfl
        rw [keeps] at h
        have z : incoming p x o = -q p x := (hold p x).1 h.1
        have r : q p (evolve p x) = q p x := by rw [q,h.1.1,h.1.2]; rfl
        change incoming p x o * incoming p x o + series (fun k => incoming p x (s k)) n = TreeR.natR (s n) * (q p x * q p x)
        rw [f,z,neg_mul_neg,ih _ h.2,r,e,right_distrib,one_mul]

end CNNA.Shared
