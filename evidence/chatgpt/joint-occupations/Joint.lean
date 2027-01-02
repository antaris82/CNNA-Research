import Source
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.Powered (basis gram orth Channel)
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
namespace CNNA.Joint
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add

inductive Slot where
    | empty | light | matter | loaded
    deriving DecidableEq
open Slot
abbrev State := Slot × Slot
abbrev Table := State → F
def arm : Slot → Channel
    | empty => (false,.light)
    | light => (true,.light)
    | matter => (false,.atom)
    | loaded => (true,.atom)
def depth : Slot → TreeN
    | empty => o
    | light => s o
    | matter => s (s o)
    | loaded => s (s (s o))
variable (p : N)
def mode (j : State) := basis p (arm j.1) (depth j.2)
def view (x : H p) (j : State) := B p (mode p j) x
theorem diag (j : State) : B p (mode p j) (mode p j) = 𝟙 :=
    (gram p (arm j.1)).1 _
theorem cross {i j : State} (h : i ≠ j) : B p (mode p i) (mode p j) = 𝟘 := by
    by_cases q : arm i.1 = arm j.1
    · have r : depth i.2 ≠ depth j.2 := by
          intro e
          have f {a b : Slot} (g : arm a = arm b) : a = b := by
              cases a <;> cases b <;> first | rfl | cases g
          have t {a b : Slot} (g : depth a = depth b) : a = b := by
              cases a <;> cases b <;> first | rfl | cases g
          exact h (Prod.ext (f q) (t e))
      unfold mode
      rw [q]
      exact (gram p _).2 _ _ r
    exact orth p q _ _
structure Link where
    first : State
    last : State
    diff : first ≠ last
def act (u : Link) (k : F) :=
    r174AmbientRotation p (mode p u.first) (mode p u.last) (turn k)
theorem frame (u : Link) : r170OrthonormalFrame p (mode p u.first) (mode p u.last) :=
    ⟨diag p _,diag p _,cross p (Ne.symm u.diff)⟩
theorem pair (u : Link) (k : F) (x y : H p) :
    B p (act p u k x) (act p u k y) = B p x y :=
    r174AmbientRotation_pair p _ _ x y (frame p u) _ (turn_unit k)
def calcPair (u : Link) (k : F) (f : Table) :=
    M (turn k) (f u.first,f u.last)
def update (u : Link) (k : F) (f : Table) (j : State) :=
    if j = u.first then (calcPair u k f).1
    else if j = u.last then (calcPair u k f).2 else f j
theorem project (u : Link) (k : F) (x : H p) :
    view p (act p u k x) = update u k (view p x) := by
    have e : (view p (act p u k x) u.first,view p (act p u k x) u.last) =
            calcPair u k (view p x) := by
        unfold calcPair view
        rw [omegaHaarCompletion_pair_comm p (mode p u.first),
            omegaHaarCompletion_pair_comm p (mode p u.last),
            omegaHaarCompletion_pair_comm p (mode p u.first) x,
            omegaHaarCompletion_pair_comm p (mode p u.last) x]
        exact r174AmbientRotation_coord p _ _ _ (frame p u) _
    funext j
    unfold update
    by_cases l : j = u.first
    · rw [ite_eq_left l,l]; exact congrArg Prod.fst e
    rw [ite_eq_right l]
    by_cases r : j = u.last
    · rw [ite_eq_left r,r]; exact congrArg Prod.snd e
    rw [ite_eq_right r]
    have h := pair p u k (mode p j) x
    unfold act at h
    rw [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ (cross p l) (cross p r)] at h
    exact h

def left (b : Slot) : Link := ⟨(light,b),(matter,b),by intro e;cases e⟩
def right (a : Slot) : Link := ⟨(a,light),(a,matter),by intro e;cases e⟩
def split : Slot → Link
    | empty => ⟨(light,empty),(empty,light),by decide⟩
    | light => ⟨(loaded,empty),(matter,light),by decide⟩
    | matter => ⟨(light,matter),(empty,loaded),by decide⟩
    | loaded => ⟨(loaded,matter),(matter,loaded),by decide⟩
def sweep (g : Slot → Link) (k : F) (x : H p) :=
    act p (g loaded) k (act p (g matter) k (act p (g light) k (act p (g empty) k x)))
def applyFour (g : Slot → Link) (k : F) (f : Table) :=
    update (g loaded) k (update (g matter) k (update (g light) k (update (g empty) k f)))
theorem readFour (g : Slot → Link) (k : F) (x : H p) :
    view p (sweep p g k x) = applyFour g k (view p x) := by
    rw [sweep,project,project,project,project];rfl
theorem iso (g : Slot → Link) (k : F) (x y : H p) :
    B p (sweep p g k x) (sweep p g k y) = B p x y := by
    unfold sweep
    rw [pair,pair,pair,pair]
def step (k a b : F) (x : H p) := sweep p right b (sweep p left a (sweep p split k x))
def path (k a b : F) (x : H p) (n : TreeN) := UnaryPath.iterate (step p k a b) n x
theorem pairing (k a b : F) (x y : H p) (n : TreeN) :
    B p (path p k a b x n) (path p k a b y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (step p k a b (path p k a b x n)) (step p k a b (path p k a b y n)) = _
        rw [step,step,iso,iso,iso,ih]
def count : Slot → TreeN
    | empty => o
    | light | matter => s o
    | loaded => s (s o)
def grade (j : State) := count j.1 + count j.2
def Sector (n : TreeN) (f : Table) := ∀ j, grade j ≠ n → f j = 𝟘
theorem stable {n : TreeN} {f : Table} (h : Sector n f) (u : Link)
        (e : grade u.first = grade u.last) (k : F) : Sector n (update u k f) := by
    intro j q
    have z (r : grade u.first ≠ n) : calcPair u k f = (𝟘,𝟘) := by
        rw [calcPair,h _ r,h u.last (by rw [← e];exact r),Source.still]
    unfold update
    by_cases a : j = u.first
    · subst j;rw [ite_eq_left rfl,z q]
    rw [ite_eq_right a]
    by_cases b : j = u.last
    · subst j;rw [ite_eq_left rfl,z (by rw [e];exact q)]
    rw [ite_eq_right b,h j q]
theorem conserved {n : TreeN} {f : Table} (h : Sector n f) (g : Slot → Link)
        (e : ∀ i, grade (g i).first = grade (g i).last) (k : F) : Sector n (applyFour g k f) :=
    stable (stable (stable (stable h _ (e empty) k) _ (e light) k)
        _ (e matter) k) _ (e loaded) k
theorem invariant {n : TreeN} {x : H p} (h : Sector n (view p x)) (k a b : F) (m : TreeN) :
    Sector n (view p (path p k a b x m)) := by
    induction m with
    | nil => exact h
    | cons i m ih =>
        cases i
        change Sector n (view p (step p k a b (path p k a b x m)))
        rw [step,readFour,readFour,readFour]
        exact conserved (conserved (conserved ih split (by intro j;cases j <;> rfl) k)
            left (by intro j;rfl) a) right (by intro j;rfl) b
def seed (j : State) (t : F) := S p t (mode p j)
def single (t : F) := seed p (light,empty) t
def two (t : F) := seed p (light,light) t
theorem seedRead (j : State) (t : F) :
    view p (seed p j t) = fun i => if i = j then t else 𝟘 := by
    funext i
    rw [view,seed,omegaHaarCompletion_pair_scale_right]
    by_cases h : i = j
    · rw [ite_eq_left h,h,diag,mul_one]
    rw [ite_eq_right h,cross p h,mul_zero]
theorem unitSeed (j : State) (t : F) : B p (seed p j t) (seed p j t) = t*t := by
    rw [seed,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,diag,mul_one]
theorem pureSeed (j : State) (t : F) : Sector (grade j) (view p (seed p j t)) := by
    intro i h
    rw [seedRead]
    exact ite_eq_right (fun e => h (congrArg grade e))
def DoubleDark (f : Table) :=
    f (matter,matter) = 𝟘 ∧ f (matter,loaded) = 𝟘 ∧
    f (loaded,matter) = 𝟘 ∧ f (loaded,loaded) = 𝟘
theorem noDouble (t k a b : F) (n : TreeN) :
    DoubleDark (view p (path p k a b (single p t) n)) := by
    have e := invariant p (pureSeed p (light,empty) t) k a b n
    exact ⟨e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)⟩
def optical (f : Table) := (f (light,empty),f (empty,light))
def stored (f : Table) := (f (matter,empty),f (empty,matter))
def residual (f : Table) := (f (light,light),f (matter,matter))
theorem splitRead (k : F) (f : Table) :
    optical (applyFour split k f) = M (turn k) (optical f) ∧
    stored (applyFour split k f) = stored f ∧ residual (applyFour split k f) = residual f :=
    ⟨rfl,rfl,rfl⟩
theorem readContacts (a b : F) (f : Table) :
    let w := applyFour right b (applyFour left a f)
    let u := M (turn a) (f (light,empty),f (matter,empty))
    let v := M (turn b) (f (empty,light),f (empty,matter))
    optical w = (u.1,v.1) ∧ stored w = (u.2,v.2) := ⟨rfl,rfl⟩
theorem signals (k a b t : F) :
    let w := view p (step p k a b (single p t))
    let l := (turn k).1*t
    let r := (turn k).2*t
    optical w = ((turn a).1*l,(turn b).1*r) ∧
    stored w = ((turn a).2*l,(turn b).2*r) := by
    dsimp only
    rw [step,readFour,readFour,readFour,single,seedRead]
    let f : Table := fun i => if i = (light,empty) then t else 𝟘
    have e := readContacts a b (applyFour split k f)
    have h : optical (applyFour split k f) = ((turn k).1*t,(turn k).2*t) :=
        (splitRead k f).1.trans (Source.fromEmpty k t)
    have j : stored (applyFour split k f) = (𝟘,𝟘) := rfl
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    have u := congrArg Prod.fst j
    have v := congrArg Prod.snd j
    dsimp only [optical,stored] at l r u v
    dsimp only at e
    rw [l,r,u,v,Source.fromEmpty,Source.fromEmpty] at e
    exact e
theorem twoCapture (k t : F) :
    view p (step p k 𝟙 𝟙 (two p t)) (matter,matter) = t := by
    rw [step,readFour,readFour,readFour,two,seedRead]
    let f : Table := fun i => if i = (light,light) then t else 𝟘
    let w := applyFour split k f
    change (M (turn 𝟙)
        ((M (turn 𝟙) (w (light,light),w (matter,light))).2,
         (M (turn 𝟙) (w (light,matter),w (matter,matter))).2)).2 = t
    simp only [turn_one,CNNA.OmegaCellTreeN.quarter,r173RotationMul,one_mul,zero_mul,add_zero]
    rfl
theorem matched (k t : F) :
    let w := view p (step p k 𝟙 𝟙 (single p t))
    optical w = (𝟘,𝟘) ∧ stored w = M (turn k) (t,𝟘) := by
    have e := signals p k 𝟙 𝟙 t
    dsimp only at e ⊢
    rw [e.1,e.2,Source.fromEmpty,turn_one]
    simp only [OmegaCellTreeN.quarter,zero_mul,one_mul,and_self]
theorem weight (k t : F) :
    r173RotationNorm (stored (view p (step p k 𝟙 𝟙 (single p t)))) = t*t := by
    rw [(matched p k t).2,r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from turn_unit k,one_mul]
    simp only [r173RotationNorm,zero_mul,add_zero]
theorem coexist {k t : F} (h : Source.Genuine k) (u : Source.Live t) :
    let f := view p (step p k 𝟙 𝟙 (single p t))
    Source.Live (stored f).1 ∧ Source.Live (stored f).2 ∧ DoubleDark f := by
    dsimp only
    rw [(matched p k t).2,Source.fromEmpty]
    exact ⟨TreeR.apart_mul (Source.direct h.2) u,TreeR.apart_mul (Source.transverse h.1) u,
        noDouble p t k 𝟙 𝟙 (s o)⟩
theorem unmarked (k t : F) :
    optical (view p (step p k 𝟘 𝟘 (single p t))) = M (turn k) (t,𝟘) := by
    rw [(signals p k 𝟘 𝟘 t).1,Source.fromEmpty,turn_zero]
    simp only [r173RotationOne,one_mul]
def recombine (k : F) (x : H p) :=
    r174AmbientRotation p (mode p (light,empty)) (mode p (empty,light))
        (r173RotationInv (turn k)) x
theorem interferes (k t : F) :
    optical (view p (recombine p k (step p k 𝟘 𝟘 (single p t)))) = (t,𝟘) := by
    have q (x : H p) : optical (view p (recombine p k x)) =
            M (r173RotationInv (turn k)) (optical (view p x)) := by
        unfold optical view
        rw [omegaHaarCompletion_pair_comm p (mode p (light,empty)),
            omegaHaarCompletion_pair_comm p (mode p (empty,light)),
            omegaHaarCompletion_pair_comm p (mode p (light,empty)) x,
            omegaHaarCompletion_pair_comm p (mode p (empty,light)) x]
        exact r174AmbientRotation_coord p _ _ _ (frame p (split empty)) _
    rw [q,unmarked,← r173Rotation_mul_assoc,r173Rotation_mul_comm (r173RotationInv _),
        r173Rotation_mul_inv _ (turn_unit _),r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]

def rotateSlot (k : F) (v : Slot → F) : Slot → F
    | empty => v empty
    | loaded => v loaded
    | light => (M (turn k) (v light,v matter)).1
    | matter => (M (turn k) (v light,v matter)).2
theorem row (k : F) (f : Table) (i j : Slot) :
    applyFour right k f (i,j) = rotateSlot k (fun l => f (i,l)) j := by
    cases i <;> cases j <;> rfl
theorem col (k : F) (f : Table) (i j : Slot) :
    applyFour left k f (i,j) = rotateSlot k (fun l => f (l,j)) i := by
    cases i <;> cases j <;> rfl
def mix (a b x y : F) := a*x+b*y
theorem exchange (a b c d x y z w : F) :
    mix a b (mix c d x y) (mix c d z w) = mix c d (mix a b x z) (mix a b y w) := by
    simp only [mix,left_distrib]
    rw [mul_left_comm a c,mul_left_comm a d,mul_left_comm b c,mul_left_comm b d,
        add_add_add_comm]
theorem commute (a b : F) (f : Table) :
    applyFour right b (applyFour left a f) = applyFour left a (applyFour right b f) := by
    funext j
    rcases j with ⟨i,j⟩
    rw [row,col a (applyFour right b f)]
    simp only [col,row]
    cases i <;> cases j <;> first | rfl | skip
    all_goals
        simp only [rotateSlot,r173RotationMul,← neg_mul]
        exact exchange _ _ _ _ _ _ _ _
def marginal (f : Table) (i j : Slot) :=
    (f (empty,i)*f (empty,j) + f (loaded,i)*f (loaded,j)) +
    (f (light,i)*f (light,j) + f (matter,i)*f (matter,j))
theorem preserved (a : F) (f : Table) (i j : Slot) :
    marginal (applyFour left a f) i j = marginal f i j := by
    have e := r173Rotation_dot_identity (turn a).1 (turn a).2
        (f (light,i)) (f (matter,i)) (f (light,j)) (f (matter,j))
    have h := turn_unit a
    unfold r173RotationUnit r173RotationNorm at h
    rw [h,one_mul] at e
    simp only [marginal,col,rotateSlot,r173RotationMul,e]
theorem remote (x : H p) (k a c b : F) :
    marginal (view p (step p k a b x)) = marginal (view p (step p k c b x)) := by
    unfold step
    simp only [readFour,commute]
    funext i j
    rw [preserved,preserved]

def mark (j : State) (x : H p) := S p (view p x j) (mode p j)
def both (x : H p) :=
    A p (A p (mark p (matter,matter) x) (mark p (matter,loaded) x))
        (A p (mark p (loaded,matter) x) (mark p (loaded,loaded) x))
theorem selfAdjoint (x y : H p) : B p (both p x) y = B p x (both p y) := by
    have u (j : State) : B p (mark p j x) y = B p x (mark p j y) := by
        rw [mark,mark,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_comm p x,view,view,mul_comm]
    simp only [both,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,u]
theorem bothRead (x : H p) (j : State) :
    view p (both p x) j =
    ((if j = (matter,matter) then view p x (matter,matter) else 𝟘) +
     (if j = (matter,loaded) then view p x (matter,loaded) else 𝟘)) +
    ((if j = (loaded,matter) then view p x (loaded,matter) else 𝟘) +
     (if j = (loaded,loaded) then view p x (loaded,loaded) else 𝟘)) := by
    have e (i : State) : B p (mode p j) (mark p i x) =
        if j = i then view p x i else 𝟘 := congrFun (seedRead p i (view p x i)) j
    rw [both,view,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,e,e,e,e]
theorem projection (x : H p) : both p (both p x) = both p x := by
    have f (i j : Slot) (hi : i = matter ∨ i = loaded) (hj : j = matter ∨ j = loaded) :
            mark p (i,j) (both p x) = mark p (i,j) x := by
        rw [mark,mark,bothRead]
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
            simp only [Prod.mk.injEq,reduceCtorEq,and_self,false_and,and_false,
                ite_true,ite_false,add_zero,zero_add]
    rw [both,f matter matter (.inl rfl) (.inl rfl),f matter loaded (.inl rfl) (.inr rfl),
        f loaded matter (.inr rfl) (.inl rfl),f loaded loaded (.inr rfl) (.inr rfl)]
    rfl
theorem jointZero (t k a b : F) (n : TreeN) :
    both p (path p k a b (single p t) n) = omegaHaarCompletion_zero p := by
    obtain ⟨e,f,g,h⟩ := noDouble p t k a b n
    simp only [both,mark,e,f,g,h,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
theorem jointTwo (k t : F) :
    view p (both p (step p k 𝟙 𝟙 (two p t))) (matter,matter) = t := by
    rw [bothRead]
    simp only [Prod.mk.injEq,reduceCtorEq,and_self,false_and,and_false,
        ite_true,ite_false,add_zero,twoCapture]

def Axes (f : Table) := ∀ i j, i ≠ empty → j ≠ empty → f (i,j) = 𝟘
def Quiet (T : (Slot → F) → Slot → F) :=
    ∀ v, (∀ i, i ≠ empty → v i = 𝟘) → ∀ i, i ≠ empty → T v i = 𝟘
def separate (U V : (Slot → F) → Slot → F) (f : Table) (j : State) :=
    V (fun b => U (fun a => f (a,b)) j.1) j.2
theorem localVacuum {U V : (Slot → F) → Slot → F} {f : Table}
        (u : Quiet U) (v : Quiet V) (h : Axes f) : Axes (separate U V f) := by
    intro i j hi hj
    exact v _ (fun b hb => u _ (fun a ha => h a b ha hb) i hi) j hj
theorem oneAxis {f : Table} (h : Sector (s o) f) : Axes f := by
    intro i j hi hj
    apply h
    cases i <;> cases j <;> first | exact False.elim (hi rfl) | exact False.elim (hj rfl) | decide
theorem noJoint {U V : (Slot → F) → Slot → F} (u : Quiet U) (v : Quiet V) (k t : F) :
    DoubleDark (separate U V (view p (sweep p split k (single p t)))) := by
    rw [readFour]
    have h : Sector (s o) (applyFour split k (view p (single p t))) :=
        conserved (pureSeed p (light,empty) t) split (by intro j;cases j <;> rfl) k
    have e := localVacuum u v (oneAxis h)
    exact ⟨e _ _ (by decide) (by decide),e _ _ (by decide) (by decide),
        e _ _ (by decide) (by decide),e _ _ (by decide) (by decide)⟩
theorem uniqueVector {x y : H p} (a : B p x x = B p y x) (b : B p x y = B p y y) : x = y := by
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    have e : B p (omegaHaarCompletion_difference p x y) (omegaHaarCompletion_difference p x y) = 𝟘 := by
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_left,a,b,add_neg_cancel,add_neg_cancel,neg_zero,add_zero]
    exact ((omegaHaarCompletion_pair_self_zero p _).mp e).trans (omegaHaarCompletion_zero_pinned p).symm
def alternatives (l r : F) :=
    A p (seed p (matter,empty) l) (seed p (empty,matter) r)
theorem exactlyStored (k t : F) :
    step p k 𝟙 𝟙 (single p t) = alternatives p ((turn k).1*t) ((turn k).2*t) := by
    let x := step p k 𝟙 𝟙 (single p t)
    let l := (turn k).1*t
    let r := (turn k).2*t
    let y := alternatives p l r
    have f : stored (view p x) = (l,r) := (matched p k t).2.trans (Source.fromEmpty _ _)
    have h : B p x x = t*t := (pairing p k 𝟙 𝟙 (single p t) (single p t) (s o)).trans
        (unitSeed p _ t)
    have g := weight p k t
    change r173RotationNorm (stored (view p x)) = _ at g
    rw [f] at g
    change l*l+r*r = t*t at g
    have e : B p (mode p (matter,empty)) x = l := congrArg Prod.fst f
    have q : B p (mode p (empty,matter)) x = r := congrArg Prod.snd f
    have j : B p y x = t*t := by
        unfold y alternatives seed
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,e,q,g]
    have z : B p y y = t*t := by
        unfold y alternatives seed
        simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,diag,
            cross p (show (matter,empty) ≠ (empty,matter) by decide),
            cross p (show (empty,matter) ≠ (matter,empty) by decide),
            mul_one,mul_zero,add_zero,zero_add,g]
    exact uniqueVector p (h.trans j.symm) ((omegaHaarCompletion_pair_comm p x y).trans (j.trans z.symm))

def pump (i : Slot) : Link := ⟨(i,empty),(i,matter),by intro e;cases e⟩
theorem falseDouble (t : F) :
    view p (sweep p pump 𝟙 (step p 𝟘 𝟙 𝟙 (single p t))) (matter,matter) = t := by
    let x := step p 𝟘 𝟙 𝟙 (single p t)
    have h : view p x (matter,empty) = t := by
        have g := (matched p 𝟘 t).2
        rw [turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at g
        exact congrArg Prod.fst g
    rw [readFour]
    change (M (turn 𝟙) (view p x (matter,empty),view p x (matter,matter))).2 = t
    rw [turn_one,h]
    simp only [OmegaCellTreeN.quarter,r173RotationMul,one_mul,zero_mul,add_zero]

def representative : TreeN → State
    | [] => (empty,empty)
    | [_] => (light,empty)
    | [_,_] => (light,light)
    | [_,_,_] => (loaded,light)
    | _ => (loaded,loaded)
def ConstantAlong {T : Type} (f : State → T) (g : Slot → Link) :=
    ∀ j, f (g j).first = f (g j).last
theorem components {T : Type} (f : State → T)
        (l : ConstantAlong f left) (r : ConstantAlong f right) (h : ConstantAlong f split)
        (j : State) : f j = f (representative (grade j)) := by
    rcases j with ⟨i,j⟩
    cases i <;> cases j
    · rfl
    · exact (h empty).symm
    · exact (r empty).symm.trans (h empty).symm
    · exact (h matter).symm.trans (r light).symm
    · rfl
    · rfl
    · exact (r light).symm
    · exact (l loaded).trans ((h loaded).symm.trans (r loaded).symm)
    · exact (l empty).symm
    · exact (l light).symm
    · exact (l matter).symm.trans (r light).symm
    · exact (h loaded).symm.trans (r loaded).symm
    · exact (h light).trans (l light).symm
    · rfl
    · exact (r loaded).symm
    · rfl
theorem completeLabel {T : Type} (f : State → T)
        (l : ConstantAlong f left) (r : ConstantAlong f right) (h : ConstantAlong f split)
        {i j : State} (q : grade i = grade j) : f i = f j := by
    rw [components f l r h i,components f l r h j,q]

theorem inputRow (f : Table) (k a b : F) :
    let w := applyFour right b (applyFour left a (applyFour split k f))
    let l := M (turn a) ((M (turn k) (optical f)).1,(stored f).1)
    let r := M (turn b) ((M (turn k) (optical f)).2,(stored f).2)
    optical w = (l.1,r.1) ∧ stored w = (l.2,r.2) := by
    have e := readContacts a b (applyFour split k f)
    have l := congrArg Prod.fst (splitRead k f).1
    have r := congrArg Prod.snd (splitRead k f).1
    have h := congrArg Prod.fst (splitRead k f).2.1
    have g := congrArg Prod.snd (splitRead k f).2.1
    dsimp only [optical] at l r
    dsimp only [stored] at h g
    dsimp only at e
    rw [l,r,h,g] at e
    exact e
theorem transfer (a : F) (x : H p) :
    view p (step p 𝟙 a 𝟙 x) (empty,matter) = view p x (light,empty) := by
    rw [step,readFour,readFour,readFour]
    have e := congrArg Prod.snd (inputRow (view p x) 𝟙 a 𝟙).2
    rw [turn_one] at e
    simp only [OmegaCellTreeN.quarter,r173RotationMul,one_mul,zero_mul,add_zero] at e
    exact e
theorem feedback (a : F) :
    let x := seed p (matter,empty) 𝟙
    let w := step p 𝟙 a 𝟙 x
    view p (step p 𝟙 a 𝟙 w) (empty,matter) = -(turn a).2 := by
    dsimp only
    rw [transfer,step,readFour,readFour,readFour,seedRead]
    let f : Table := fun i => if i = (matter,empty) then 𝟙 else 𝟘
    have e := congrArg Prod.fst (inputRow f 𝟙 a 𝟙).1
    have q : optical f = (𝟘,𝟘) := rfl
    have h : stored f = (𝟙,𝟘) := rfl
    rw [q,h,Source.still] at e
    simp only [r173RotationMul,mul_zero,mul_one,zero_add] at e
    exact e
end CNNA.Joint
