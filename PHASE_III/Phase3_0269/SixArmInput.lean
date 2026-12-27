import Phase3_0269.SixArmBridge


open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
namespace CNNA.SixArm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

variable (p : N) (c : Site)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "W" => cl104U p h c.l

def arriving (f : FFLateralSite) : TreeN → V p
    | [] => X p f o
    | _::j => Y p f j

local notation "P" => arriving p g
local notation "Q" => arriving p h

theorem incoming_coords (x : V p) (j : TreeN) :
    inlet p c x j = (B p (P j) x,B p (Q j) x) := by
    cases j <;> rfl

theorem same_mode (f : FFLateralSite) (j : TreeN) :
    B p (arriving p f j) (arriving p f j) = 𝟙 := by
    cases j with
    | nil => exact cl104_gVV p f o
    | cons _ j => exact cl104_gWW p f j

theorem other_mode (f : FFLateralSite) {i j : TreeN} (hne : i ≠ j) :
    B p (arriving p f i) (arriving p f j) = 𝟘 := by
    cases i with
    | nil =>
        cases j with
        | nil => exact (hne rfl).elim
        | cons _ j => exact cl104_gVW p f o j
    | cons u i =>
        cases j with
        | nil => exact cl104_gWV p f i o
        | cons v j =>
            cases u
            cases v
            exact cl104_gWWne p f i j (fun e => hne (congrArg TreeN.succ e))

theorem apart (i j : TreeN) : B p (P i) (Q j) = 𝟘 := by
    cases i with
    | nil =>
        cases j with
        | nil => exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut (fun e => c.g.outOut (congrArg Child.idx e)) o o
        | cons _ j => exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn (fun e => c.g.outIn (congrArg Child.idx e)) o j
    | cons _ i =>
        cases j with
        | nil => exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.secondOut (fun e => c.g.inOut (congrArg Child.idx e)) i o
        | cons _ j => exact ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.inlet c.g.secondIn (fun e => c.g.inIn (congrArg Child.idx e)) i j

theorem disjoint_bank (f : FFLateralSite) (k : Child (r248Arity f.arity))
    (ho : k.idx ≠ f.out.idx) (hi : k.idx ≠ f.inlet.idx) (j : TreeN) :
    B p (cl104U p f k) (arriving p f j) = 𝟘 := by
    cases j with
    | nil => exact cl104_gUV p f k ho o
    | cons _ j => exact cl104_gUW p f k hi j

theorem disjoint_tape (f : FFLateralSite) (i j : TreeN) :
    B p (X p f (s i)) (arriving p f j) = 𝟘 := by
    cases j with
    | nil => exact cl104_gVVne p f (s i) o (TreeN.succ_ne_zero i)
    | cons _ j => exact cl104_gVW p f (s i) j

theorem other_tape (i j : TreeN) :
    B p (X p g (s i)) (Q j) = 𝟘 ∧ B p (X p h (s i)) (P j) = 𝟘 := by
    cases j with
    | nil => exact ⟨ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut (fun e => c.g.outOut (congrArg Child.idx e)) (s i) o,
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.out (fun e => c.g.outOut (congrArg Child.idx e.symm)) (s i) o⟩
    | cons _ j => exact ⟨ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn (fun e => c.g.outIn (congrArg Child.idx e)) (s i) j,
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.g.first.inlet (fun e => c.g.inOut (congrArg Child.idx e.symm)) (s i) j⟩

def replace (x : V p) (j : TreeN) (v : C) : V p :=
    A p (r169Frame p (P j) (Q j) (v.1 + -B p (P j) x) (v.2 + -B p (Q j) x)) x

theorem same_inlet (x : V p) (j : TreeN) (v : C) :
    inlet p c (replace p c x j v) j = v := by
    have hr := (omegaHaarCompletion_pair_comm p (Q j) (P j)).trans (apart p c j j)
    rw [incoming_coords]
    simp only [replace,omegaHaarCompletion_pair_add_right,r169Frame_pair_right,
        same_mode,apart,hr,mul_zero,mul_one,zero_add,add_zero,LocalStar.sub_add_cancel']

theorem unaffected (x : V p) (j : TreeN) (v : C) (y : V p)
    (hy : B p y (P j) = 𝟘) (hz : B p y (Q j) = 𝟘) :
    B p y (replace p c x j v) = B p y x := by
    rw [replace,omegaHaarCompletion_pair_add_right,r169Frame_pair_right,
        hy,hz,mul_zero,mul_zero,zero_add,zero_add]

theorem other_inlet (x : V p) {i j : TreeN} (hne : i ≠ j) (v : C) :
    inlet p c (replace p c x j v) i = inlet p c x i := by
    rw [incoming_coords,incoming_coords]
    exact Prod.ext (unaffected p c x j v _ (other_mode p g hne) (apart p c i j))
        (unaffected p c x j v _ ((omegaHaarCompletion_pair_comm _ _ _).trans (apart p c j i))
            (other_mode p h hne))

theorem same_source (x : V p) (j : TreeN) (v : C) :
    bank p c (replace p c x j v) = bank p c x :=
    Prod.ext (unaffected p c x j v U (disjoint_bank p g c.k c.ko c.ki j)
        (disjoint_bank p h c.k c.lo c.li j))
        (unaffected p c x j v W (disjoint_bank p g c.l c.fo c.fi j)
            (disjoint_bank p h c.l c.so c.si j))

theorem same_tape (x : V p) (j : TreeN) (v : C) :
    tape p c (replace p c x j v) = tape p c x := by
    funext i
    exact Prod.ext (unaffected p c x j v _ (disjoint_tape p g i j) (other_tape p c i j).1)
        (unaffected p c x j v _ (other_tape p c i j).2 (disjoint_tape p h i j))

def assign (u : C) : List (TreeN × C) → V p
    | [] => prepare p c u
    | (j,v)::xs => replace p c (assign u xs) j v

def assigned : List (TreeN × C) → JointStep.Stream
    | [] => fun _ => czero
    | (j,v)::xs => fun i => if i = j then v else assigned xs i

theorem read_assign (u : C) (xs : List (TreeN × C)) :
    read p c (assign p c u xs) = ⟨u,assigned xs,fun _ => czero⟩ := by
    induction xs with
    | nil => exact read_prepare p c u
    | cons d xs ih =>
        obtain ⟨j,v⟩ := d
        have hi : inlet p c (assign p c u xs) = assigned xs := congrArg JointStep.State.inlet ih
        have hx : bank p c (assign p c u xs) = u := congrArg JointStep.State.x ih
        have ht : tape p c (assign p c u xs) = fun _ => czero := congrArg JointStep.State.stored ih
        rw [read,assign,same_tape,same_source,hx,ht]
        congr 1
        funext i
        change _ = if i = j then v else assigned xs i
        by_cases he : i = j
        · rw [ite_eq_left he,he,same_inlet]
        · rw [ite_eq_right he,other_inlet p c _ he,hi]

def three (x v w t : C) : V p :=
    assign p c x [(o,v),(s o,w),(s (s o),t)]

theorem read_three (x v w t : C) :
    read p c (three p c x v w t) =
        ⟨x, JointStep.push v (JointStep.push w (JointStep.push t (fun _ => czero))), fun _ => czero⟩ := by
    rw [three,read_assign]
    congr 1
    funext j
    cases j with
    | nil => rfl
    | cons k j =>
        cases k
        cases j with
        | nil => rfl
        | cons k j =>
            cases k
            cases j with
            | nil => rfl
            | cons k j => cases k; rfl

end CNNA.SixArm
