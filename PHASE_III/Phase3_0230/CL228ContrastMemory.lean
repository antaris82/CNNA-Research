import Phase3_0225.CL223JoinedMean

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ContrastMemory
open MeanResponse JoinedMean SharedTicks JoinedStar

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)

variable (p : N) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i

def C (x : H) : H := contrast p (T x) (S x)

theorem outputs (x : H) : A (M x) (C p i x) = T x ∧ D (M x) (C p i x) = S x :=
    symmetric_recovery p (T x) (S x)

theorem M_self (x w : H) : B x (M w) = B (M x) w := (actual p i).self x w

theorem C_self (x w : H) : B x (C p i w) = B (C p i x) w := by
    unfold C contrast
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
      first_self,second_self]

theorem M_add (x w : H) : M (A x w) = A (M x) (M w) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        M_self,M_self]

theorem C_add (x w : H) : C p i (A x w) = A (C p i x) (C p i w) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [C_self,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        C_self,C_self]

theorem M_zero : M Z = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

theorem C_zero : C p i Z = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [C_self,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

theorem CM (x : H) : C p i (M x) = Z := by
    obtain ⟨hl,hr⟩ := output_stable p i x
    unfold C contrast
    rw [hl,hr,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
        omegaHaarCompletion_scale_zeroVector]

theorem MC (x : H) : M (C p i x) = Z := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,C_self,CM,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

theorem orthogonal (x w : H) : B (M x) (C p i w) = 𝟘 := by
    rw [C_self,CM,omegaHaarCompletion_pair_zero_left]

theorem split_pair (x w : H) : B (M x) (M w) + B (C p i x) (C p i w) = B x w := by
    have ht (a b : H) : B (T a) (T b) = B a b := by rw [first_self,first_square]
    exact paired_outputs p T S ht (second_pair p i) x w

theorem split_energy (x : H) : E (M x) + E (C p i x) = E x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      ← omegaHaarCompletion_pair_self,split_pair]

theorem recover (x : H) : A (M x) (C p i (C p i x)) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have h := split_pair p i u x
    rw [M_self,stops,← M_self] at h
    rw [omegaHaarCompletion_pair_add_right,C_self]
    exact h

theorem C_square (x : H) : C p i (C p i x) = D x (M x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have h := congrArg (B u) (recover p i x)
    rw [omegaHaarCompletion_pair_add_right] at h
    rw [omegaHaarCompletion_pair_difference_right,← h,add_comm,← add_assoc,neg_add_cancel,zero_add]

theorem C_range (w : H) : (∃ x : H, C p i x = w) ↔ M w = Z := by
    constructor
    · rintro ⟨x,rfl⟩
      exact MC p i x
    · intro hw
      have h := recover p i w
      rw [hw,omegaHaarCompletion_zero_add] at h
      exact ⟨C p i w,h⟩

theorem C_kernel (x : H) : C p i x = Z ↔ Stable p i x := by
    constructor
    · intro h
      apply ((actual p i).fixed _).mp
      have hr := recover p i x
      rw [h,C_zero,omegaHaarCompletion_add_zero] at hr
      exact hr
    · intro h
      have he : M x = x := ((actual p i).fixed _).mpr h
      exact (congrArg (C p i) he.symm).trans (CM p i x)

def lift (v : H × H) : H × H :=
    (A (M v.1) (C p i v.2), A (C p i v.1) (M v.2))

def joint (v u : H × H) : F := B v.1 u.1 + B v.2 u.2

theorem blank (x : H) : lift p i (x,Z) = (M x,C p i x) := by
    change (A (M x) (C p i Z),A (C p i x) (M Z)) = _
    rw [C_zero,M_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem lift_square (v : H × H) : lift p i (lift p i v) = v := by
    rcases v with ⟨x,a⟩
    unfold lift
    dsimp only
    rw [M_add,C_add,C_add,M_add,stops,stops,MC,MC,CM,CM,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_zero_add,recover,omegaHaarCompletion_add_comm p (C p i (C p i a)),recover]

theorem lift_self (v u : H × H) : joint p v (lift p i u) = joint p (lift p i v) u := by
    unfold joint lift
    dsimp only
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        M_self,M_self,C_self,C_self,add_add_add_comm]

theorem lift_pair (v u : H × H) : joint p (lift p i v) (lift p i u) = joint p v u := by
    rw [lift_self,lift_square]

theorem lift_energy (x a : H) :
    E (lift p i (x,a)).1 + E (lift p i (x,a)).2 = E x + E a := by
    have h := lift_pair p i (x,a) (x,a)
    unfold joint at h
    simp only [omegaHaarCompletion_pair_self] at h
    exact h

theorem stable_first (x a : H) : M (lift p i (x,a)).1 = M x := by
    change M (A (M x) (C p i a)) = _
    rw [M_add,stops,MC,omegaHaarCompletion_add_zero]

theorem stable_second (x a : H) : M (lift p i (x,a)).2 = M a := by
    change M (A (C p i x) (M a)) = _
    rw [M_add,stops,MC,omegaHaarCompletion_zero_add]

theorem alternating (x : H) (n : TreeN) :
    run (lift p i) (x,Z) (TreeN.two*n) = (x,Z) ∧
    run (lift p i) (x,Z) (TreeN.succ (TreeN.two*n)) = (M x,C p i x) := by
    have h := even (lift p i) (lift_square p i) (x,Z) n
    refine ⟨h,?_⟩
    change lift p i (run (lift p i) (x,Z) (TreeN.two*n)) = _
    rw [h,blank]

theorem classify (x a u v : H) :
    lift p i (x,a) = (u,v) ↔ lift p i (u,v) = (x,a) := by
    constructor
    · intro h
      rw [← h,lift_square]
    · intro h
      rw [← h,lift_square]

theorem decode (u v : H) (hu : M u = u) (hv : M v = Z) :
    lift p i (u,v) = (A u (C p i v),Z) := by
    have hc : C p i u = Z := (congrArg (C p i) hu.symm).trans (CM p i u)
    change (A (M u) (C p i v),A (C p i u) (M v)) = _
    rw [hu,hc,hv,omegaHaarCompletion_zero_add]

theorem image_exact (u v : H) :
    (∃ x : H, M x = u ∧ C p i x = v) ↔ M u = u ∧ M v = Z := by
    constructor
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨stops p i x,MC p i x⟩
    · rintro ⟨hu,hv⟩
      have h := (classify p i (A u (C p i v)) Z u v).mpr (decode p i u v hu hv)
      rw [blank] at h
      exact ⟨_,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem sum_channel (x a : H) :
    A (lift p i (x,a)).1 (lift p i (x,a)).2 = T (A x a) := by
    change A (A (M x) (C p i a)) (A (C p i x) (M a)) = _
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,add_add_add_comm,
        add_comm (B w (C p i a)) (B w (M a)),← omegaHaarCompletion_pair_add_right,
        ← omegaHaarCompletion_pair_add_right p w (M a),(outputs p i x).1,(outputs p i a).1,
        first_self,first_self,first_self,omegaHaarCompletion_pair_add_right]

theorem difference_channel (x a : H) :
    D (lift p i (x,a)).1 (lift p i (x,a)).2 = S (D x a) := by
    change D (A (M x) (C p i a)) (A (C p i x) (M a)) = _
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,neg_add,add_add_add_comm,
        ← omegaHaarCompletion_pair_difference_right,(outputs p i x).2,
        second_self,second_self,omegaHaarCompletion_pair_difference_right,
        ← second_self p i w a,← (outputs p i a).2,
        omegaHaarCompletion_pair_difference_right,neg_add,neg_neg,add_comm (B w (C p i a))]

theorem first_mean (x : H) : M (T x) = M x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,first_self,(output_stable p i u).1,← M_self]

theorem second_mean (x : H) : M (S x) = M x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,second_self,(output_stable p i u).2,← M_self]

def steps (l : List Bool) (x : H) : H :=
    l.foldl (fun w b => if b then T w else S w) x

theorem steps_keep (l : List Bool) (x : H) : M (steps p i l x) = M x := by
    induction l generalizing x with
    | nil => rfl
    | cons b l ih =>
        cases b
        · exact (ih (S x)).trans (second_mean p i x)
        · exact (ih (T x)).trans (first_mean p i x)

private theorem fixed_word {α : Type} (f g : α → α) (x : α) (hf : f x = x) (hg : g x = x)
    (l : List Bool) : l.foldl (fun w b => if b then f w else g w) x = x := by
    induction l with
    | nil => rfl
    | cons b l ih =>
        cases b
        · exact (congrArg (l.foldl (fun w c => if c then f w else g w)) hg).trans ih
        · exact (congrArg (l.foldl (fun w c => if c then f w else g w)) hf).trans ih

theorem steps_after (l : List Bool) (x : H) : steps p i l (M x) = M x :=
    fixed_word T S (M x) (output_stable p i x).1 (output_stable p i x).2 l

theorem no_return (l : List Bool) :
    steps p i l (M (y p i)) = Z ∧ steps p i l (M (probe p i)) = z p i := by
    rw [steps_after,steps_after,erased,selected]
    exact ⟨rfl,rfl⟩

theorem contrast_y : C p i (y p i) = G (y p i) := by
    have h := (outputs p i (y p i)).1
    rw [erased,omegaHaarCompletion_zero_add] at h
    exact h.trans (y_first p i)

theorem contrast_z : C p i (z p i) = Z :=
    (C_kernel p i _).mpr ⟨z_first p i,z_second p i⟩

theorem split_probe : lift p i (probe p i,Z) = (z p i,G (y p i)) := by
    rw [blank,selected,probe,C_add,contrast_y,contrast_z,omegaHaarCompletion_add_zero]

theorem return_probe : lift p i (z p i,G (y p i)) = (probe p i,Z) := by
    rw [← split_probe,lift_square]

theorem probe_distinct : T (probe p i) ≠ probe p i := by
    intro he
    apply phase_separation p i
    rw [probe_second]
    exact congrArg (D1 p i) he

theorem probe_unstable : M (probe p i) ≠ probe p i := by
    intro he
    have h := (output_stable p i (probe p i)).1
    rw [he] at h
    exact probe_distinct p i h

theorem second_step_mismatch :
    (lift p i (lift p i (probe p i,Z))).1 ≠ M (M (probe p i)) := by
    rw [lift_square,stops]
    exact Ne.symm (probe_unstable p i)

theorem contrast_first (x : H) : C p i (T x) = D x (M x) := by
    have hc := (outputs p i (T x)).1
    rw [first_mean,first_square] at hc
    apply omegaHaarCompletion_pair_ext p
    intro w
    have h := congrArg (B w) hc
    rw [omegaHaarCompletion_pair_add_right] at h
    rw [omegaHaarCompletion_pair_difference_right,← h,add_comm,← add_assoc,neg_add_cancel,zero_add]

theorem other_contrast : C p i (T (probe p i)) = y p i := by
    rw [contrast_first,selected,probe]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem other_split : lift p i (T (probe p i),Z) = (z p i,y p i) := by
    rw [blank,first_mean,selected,other_contrast]

theorem equal_budgets :
    let a := T (probe p i)
    let b := probe p i
    a ≠ b ∧ M a = M b ∧ E a = E b ∧ E (C p i a) = E (C p i b) := by
    have h : E (T (probe p i)) = E (probe p i) := by
        rw [← omegaHaarCompletion_pair_self,first_self,first_square,
            omegaHaarCompletion_pair_self]
    refine ⟨probe_distinct p i,first_mean p i _,h,?_⟩
    have hg := split_energy p i (T (probe p i))
    rw [first_mean,h,← split_energy p i (probe p i)] at hg
    exact add_left_cancel hg

theorem memory_required {K : Type} (a : H → K) (restore : H → K → H)
    (h : ∀ x, restore (M x) (a x) = x) (x w : H) (hw : M x = M w) :
    a x = a w ↔ x = w := by
    constructor
    · intro he
      have hh := h x
      rw [hw,he,h] at hh
      exact hh.symm
    · exact congrArg a

theorem memory_distinguishes {K : Type} (a : H → K) (restore : H → K → H)
    (h : ∀ x, restore (M x) (a x) = x) :
    a (T (probe p i)) ≠ a (probe p i) := by
    intro he
    exact probe_distinct p i ((memory_required p i a restore h _ _ (first_mean p i _)).mp he)

theorem no_energy_decoder :
    ¬ ∃ restore : H → F → F → H, ∀ x, restore (M x) (E x) (E (C p i x)) = x := by
    rintro ⟨restore,hr⟩
    obtain ⟨hne,hm,he,hc⟩ := equal_budgets p i
    have hx := hr (T (probe p i))
    rw [hm,he,hc,hr] at hx
    exact hne hx.symm

theorem memory_gram {K : Type} (a : H → K) (form : K → K → F)
    (h : ∀ x w, B (M x) (M w) + form (a x) (a w) = B x w) (x w : H) :
    form (a x) (a w) = B (C p i x) (C p i w) :=
    add_left_cancel ((h x w).trans (split_pair p i x w).symm)

theorem memory_on_kernel {K : Type} (a : H → K) (form : K → K → F)
    (h : ∀ x w, B (M x) (M w) + form (a x) (a w) = B x w) (x w : H) (hx : M x = Z) :
    form (a x) (a w) = B x w := by
    have he := h x w
    rw [hx,omegaHaarCompletion_pair_zero_left,zero_add] at he
    exact he

theorem erased_kernel (x : H) (hx : M x = Z) :
    C p i (C p i x) = x ∧ E (C p i x) = E x := by
    have h := recover p i x
    rw [hx,omegaHaarCompletion_zero_add] at h
    refine ⟨h,?_⟩
    have hg := split_pair p i x x
    rw [hx,omegaHaarCompletion_pair_zero_left,zero_add,omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_self] at hg
    exact hg

theorem reduced_run (x : H) (n : TreeN) :
    run M x (TreeN.succ n) = M x := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      cases c
      change M (run M x (TreeN.succ n)) = M x
      rw [ih,stops]

theorem stable_throughout (v : H × H) (n : TreeN) :
    M (run (lift p i) v n).1 = M v.1 ∧ M (run (lift p i) v n).2 = M v.2 := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons c n ih =>
      cases c
      exact ⟨(stable_first p i (run (lift p i) v n).1 (run (lift p i) v n).2).trans ih.1,
        (stable_second p i (run (lift p i) v n).1 (run (lift p i) v n).2).trans ih.2⟩

theorem permanent_read_excludes_return {K : Type} (embed : H → K) (evolve : K → K)
    (observe : K → H) (initial : ∀ x, observe (embed x) = x)
    (hmatch : ∀ x n, observe (run evolve (embed x) n) = run M x n)
    (x : H) (hx : M x ≠ x) (n : TreeN) :
    run evolve (embed x) (TreeN.succ n) ≠ embed x := by
    intro he
    have h := hmatch x (TreeN.succ n)
    rw [he,initial,reduced_run] at h
    exact hx h.symm

theorem no_periodic_lift {K : Type} (embed : H → K) (evolve : K → K) (observe : K → H)
    (initial : ∀ x, observe (embed x) = x)
    (hmatch : ∀ x n, observe (run evolve (embed x) n) = run M x n) (n : TreeN) :
    ¬ ∀ v, run evolve v (TreeN.succ n) = v := by
    intro he
    exact permanent_read_excludes_return p i embed evolve observe initial hmatch
      (probe p i) (probe_unstable p i) n (he _)

end LocalStar.Rootless.ContrastMemory
