import Phase3_0244.CL205GFiniteResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "X" => ffLateralOut

variable {p : N} {g : FFLateralSite}

def stretch (r : F) : Arm p g → Arm p g :=
    Quot.lift (fun x : ArmRep p g => put ⟨x.size,_,FFO6WindowCore.scale r x.supported⟩)
        (fun _ _ h => Quot.sound (congrArg (S p r) h))

def joinRep (x y : ArmRep p g) : Arm p g :=
    put ⟨TreeN.maxN x.size y.size,_,FFO6WindowCore.add
        (core_mono (TreeN.le_maxN_left _ _) x.supported)
        (core_mono (TreeN.le_maxN_right _ _) y.supported)⟩

def joinLeft (x : ArmRep p g) : Arm p g → Arm p g :=
    Quot.lift (joinRep x) (fun _ _ h => Quot.sound (congrArg (A p x.vec) h))

def plus : Arm p g → Arm p g → Arm p g :=
    Quot.lift joinLeft (by
        intro a b h
        funext x
        induction x using Quot.ind with
        | mk c => exact Quot.sound (congrArg (fun y => A p y c.vec) h))

theorem stretch_read (r : F) (x : Arm p g) : read (stretch r x) = S p r (read x) := by
    induction x using Quot.ind with
    | mk a => rfl

theorem plus_read (x y : Arm p g) : read (plus x y) = A p (read x) (read y) := by
    induction x using Quot.ind with
    | mk a =>
        induction y using Quot.ind with
        | mk b => rfl

def form (x y : Arm p g) := B p (read x) (read y)

theorem form_comm (x y : Arm p g) : form x y = form y x :=
    omegaHaarCompletion_pair_comm _ _ _

theorem modes_ext (x y : Arm p g)
    (h : ∀ j, form (mode p g j) x = form (mode p g j) y) : x = y := by
    obtain ⟨k,hx⟩ := arm_support x
    obtain ⟨l,hy⟩ := arm_support y
    apply read_injective
    exact ff_o6_core_ext p g (TreeN.maxN k l) _ _
        (core_mono (TreeN.le_maxN_left _ _) hx) (core_mono (TreeN.le_maxN_right _ _) hy)
        (fun j _ => h j)

structure Op (p : N) (g : FFLateralSite) where
    run : Arm p g → Arm p g
    back : Arm p g → Arm p g
    adj : ∀ x y, form (run x) y = form x (back y)

def unit (p : N) (g : FFLateralSite) : Op p g := ⟨id,id,fun _ _ => rfl⟩

def star (a : Op p g) : Op p g :=
    ⟨a.back,a.run,fun x y => by rw [form_comm, ← a.adj, form_comm]⟩

def prod (a b : Op p g) : Op p g :=
    ⟨fun x => a.run (b.run x),fun x => b.back (a.back x),fun x y => by rw [a.adj,b.adj]⟩

def sum (a b : Op p g) : Op p g :=
    ⟨fun x => plus (a.run x) (b.run x),fun x => plus (a.back x) (b.back x),by
        intro x y
        unfold form
        rw [plus_read,plus_read,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right]
        exact congr (congrArg (fun z : F => (z + ·)) (a.adj x y)) (b.adj x y)⟩

def scale (r : F) (a : Op p g) : Op p g :=
    ⟨fun x => stretch r (a.run x),fun x => stretch r (a.back x),by
        intro x y
        unfold form
        rw [stretch_read,stretch_read,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right]
        exact congrArg (r * ·) (a.adj x y)⟩

theorem op_ext (a b : Op p g) (h : ∀ j, read (a.run (mode p g j)) =
        read (b.run (mode p g j))) : a = b := by
    have e : a.back = b.back := by
        funext x
        apply modes_ext
        intro j
        rw [← a.adj,← b.adj,read_injective _ _ (h j)]
    have f : a.run = b.run := by
        funext x
        apply modes_ext
        intro j
        rw [form_comm,a.adj,e,← b.adj,form_comm]
    cases a
    cases b
    cases e
    cases f
    rfl

theorem run_scale (a : Op p g) (r : F) (x : Arm p g) :
    a.run (stretch r x) = stretch r (a.run x) := by
    apply modes_ext
    intro j
    rw [form_comm,a.adj,form_comm _ (stretch r (a.run x))]
    unfold form
    rw [stretch_read,stretch_read,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left]
    exact congrArg (r * ·) (a.adj x _).symm

theorem run_add (a : Op p g) (x y : Arm p g) :
    a.run (plus x y) = plus (a.run x) (a.run y) := by
    apply modes_ext
    intro j
    rw [form_comm,a.adj,form_comm _ (plus (a.run x) (a.run y))]
    unfold form
    rw [plus_read,plus_read,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left]
    exact congr (congrArg (fun z : F => (z + ·)) (a.adj x (mode p g j)).symm) (a.adj y (mode p g j)).symm

def liftUp (p : N) (g : FFLateralSite) (u : TreeN → F) : Op p g :=
    ⟨act u false,act u true,arm_adjoint u⟩

def shift (p : N) (g : FFLateralSite) := liftUp p g (fun _ => 𝟙)

def line (p : N) (g : FFLateralSite) (i j : TreeN) : Op p g :=
    ⟨fun x => stretch (form (mode p g j) x) (mode p g i),
     fun y => stretch (form (mode p g i) y) (mode p g j),by
        intro x y
        unfold form
        rw [stretch_read,stretch_read,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (read x),mul_comm]⟩

theorem line_realized (p : N) (g : FFLateralSite) (i j : TreeN) :
    ∃ a : R181ResponseAlgebra p, ∀ x : Arm p g,
        r181AlgebraRep p a (read x) = read ((line p g i j).run x) := by
    let m := ffBufferWord g.arity g.out
    let a := p3jbBlockDyad p ⟨g.node,g.arity⟩ (m i) (m j)
    refine ⟨r181AlgebraClass p a,fun x => ?_⟩
    change r181ResponseEval p a (read x) = read (stretch (form (mode p g j) x) (mode p g i))
    unfold a
    rw [p3jb_block_dyad,stretch_read]
    rfl

theorem prod_sum (a b c : Op p g) :
    prod a (sum b c) = sum (prod a b) (prod a c) := by
    apply op_ext
    intro j
    exact congrArg read (run_add a (b.run (mode p g j)) (c.run (mode p g j)))

theorem prod_scale (a b : Op p g) (r : F) :
    prod a (scale r b) = scale r (prod a b) := by
    apply op_ext
    intro j
    exact congrArg read (run_scale a r (b.run (mode p g j)))

theorem sum_prod (a b c : Op p g) :
    prod (sum a b) c = sum (prod a c) (prod b c) := op_ext _ _ (fun _ => rfl)

theorem scale_prod (a b : Op p g) (r : F) :
    prod (scale r a) b = scale r (prod a b) := op_ext _ _ (fun _ => rfl)

theorem star_prod (a b : Op p g) : star (prod a b) = prod (star b) (star a) := rfl

theorem star_star (a : Op p g) : star (star a) = a := rfl

theorem star_sum (a b : Op p g) : star (sum a b) = sum (star a) (star b) := rfl

theorem star_scale (r : F) (a : Op p g) : star (scale r a) = scale r (star a) := rfl

theorem adj_mode (j : TreeN) :
    (star (shift p g)).run (mode p g (s j)) = mode p g j := by
    apply read_injective
    change read (act (fun _ => 𝟙) true (mode p g (s j))) = X p g j
    rw [lower_mode,omegaHaarCompletion_scale_one]

theorem shift_mode (j : TreeN) :
    (shift p g).run (mode p g j) = mode p g (s j) := by
    apply read_injective
    change read (act (fun _ => 𝟙) false (mode p g j)) = X p g (s j)
    rw [raise_mode,omegaHaarCompletion_scale_one]

def nullvec (p : N) (g : FFLateralSite) : Arm p g := stretch 𝟘 (mode p g o)

theorem nullvec_read : read (nullvec p g) = omegaHaarCompletion_zero p := by
    rw [nullvec,stretch_read,omegaHaarCompletion_scale_zero]

theorem run_null (a : Op p g) : a.run (nullvec p g) = nullvec p g := by
    unfold nullvec
    rw [run_scale]
    apply read_injective
    rw [stretch_read,stretch_read,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]

theorem adj_null : (star (shift p g)).run (mode p g o) = nullvec p g := by
    apply read_injective
    rw [nullvec_read]
    exact lower_vacuum (fun _ => 𝟙)

theorem shift_isometry (p : N) (g : FFLateralSite) :
    prod (star (shift p g)) (shift p g) = unit p g := by
    apply op_ext
    intro j
    change read ((star (shift p g)).run ((shift p g).run (mode p g j))) = read (mode p g j)
    rw [shift_mode,adj_mode]

def bottom (p : N) (g : FFLateralSite) := line p g o o

def tail (p : N) (g : FFLateralSite) := prod (shift p g) (star (shift p g))

def vac (a : Op p g) := form (mode p g o) (a.run (mode p g o))

theorem bottom_action (x : Arm p g) :
    (bottom p g).run x = stretch (form (mode p g o) x) (mode p g o) := rfl

theorem bottom_star : star (bottom p g) = bottom p g := rfl

theorem bottom_tail (p : N) (g : FFLateralSite) : sum (bottom p g) (tail p g) = unit p g := by
    apply op_ext
    intro j
    change read (plus ((bottom p g).run (mode p g j))
        ((shift p g).run ((star (shift p g)).run (mode p g j)))) = read (mode p g j)
    rw [plus_read,bottom_action,stretch_read]
    change A p (S p (B p (X p g o) (X p g j)) (X p g o)) _ = X p g j
    cases j with
    | nil =>
        change A p (S p (B p (X p g o) (X p g o)) (X p g o)) (read ((shift p g).run ((star (shift p g)).run (mode p g o)))) = X p g o
        rw [ff_o6_lateral_unit,omegaHaarCompletion_scale_one,adj_null,run_null,nullvec_read,
            omegaHaarCompletion_add_zero]
    | cons t j =>
        cases t
        have h : B p (X p g o) (X p g (s j)) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.out).2 o (s j)
                (fun he => TreeN.lt_irrefl _ (he ▸ TreeN.zero_lt_succ j))
        change A p (S p (B p (X p g o) (X p g (s j))) (X p g o)) (read ((shift p g).run ((star (shift p g)).run (mode p g (s j))))) = X p g (s j)
        rw [h,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,adj_mode,shift_mode]
        rfl

theorem bottom_sandwich (a : Op p g) :
    prod (prod (bottom p g) a) (bottom p g) = scale (vac a) (bottom p g) := by
    apply op_ext
    intro j
    change read ((bottom p g).run (a.run ((bottom p g).run (mode p g j)))) =
        read (stretch (vac a) ((bottom p g).run (mode p g j)))
    rw [bottom_action (mode p g j),run_scale,run_scale,bottom_action,
        stretch_read,stretch_read,stretch_read,stretch_read,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm]
    rfl

end LocalStar.Rootless.PaperG.Dynamics
