import Phase3_0244.CL205GGround
import Phase3_0244.CL205GStateSelection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "R" => r181AlgebraRep
local notation "M" => r181AlgebraMul
local notation "D" => r181AlgebraAdd
local notation "L" => r181AlgebraScale
local notation "I" => r181AlgebraOne
local notation "J" => r181AlgebraStar
local notation "Alg" => R181ResponseAlgebra
local notation "S" => omegaHaarCompletion_scale

def point (p : N) (g : FFLateralSite) : Alg p :=
    let i := ffBufferWord g.arity g.out o
    r181AlgebraClass p (p3jbBlockDyad p ⟨g.node,g.arity⟩ i i)

def fullVac (p : N) (g : FFLateralSite) := r185VectorState p (X p g o)

theorem full_state (p : N) (g : FFLateralSite) : GRealState p (fullVac p g) :=
    ⟨r185VectorState_one p _ (ff_o6_lateral_unit p g o),r185VectorState_add p _,
        fun r a => r185VectorState_scale p _ a r,r185VectorState_star p _,r185VectorState_positive p _⟩

theorem point_read (p : N) (g : FFLateralSite) (x : H p) :
    R p (point p g) x = S p (B p (X p g o) x) (X p g o) :=
    p3jb_block_dyad p ⟨g.node,g.arity⟩ (ffBufferWord g.arity g.out o)
        (ffBufferWord g.arity g.out o) x

theorem point_arm (p : N) (g : FFLateralSite) (x : Arm p g) :
    R p (point p g) (read x) = read ((bottom p g).run x) := by
    rw [point_read,bottom_action,stretch_read]
    rfl

theorem point_vac (p : N) (g : FFLateralSite) : fullVac p g (point p g) = 𝟙 := by
    unfold fullVac r185VectorState
    rw [point_read,ff_o6_lateral_unit,omegaHaarCompletion_scale_one,ff_o6_lateral_unit]

theorem point_sandwich (p : N) (g : FFLateralSite) (a : Alg p) :
    M p (M p (point p g) a) (point p g) = L p (fullVac p g a) (point p g) := by
    apply r181AlgebraRep_injective p
    funext x
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep,r181AlgebraScale_rep,point_read,
        point_read,r181AlgebraRep_scale,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_scale_mul,mul_comm]
    rfl

theorem point_star (p : N) (g : FFLateralSite) : J p (point p g) = point p g := by
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [← r181AlgebraStar_adjoint,point_read,point_read,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p y,mul_comm]

theorem point_square (p : N) (g : FFLateralSite) :
    M p (point p g) (point p g) = point p g := by
    apply r181AlgebraRep_injective p
    funext x
    rw [r181AlgebraMul_rep,point_read,point_read,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,mul_one]

theorem point_unique (p : N) (g : FFLateralSite) (f : Alg p → F) (hf : GRealState p f)
    (hp : f (point p g) = 𝟙) : f = fullVac p g := by
    let P := point p g
    let q := D p (I p) (L p (-𝟙) P)
    have hq : J p q = q := by
        unfold q P
        rw [r181AlgebraStar_add,r181AlgebraStar_scale,point_star]
        rfl
    have hs (r : F) (x y : Alg p) : M p (L p r x) y = L p r (M p x y) := by
        apply r181AlgebraRep_injective p
        funext z
        rw [r181AlgebraMul_rep,r181AlgebraScale_rep,r181AlgebraScale_rep,r181AlgebraMul_rep]
    have hk (a : Alg p) : f (M p q a) = f a + -f (M p P a) := by
        unfold q
        rw [r181AlgebraAdd_mul,r181AlgebraOne_mul,hs,hf.add,hf.scale,neg_mul,one_mul]
    have h0 : gStateForm p f q q = 𝟘 := by
        unfold gStateForm
        rw [hq]
        have h := hf.symmetric (M p q P)
        rw [r181AlgebraStar_mul,hq,hk,show J p P = P from point_star _ _,
            show M p P P = P from point_square _ _,add_neg_cancel] at h
        rw [hk,h,neg_zero,add_zero]
        unfold q P
        rw [hf.add,hf.unit,hf.scale,hp,mul_one,add_neg_cancel]
    have hl (a : Alg p) : f (M p P a) = f a := by
        have h := g_state_null_left hf q a h0
        unfold gStateForm at h
        rw [hq,hk] at h
        exact add_right_cancel ((add_neg_cancel _).trans h.symm)
    have hr (a : Alg p) : f (M p a P) = f a := by
        rw [← hf.symmetric (M p a P),r181AlgebraStar_mul,
            show J p P = P from point_star _ _,hl,hf.symmetric]
    funext a
    have h := congrArg f (point_sandwich p g a)
    rw [hr,hl,hf.scale,hp,mul_one] at h
    exact h

def Compatible {p : N} {g : FFLateralSite} (f : Alg p → F) (w : Op p g → F) : Prop :=
    ∀ a b, (∀ x : Arm p g, R p a (read x) = read (b.run x)) → f a = w b

theorem full_compatible (p : N) (g : FFLateralSite) :
    Compatible (fullVac p g) (vac (g := g)) := by
    intro a b h
    exact congrArg (B p (X p g o)) (h (mode p g o))

theorem global_iff (p : N) (g : FFLateralSite) (f : Alg p → F) (hf : GRealState p f)
    (w : Op p g → F) (hw : State w) (hg : Ground w) :
    Compatible f w ↔ f = fullVac p g := by
    rw [(ground_iff hw).mp hg]
    constructor
    · intro h
      apply point_unique p g f hf
      rw [h _ _ (point_arm p g),← full_compatible p g _ _ (point_arm p g),point_vac]
    · intro h
      rw [h]
      exact full_compatible p g

def swap (p : N) (g : FFLateralSite) : Alg p :=
    r181AlgebraClass p (ffBufferCycle p g.node g.arity
        (ffBufferWord g.arity g.out) (TreeN.succ o))

theorem swap_read (p : N) (g : FFLateralSite) (x : H p) :
    R p (swap p g) x = ffLateralCycle p (X p g) (TreeN.succ o) x :=
    ff_buffer_eval_cycle p g.node g.arity (ffBufferWord g.arity g.out) _ x
        (ff_buffer_arm_gram p g.node g.arity g.out)

theorem swap_isometry (p : N) (g : FFLateralSite) :
    M p (J p (swap p g)) (swap p g) = I p := by
    apply r181AlgebraRep_injective p
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [r181AlgebraMul_rep,← r181AlgebraStar_adjoint,swap_read,swap_read,r181AlgebraOne_rep]
    exact ff_cycle_pair_preserved p _ (ff_buffer_arm_gram p g.node g.arity g.out) _ _ _

theorem swap_loss (p : N) (g : FFLateralSite) :
    fullVac p g (M p (M p (J p (swap p g)) (point p g)) (swap p g)) = 𝟘 := by
    have hh : R p (swap p g) (X p g o) = X p g (TreeN.succ o) := by
        rw [swap_read]
        exact ff_cycle_advance p _ (ff_buffer_arm_gram p g.node g.arity g.out) _ _
            (TreeN.zero_lt_succ _)
    have ho : B p (X p g o) (X p g (TreeN.succ o)) = 𝟘 :=
        (ff_buffer_arm_gram p g.node g.arity g.out).2 o (TreeN.succ o) (fun h => nomatch h)
    unfold fullVac r185VectorState
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep,← r181AlgebraStar_adjoint,hh,
        point_read,ho,omegaHaarCompletion_scale_zero,omegaHaarCompletion_pair_zero_right]

theorem no_inner_extension (p : N) (g : FFLateralSite) (f : Alg p → F) (hf : GRealState p f)
    (w : Op p g → F) (hw : State w) (hg : Ground w) (hi : GInnerInvariant p f) :
    ¬ Compatible f w := by
    intro hc
    have h := hi (swap p g) (point p g) (swap_isometry _ _)
    rw [(global_iff p g f hf w hw hg).mp hc,swap_loss,point_vac] at h
    exact TreeR.zero_ne_one h

end LocalStar.Rootless.PaperG.Dynamics
