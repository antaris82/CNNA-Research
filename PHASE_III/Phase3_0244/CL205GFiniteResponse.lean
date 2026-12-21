import Phase3_0244.CL205GO6Core
import Phase3_0008.LinearSeries

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "W" => ffO6WeightedWindow
local notation "C" => FFO6WindowCore
local notation "w" => ffO6LadderWeight
local notation "E" => omegaHaarCompletion_energy
local notation "T" => r181ResponseEval

variable {p : N} {g : FFLateralSite}

def edgeExpr (p : N) (g : FFLateralSite) (u : TreeN → F) (v : Bool) (j : TreeN) :
    R181ResponseExpr :=
    let a : OmegaHaarAnchorIndex := ⟨g.node,g.arity⟩
    let i := ffBufferWord g.arity g.out
    .scale (u j) (p3jbBlockDyad p a (i (if v then j else s j)) (i (if v then s j else j)))

theorem edge_realized (u : TreeN → F) (v : Bool) (j : TreeN) (x : H p) :
    T p (edgeExpr p g u v j) x = ffO6WindowEdge p g u v j x := by
    let a : OmegaHaarAnchorIndex := ⟨g.node,g.arity⟩
    let i := ffBufferWord g.arity g.out
    change S p (u j) (T p (p3jbBlockDyad p a (i (if v then j else s j))
        (i (if v then s j else j))) x) = _
    rw [p3jb_block_dyad, p3jrDyad, omegaHaarCompletion_scale_mul]
    cases v <;> rfl

def windowExpr (p : N) (g : FFLateralSite) (u : TreeN → F) (v : Bool) :
    TreeN → R181ResponseExpr
    | [] => .scale 𝟘 .unit
    | _ :: k => .sum (windowExpr p g u v k) (edgeExpr p g u v k)

theorem window_realized (u : TreeN → F) (v : Bool) (k : TreeN) (x : H p) :
    T p (windowExpr p g u v k) x = W p g u v k x := by
    induction k with
    | nil => exact omegaHaarCompletion_scale_zero p x
    | cons t k ih =>
        change A p (T p (windowExpr p g u v k) x) (T p (edgeExpr p g u v k) x) =
            A p (W p g u v k x) (ffO6WindowEdge p g u v k x)
        rw [ih, edge_realized]

def actWord (u : TreeN → F) : List Bool → Arm p g → Arm p g
    | [], x => x
    | v :: vs, x => act u v (actWord u vs x)

def exprWord (p : N) (g : FFLateralSite) (u : TreeN → F) (k : TreeN) :
    List Bool → R181ResponseExpr
    | [] => .unit
    | v :: vs => .product (windowExpr p g u v k) (exprWord p g u k vs)

def allowance : List Bool → TreeN → TreeN
    | [], k => k
    | _ :: vs, k => s (allowance vs k)

theorem word_support (u : TreeN → F) (vs : List Bool) (x : Arm p g) {k : TreeN}
    (h : C p g k (read x)) : C p g (allowance vs k) (read (actWord u vs x)) := by
    induction vs with
    | nil => exact h
    | cons v vs ih =>
        change C p g (s (allowance vs k)) (read (act u v (actWord u vs x)))
        rw [act_from_support u v _ ih]
        exact ff_o6_weighted_window_range _ _ _ _ _ _

theorem word_exact (u : TreeN → F) (vs : List Bool) (x : Arm p g) {k l : TreeN}
    (h : C p g k (read x)) (hl : TreeN.PathLE (allowance vs k) l) :
    T p (exprWord p g u l vs) (read x) = read (actWord u vs x) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hs := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self (allowance vs k))) hl
        change T p (windowExpr p g u v l) (T p (exprWord p g u l vs) (read x)) =
            read (act u v (actWord u vs x))
        rw [ih hs, window_realized, act_from_support u v _ (core_mono hs (word_support u vs x h))]

theorem response_ball_bound (p : N) (f : R181ResponseExpr) (b : F) :
    ∃ c : F, ∀ x : H p, E p x ≤ b → E p (T p f x) ≤ c := by
    induction f generalizing b with
    | unit => exact ⟨b,fun _ h => h⟩
    | sector a =>
        exact ⟨b,fun x h => TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p a x) h⟩
    | sum f t hf ht =>
        obtain ⟨c,hc⟩ := hf b
        obtain ⟨d,hd⟩ := ht b
        refine ⟨omegaRealTwo*c + omegaRealTwo*d,fun x h => ?_⟩
        exact TreeR.le_trans (p3h_energy_add_bound p (T p f x) (T p t x))
            (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hc x h))
              (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hd x h)))
    | scale r f hf =>
        obtain ⟨c,hc⟩ := hf b
        refine ⟨r*r*c,fun x h => ?_⟩
        change E p (S p r (T p f x)) ≤ _
        rw [omegaHaarCompletion_energy_scale]
        exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg r) (hc x h)
    | product f t hf ht =>
        obtain ⟨d,hd⟩ := ht b
        obtain ⟨c,hc⟩ := hf d
        exact ⟨c,fun x h => hc (T p t x) (hd x h)⟩

theorem no_single_response (p : N) (g : FFLateralSite) (r : F) (hr : 𝟘 < r) (v : Bool)
    (f : R181ResponseAlgebra p) :
    ∃ x : Arm p g, E p (read x) = 𝟙 ∧
        E p (r181AlgebraRep p f (read x)) < E p (read (act (w r) v x)) := by
    induction f using Quot.ind with
    | mk t =>
        obtain ⟨c,hc⟩ := response_ball_bound p t 𝟙
        obtain ⟨x,hx,hlt⟩ := arm_no_energy_bound r hr c v p g
        refine ⟨x,hx,?_⟩
        exact TreeR.lt_of_le_of_lt (hc (read x) (by rw [hx]; exact TreeR.le_refl _)) hlt

theorem cyclic_vacuum (r : F) (hr : 𝟘 < r) (R : H p → Prop)
    (hv : R (X p g o)) (hz : R (Z p))
    (hs : ∀ (c : F) (x : H p), R x → R (S p c x))
    (ha : ∀ x y, R x → R y → R (A p x y))
    (hu : ∀ x : Arm p g, R (read x) → R (read (act (w r) false x))) :
    ∀ x : Arm p g, R (read x) := by
    have hm (j : TreeN) : R (X p g j) := by
        induction j with
        | nil => exact hv
        | cons t j ih =>
            cases t
            obtain ⟨a,ht⟩ := TreeR.exists_inv_of_apart (arm_weight_apart r hr j)
            have h := hs a _ (hu (mode p g j) ih)
            rw [raise_mode, omegaHaarCompletion_scale_mul, mul_comm a, ht,
                omegaHaarCompletion_scale_one] at h
            exact h
    intro x
    obtain ⟨k,hk⟩ := arm_support x
    have ind (y : H p) (hy : C p g k y) : R y := by
        induction hy with
        | zero => exact hz
        | mode j _ => exact hm j
        | scale c _ ih => exact hs c _ ih
        | add _ _ ix iy => exact ha _ _ ix iy
    exact ind _ hk

end LocalStar.Rootless.PaperG
