import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G567HaarSkewOperatorBracket
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics
open Energy PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "halfR" => TreeR.ofQ (eps (K := QStar) TreeN.one)

def responseSkew (p : N) (X : R181ResponseExpr) (x : H p) :=
    S p halfR (D p (r181ResponseEval p X x) (r181ResponseEval p (r181ResponseStar X) x))

theorem response_skew (p : N) (X : R181ResponseExpr) :
    OmegaHaarSkewOperator p (responseSkew p X) := by
    intro x y
    unfold responseSkew
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
        r181ResponseStar_pair, r181ResponseStar_pair, r181ResponseStar_involutive,
        ← mul_neg, CRing.neg_sub']

def stiffness (p : N) (K : R165Endo p) (x : H p) : H p := S p (-𝟙) (K (K x))

theorem stiffness_pair (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x y : H p) : B p (stiffness p K x) y = B p (K x) (K y) := by
    unfold stiffness
    rw [omegaHaarCompletion_pair_scale_left, neg_mul, one_mul, hk, neg_neg]

theorem stiffness_self (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K) :
    R165SelfAdjoint p (stiffness p K) := by
    intro x y
    rw [stiffness_pair p K hk, omegaHaarCompletion_pair_comm p x,
        stiffness_pair p K hk, omegaHaarCompletion_pair_comm p (K y)]

theorem stiffness_positive (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x : H p) : 𝟘 ≤ B p (stiffness p K x) x := by
    rw [stiffness_pair p K hk]
    exact omegaHaarCompletion_pair_nonneg p _

theorem stiffness_zero_iff (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x : H p) : stiffness p K x = Z p ↔ K x = Z p := by
    constructor
    · intro h
      apply (omegaHaarCompletion_pair_definite p _).mp
      rw [← stiffness_pair p K hk, h, omegaHaarCompletion_pair_zero_left]
    · intro h
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_comm p y, stiffness_pair p K hk, h,
          omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_right]

theorem stiffness_commutes (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x : H p) : K (stiffness p K x) = stiffness p K (K x) :=
    omegaHaarSkewOperator_scale p K hk _ _

def hamiltonian (p : N) (K : R165Endo p) (x v : H p) : F :=
    halfR * (E p v + E p (K x))

def lagrangian (p : N) (K : R165Endo p) (x v : H p) : F :=
    halfR * (E p v + -E p (K x))

theorem legendre (p : N) (K : R165Endo p) (x v : H p) :
    hamiltonian p K x v + lagrangian p K x v = B p v v := by
    unfold hamiltonian lagrangian
    rw [← left_distrib, add_assoc, add_left_comm (E p (K x)), add_neg_cancel,
        add_zero, ← omegaRealTwo_mul_eq_add, ← mul_assoc, r165Half_two, one_mul,
        omegaHaarCompletion_pair_self]

theorem energy_graph (p : N) (K : R165Endo p) (x : H p) :
    hamiltonian p K x (K x) = E p (K x) ∧ lagrangian p K x (K x) = 𝟘 := by
    unfold hamiltonian lagrangian
    rw [← omegaRealTwo_mul_eq_add, ← mul_assoc, r165Half_two, one_mul,
        add_neg_cancel, mul_zero]
    exact ⟨rfl,rfl⟩

def symplectic (p : N) (x v y w : H p) : F := B p x w + -B p v y

def firstHamilton (p : N) (K : R165Endo p) (x v y w : H p) : F :=
    B p v w + B p (K x) (K y)

theorem quadratic_add (p : N) (x y : H p) :
    E p (A p x y) = (E p x + E p y) + (B p x y + B p x y) := by
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_comm p y x,add_comm (B p x y) (E p y),add_add_add_comm]

private theorem half_variation (a b c d u v : F) :
    halfR * ((a+b+(u+u))+(c+d+(v+v))) =
        (halfR*(a+c)+ (u+v)) + halfR*(b+d) := by
    rw [add_add_add_comm (a+b), add_add_add_comm a, add_add_add_comm u,
        ← omegaRealTwo_mul_eq_add, left_distrib, ← mul_assoc, r165Half_two,
        one_mul, left_distrib, add_right_comm]

theorem hamilton_expansion (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x v y w : H p) :
    hamiltonian p K (A p x y) (A p v w) =
        hamiltonian p K x v + firstHamilton p K x v y w + hamiltonian p K y w := by
    unfold hamiltonian firstHamilton
    rw [omegaHaarSkewOperator_add p K hk, quadratic_add,quadratic_add,half_variation]

theorem lagrange_expansion (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x v y w : H p) :
    lagrangian p K (A p x y) (A p v w) =
        lagrangian p K x v + (B p v w + -B p (K x) (K y)) + lagrangian p K y w := by
    unfold lagrangian
    rw [omegaHaarSkewOperator_add p K hk, quadratic_add,quadratic_add,
        neg_add,neg_add,neg_add,half_variation]

theorem hamilton_equation (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x v y w : H p) :
    symplectic p v (K (K x)) y w = firstHamilton p K x v y w := by
    unfold symplectic firstHamilton
    rw [hk (K x), neg_neg]

theorem stationary_iff (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (x acc : H p) :
    (∀ y : H p, B p acc y + B p (K x) (K y) = 𝟘) ↔ acc = K (K x) := by
    constructor
    · intro h
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [omegaHaarCompletion_pair_comm p y acc, omegaHaarCompletion_pair_comm p y (K (K x)), hk]
      apply (LocalStar.sub_eq_zero_iff _ _).mp
      rw [neg_neg]
      exact h y
    · rintro rfl y
      rw [hk,neg_add_cancel]

def midpoint (p : N) (K : R165Endo p) (h : F) (x y : H p) : Prop :=
    D p y x = S p h (K (A p y x))

theorem midpoint_velocity (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (h : F) (x y : H p) (step : midpoint p K h x y) :
    midpoint p K h (K x) (K y) := by
    unfold midpoint at *
    rw [← omegaHaarSkewOperator_difference p K hk, step, omegaHaarSkewOperator_scale p K hk,
        omegaHaarSkewOperator_add p K hk]

theorem midpoint_pair (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (h : F) (x y u v : H p) (s : midpoint p K h x y) (t : midpoint p K h u v) :
    B p y v = B p x u := by
    have hh : B p (D p y x) (A p v u) + B p (A p y x) (D p v u) = 𝟘 := by
        unfold midpoint at s t
        rw [s,t,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            hk,mul_neg,neg_add_cancel]
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at hh
    have e : (B p y v + -B p x u) + (B p y v + -B p x u) = 𝟘 := by
        rw [← hh]
        exact polyCheck_sound (lookup [B p y v,B p y u,B p x v,B p x u])
            (show polyCheck
                ((PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.two)) +
                 (PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.two)))
                ((PE.var TreeN.zero + PE.var TreeN.one + -(PE.var TreeN.two + PE.var (TreeN.succ TreeN.two))) +
                 ((PE.var TreeN.zero + -PE.var TreeN.one) + (PE.var TreeN.two + -PE.var (TreeN.succ TreeN.two)))) = true
             by decide +kernel)
    apply (LocalStar.sub_eq_zero_iff _ _).mp
    rw [← omegaRealTwo_mul_eq_add] at e
    have hh' := congrArg (fun z : F => halfR*z) e
    rw [← mul_assoc,r165Half_two,one_mul,mul_zero] at hh'
    exact hh'

theorem midpoint_energy (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (h : F) (x y : H p) (s : midpoint p K h x y) :
    E p y = E p x ∧ hamiltonian p K y (K y) = hamiltonian p K x (K x) := by
    have t := midpoint_velocity p K hk h x y s
    rw [(energy_graph p K y).1,(energy_graph p K x).1,
        ← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self p x,
        ← omegaHaarCompletion_pair_self p (K y), ← omegaHaarCompletion_pair_self p (K x)]
    exact ⟨midpoint_pair p K hk h x y x y s s, midpoint_pair p K hk h _ _ _ _ t t⟩

theorem midpoint_protected (p : N) (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (h : F) (x y z : H p) (s : midpoint p K h x y) (hz : K z = Z p) :
    B p z y = B p z x := by
    apply (LocalStar.sub_eq_zero_iff _ _).mp
    unfold midpoint at s
    rw [← omegaHaarCompletion_pair_difference_right,s,omegaHaarCompletion_pair_scale_right,
        omegaHaarSkewOperator_pair_right p K hk,hz,omegaHaarCompletion_pair_zero_left,
        neg_zero,mul_zero]

end LocalStar.Rootless.ResponseDynamics
