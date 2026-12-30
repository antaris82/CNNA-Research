import PolarCore

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Shift

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Y" => OmegaHaarNamedEnergyCauchy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "F" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_scale
local notation "q" => omegaHaarNamedEnergy_class
local notation "ε" => (fun n => (ofQ (eps n) : R))
variable {p : OmegaNode o}

theorem cross_bound (x y : H p) (h : B p y y = B p x x) : B p x y ≤ B p x x := by
    have hu := r61C_haarPair_cauchySchwarz p x y
    rw [h] at hu
    exact r67C_le_of_sq_le _ _ (omegaHaarCompletion_pair_nonneg p x) hu

theorem pair_neg_bound (x y : H p) (h : B p y y = B p x x) : -B p x y ≤ B p x x := by
    have hu := r61C_haarPair_cauchySchwarz p x y
    rw [h] at hu
    apply r67C_le_of_sq_le _ _ (omegaHaarCompletion_pair_nonneg p x)
    rw [neg_mul_neg]
    exact hu

theorem nonneg_of_dup {t : R} (ht : t ≤ t+t) : 𝟘 ≤ t := by
    have h := TreeR.add_le_add_right (-t) ht
    rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at h
    exact h

theorem bound_shift (a b t d : R) (hb : 𝟘 ≤ b) (hd : (a + -t)+(b + -t) ≤ d) :
        a ≤ d + (t+t) := by
    rw [add_add_add_comm,← neg_add] at hd
    have h := le_gap hd
    have ht := TreeR.add_le_add_left a hb
    rw [add_zero] at ht
    rw [add_comm d]
    exact TreeR.le_trans ht h

namespace Realization.Gram
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem upper (g : Gram P c) (x : H p) :
        B p x (g.magnitude x) ≤ B p x x + B p x x := by
    rw [g.magnitude_pair,K,sub_left,omegaHaarCompletion_pair_comm p (L.T x),L.adj]
    have h₁ := cross_bound (L.S x) (g.J x) (by rw [g.isometry,L.isom])
    rw [L.isom] at h₁
    have h₂ := pair_neg_bound (L.S (g.J x)) x (by rw [L.isom,g.isometry])
    rw [L.isom,g.isometry] at h₂
    exact TreeR.add_le_add h₁ h₂

theorem magnitude_sub (g : Gram P c) (x y z : H p) :
        B p z (g.magnitude (sub x y)) = B p z (g.magnitude x) + -B p z (g.magnitude y) := by
    rw [g.symmetric g.boundary_vanishes,sub_left,g.symmetric g.boundary_vanishes z x,
        g.symmetric g.boundary_vanishes z y]

theorem compare (g : Gram P c) (x y : H p) (h : 𝟘 ≤ B p y (g.magnitude y)) :
        B p x (g.magnitude x) ≤
        (B p (sub x y) (sub x y) + B p (sub x y) (sub x y)) +
        (B p (g.magnitude x) y + B p (g.magnitude x) y) := by
    have hb := g.upper (sub x y)
    rw [sub_left,g.magnitude_sub,g.magnitude_sub,neg_add,neg_neg,
        g.symmetric g.boundary_vanishes y x,add_comm (-B p y (g.magnitude x))] at hb
    rw [omegaHaarCompletion_pair_comm p (g.magnitude x)]
    exact bound_shift _ _ _ _ h hb

theorem positive_image (g : Gram P c) (hc : 𝟘 ≤ mkR c) (a : Y p) :
        𝟘 ≤ B p (g.image a) (g.magnitude (g.image a)) := by
    have h := (strong_iff _ _).mp (g.strong a)
    have h' := g.weak a (g.magnitude (g.image a))
    have ht := TreeR.converges_add (TreeR.converges_add h h) (TreeR.converges_add h' h')
    rw [zero_add,zero_add,omegaHaarCompletion_pair_comm p (g.magnitude (g.image a))] at ht
    apply nonneg_of_dup
    exact omegaConverges_le_of_pointwise _ _ _ _ (omegaRealConverges_constant _) ht
        (fun n => g.compare _ _ (g.positive_stage hc a n))

theorem global_nonnegative (g : Gram P c) (hc : 𝟘 ≤ mkR c) (x : H p) :
        𝟘 ≤ B p x (g.magnitude x) := by
    obtain ⟨y,rfl⟩ := g.onto x
    induction y using Quotient.ind with
    | _ a => exact g.positive_image hc a

theorem polar (g : Gram P c) (hc : 𝟘 ≤ mkR c) :
        (∀ x, g.J (g.J x) = F p x) ∧
        (∀ x y, B p (g.J x) (g.J y) = B p x y) ∧
        (∀ x y, B p y (g.J x) = -B p x (g.J y)) ∧
        (∀ x, g.J (L.K x) = L.K (g.J x)) ∧
        (∀ x, g.J (g.magnitude x) = L.K x) ∧
        (∀ x y, B p y (g.magnitude x) = B p x (g.magnitude y)) ∧
        (∀ x, 𝟘 ≤ B p x (g.magnitude x)) ∧
        (∀ x, g.magnitude (g.magnitude x) = F p (L.K (L.K x))) :=
    ⟨g.square,g.isometry,g.antisymmetric,g.commute g.boundary_vanishes,g.factor,
        g.symmetric g.boundary_vanishes,g.global_nonnegative hc,g.root_square g.boundary_vanishes⟩

end Realization.Gram
end CNNA.WordPolar.Shift
