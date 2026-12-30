import PolarLimit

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

def K (L : Shift p) (x : H p) := sub (L.S x) (L.T x)

theorem K_skew (L : Shift p) (x y : H p) : B p y (L.K x) = -B p x (L.K y) := by
    rw [K,K,sub_right,sub_right,L.adj',L.adj,omegaHaarCompletion_pair_comm,
        omegaHaarCompletion_pair_comm p (L.S y),neg_add,neg_neg,add_comm]

theorem F_involutive (x : H p) : F p (F p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

namespace Realization.Gram
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem right (g : Gram P c) (a b : Y p) (k n : TreeN) (hn : TreeN.PathLE (g.time a b k) n) :
        B p (P.V c a n) (g.image b) ≤ B p (q p a) (q p b) + ε k ∧
        B p (q p a) (q p b) ≤ B p (P.V c a n) (g.image b) + ε k := by
    have h := g.weak b (P.V c a n)
    exact ⟨omegaConverges_le_of_eventual_bound _ _ _ h (g.time a b k)
        (fun m hm => (g.bounds a b k n m hn hm).1),
        omegaConverges_ge_of_eventual_bound _ _ _
        (TreeR.converges_add h (omegaRealConverges_constant (ε k))) (g.time a b k)
        (fun m hm => (g.bounds a b k n m hn hm).2)⟩

theorem image_pair (g : Gram P c) (a b : Y p) :
        B p (g.image a) (g.image b) = B p (q p a) (q p b) := by
    rw [omegaHaarCompletion_pair_comm]
    apply TreeR.limit_unique (g.weak a (g.image b))
    intro k
    refine ⟨g.time a b k,?_⟩
    intro n hn
    have h := g.right a b k n hn
    rw [omegaHaarCompletion_pair_comm] at h
    exact h

theorem isometry (g : Gram P c) (x y : H p) : B p (g.J x) (g.J y) = B p x y := by
    induction x using Quotient.ind with
    | _ a =>
        induction y using Quotient.ind with
        | _ b => exact g.image_pair a b

theorem antisymmetric (g : Gram P c) (x y : H p) : B p y (g.J x) = -B p x (g.J y) := by
    apply TreeR.limit_unique (g.matrix x y)
    have h := TreeR.converges_neg (g.matrix y x)
    have he : (fun n => -(mkR c * L.cut x y n n)) = fun n => mkR c * L.cut y x n n := by
        funext n
        rw [L.transpose_cut y x,mul_neg]
    rw [he] at h
    exact h

theorem square (g : Gram P c) (x : H p) : g.J (g.J x) = F p x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [g.antisymmetric,g.isometry,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_comm]

theorem additive (g : Gram P c) (x y : H p) : g.J (A p x y) = A p (g.J x) (g.J y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [g.antisymmetric,omegaHaarCompletion_pair_add_left,neg_add,omegaHaarCompletion_pair_add_right,
        g.antisymmetric x,g.antisymmetric y]

theorem homogeneous (g : Gram P c) (r : R) (x : H p) :
        g.J (D p r x) = D p r (g.J x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [g.antisymmetric,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        g.antisymmetric x,mul_neg]

theorem negative (g : Gram P c) (x : H p) : g.J (F p x) = F p (g.J x) := by
    rw [← g.square x,g.square (g.J x)]

theorem onto (g : Gram P c) (x : H p) : ∃ y, g.J y = x :=
    ⟨F p (g.J x),by rw [g.negative,g.square,F_involutive]⟩

theorem determined (g : Gram P c) (U : H p → H p)
        (h : ∀ x y, TreeR.ConvergesTo (fun n => mkR c * L.cut y x n n) (B p y (U x))) :
        U = g.J := by
    funext x
    apply omegaHaarCompletion_pair_ext p
    intro y
    exact TreeR.limit_unique (h x y) (g.matrix x y)

def magnitude (g : Gram P c) (x : H p) : H p := F p (g.J (L.K x))

theorem factor (g : Gram P c) (x : H p) : g.J (g.magnitude x) = L.K x := by
    rw [magnitude,g.negative,g.square,F_involutive]

theorem magnitude_pair (g : Gram P c) (x y : H p) :
        B p y (g.magnitude x) = B p (L.K x) (g.J y) := by
    rw [magnitude,omegaHaarCompletion_pair_neg_right,g.antisymmetric,neg_neg]

theorem magnitude_gram (g : Gram P c) (x y : H p) :
        B p (g.magnitude x) (g.magnitude y) = B p (L.K x) (L.K y) := by
    rw [← g.isometry,g.factor,g.factor]

end Realization.Gram

def finiteForm (L : Shift p) (c : CSeq QStar) (x y : H p) (n : TreeN) :=
    mkR c * L.cut (L.K x) y n n

def Boundary (L : Shift p) (c : CSeq QStar) : Prop :=
    ∀ x y, TreeR.ConvergesTo (fun n => L.finiteForm c x y n + -L.finiteForm c y x n) 𝟘

def Lower (L : Shift p) (c : CSeq QStar) : Prop :=
    ∀ x k, ∃ N, ∀ n, TreeN.PathLE N n → 𝟘 ≤ L.finiteForm c x x n + ε k

namespace Realization.Gram
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem form_limit (g : Gram P c) (x y : H p) :
        TreeR.ConvergesTo (L.finiteForm c x y) (B p y (g.magnitude x)) := by
    rw [g.magnitude_pair]
    exact g.matrix y (L.K x)

theorem symmetric (g : Gram P c) (hb : L.Boundary c) (x y : H p) :
        B p y (g.magnitude x) = B p x (g.magnitude y) :=
    CRing.eq_of_add_neg_eq_zero (TreeR.limit_unique
        (TreeR.converges_add (g.form_limit x y) (TreeR.converges_neg (g.form_limit y x))) (hb x y))

theorem positive (g : Gram P c) (hl : L.Lower c) (x : H p) : 𝟘 ≤ B p x (g.magnitude x) := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨N,hN⟩ := hl x k
    exact omegaConverges_ge_of_eventual_bound _ _ _
        (TreeR.converges_add (g.form_limit x x) (omegaRealConverges_constant (ε k))) N hN

theorem commute (g : Gram P c) (hb : L.Boundary c) (x : H p) : g.J (L.K x) = L.K (g.J x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    have h := g.symmetric hb x y
    rw [g.magnitude_pair y,magnitude,omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_comm p (L.K y)] at h
    rw [L.K_skew,← h,neg_neg]

theorem root_square (g : Gram P c) (hb : L.Boundary c) (x : H p) :
        g.magnitude (g.magnitude x) = F p (L.K (L.K x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [g.symmetric hb,omegaHaarCompletion_pair_comm,g.magnitude_gram,
        omegaHaarCompletion_pair_neg_right,L.K_skew (L.K x) y,neg_neg,omegaHaarCompletion_pair_comm]

end Realization.Gram
end CNNA.WordPolar.Shift
