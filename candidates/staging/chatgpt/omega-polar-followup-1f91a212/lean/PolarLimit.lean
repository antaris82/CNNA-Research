import PolarCuts
import ConsolidatedR61.HaarCauchySchwarz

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

def sub (x y : H p) := A p x (F p y)

theorem sub_right (x y z : H p) : B p x (sub y z) = B p x y + -B p x z := by
    rw [sub,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]

theorem sub_left (x y z : H p) : B p (sub x y) z = B p x z + -B p y z := by
    rw [sub,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left]

theorem gap_le {a b d : R} (h : a ≤ b + d) : a + -b ≤ d := by
    have e := TreeR.add_le_add_right (-b) h
    rw [add_comm b d,add_assoc,add_neg_cancel,add_zero] at e
    exact e

theorem le_gap {a b d : R} (h : a + -b ≤ d) : a ≤ b + d := by
    have e := TreeR.add_le_add_right b h
    rw [add_assoc,neg_add_cancel,add_zero,add_comm d b] at e
    exact e

theorem twice (n : TreeN) : ε (s n) + ε (s n) = ε n := by
    rw [← TreeR.ofQ_add,eps_succ_add]

theorem eps_pos_le (n : TreeN) : 𝟘 ≤ ε n := by
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (eps_nonneg _)

theorem gap_bound {a b t : R} (k : TreeN) (ha : a ≤ t + ε (s k))
        (hb : t ≤ b + ε (s k)) : a + -b ≤ ε k := by
    have h := TreeR.le_trans ha (TreeR.add_le_add_right _ hb)
    rw [add_assoc,twice] at h
    exact gap_le h

theorem energy_gap (x y : H p) :
        B p (sub x y) (sub x y) =
            (B p x x + -B p x y) + (B p y y + -B p y x) := by
    rw [sub_left,sub_right,sub_right,neg_add,neg_neg,add_comm (-B p y x)]

theorem strong_iff (v : TreeN → H p) (x : H p) : OmegaHaarCompletionConverges p v x ↔
        TreeR.ConvergesTo (fun n => B p (sub x (v n)) (sub x (v n))) 𝟘 := by
    constructor
    · intro h k
      obtain ⟨N,hN⟩ := h k
      refine ⟨N,?_⟩
      intro n hn
      constructor
      · simp only [zero_add,omegaHaarCompletion_pair_self]
        apply (omegaHaarCompletion_energy_exact p _).2
        intro a ha
        obtain ⟨l,hl,rfl⟩ := ha
        rw [sub,omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned]
        exact hN n hn l hl
      · have hb := TreeR.add_le_add (omegaHaarCompletion_pair_nonneg p (sub x (v n))) (eps_pos_le k)
        rw [zero_add] at hb
        exact hb
    · intro h k
      obtain ⟨N,hN⟩ := h k
      refine ⟨N,?_⟩
      intro n hn l hl
      have hb := (hN n hn).1
      simp only [zero_add,omegaHaarCompletion_pair_self] at hb
      have hu := TreeR.le_trans ((omegaHaarCompletion_energy_exact p (sub x (v n))).1 _
          ⟨l,hl,rfl⟩) hb
      rw [sub,omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned] at hu
      exact hu

theorem weak_of_strong (v : TreeN → H p) (x y : H p) (h : OmegaHaarCompletionConverges p v x) :
        TreeR.ConvergesTo (fun n => B p y (v n)) (B p y x) := by
    have hg := TreeR.converges_mul (omegaRealConverges_constant (B p y y)) ((strong_iff v x).mp h)
    rw [mul_zero] at hg
    intro k
    obtain ⟨N,hN⟩ := hg (k+k)
    refine ⟨N,?_⟩
    intro n hn
    have hu := (hN n hn).1
    rw [zero_add,eps_add,TreeR.ofQ_mul] at hu
    have hs := TreeR.le_trans (r61C_haarPair_cauchySchwarz p y (sub x (v n))) hu
    rw [sub_right] at hs
    refine ⟨le_gap (r67C_le_of_sq_le _ _ (eps_pos_le k) ?_),
        le_gap (r67C_le_of_sq_le _ _ (eps_pos_le k) hs)⟩
    rw [show B p y (v n) + -B p y x = -(B p y x + -B p y (v n)) from by
        rw [neg_add,neg_neg,add_comm],neg_mul_neg]
    exact hs

namespace Realization
variable {L : Shift p}

def V (P : Realization L) (c : CSeq QStar) (a : Y p) (n : TreeN) : H p :=
    q p (P.squareCut c a n)

structure Gram (P : Realization L) (c : CSeq QStar) where
    time : Y p → Y p → TreeN → TreeN
    bounds : ∀ a b k n m, TreeN.PathLE (time a b k) n → TreeN.PathLE (time a b k) m →
        B p (P.V c a n) (P.V c b m) ≤ B p (q p a) (q p b) + ε k ∧
        B p (q p a) (q p b) ≤ B p (P.V c a n) (P.V c b m) + ε k

namespace Gram
variable {P : Realization L} {c : CSeq QStar}

def modulus (g : Gram P c) (a : Y p) (k : TreeN) := g.time a a (s (s k))

theorem cauchy (g : Gram P c) (a : Y p) :
        OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (P.squareCut c a n))
            (g.modulus a) := by
    intro k n m hn hm l hl
    have h₁ := gap_bound (s k) (g.bounds a a _ n n hn hn).1 (g.bounds a a _ n m hn hm).2
    have h₂ := gap_bound (s k) (g.bounds a a _ m m hm hm).1 (g.bounds a a _ m n hm hn).2
    have h := TreeR.add_le_add h₁ h₂
    rw [twice,← energy_gap,omegaHaarCompletion_pair_self] at h
    have hu := TreeR.le_trans ((omegaHaarCompletion_energy_exact p _).1 _ ⟨l,hl,rfl⟩) h
    rw [sub,omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned] at hu
    exact hu

def image (g : Gram P c) (a : Y p) : H p :=
    q p (omegaHaarNamedDiagonal p (P.squareCut c a) (g.modulus a) (g.cauchy a))

theorem strong (g : Gram P c) (a : Y p) :
        OmegaHaarCompletionConverges p (P.V c a) (g.image a) :=
    omegaHaarNamedDiagonal_strong p _ _ (g.cauchy a)

theorem weak (g : Gram P c) (a : Y p) (y : H p) :
        TreeR.ConvergesTo (fun n => B p y (P.V c a n)) (B p y (g.image a)) :=
    weak_of_strong _ _ _ (g.strong a)

theorem on_names (g : Gram P c) (a : Y p) (y : H p) :
        TreeR.ConvergesTo (fun n => mkR c * L.cut y (q p a) n n) (B p y (g.image a)) := by
    have h := g.weak a y
    simp only [V,P.square_pair] at h
    exact h

theorem factors_through (g : Gram P c) (a b : Y p) (h : q p a = q p b) :
        g.image a = g.image b := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    have k := g.on_names a y
    rw [h] at k
    exact TreeR.limit_unique k (g.on_names b y)

def J (g : Gram P c) : H p → H p :=
    Quotient.lift g.image (fun a b hab => g.factors_through a b (Quotient.sound hab))

theorem matrix (g : Gram P c) (x y : H p) :
        TreeR.ConvergesTo (fun n => mkR c * L.cut y x n n) (B p y (g.J x)) := by
    induction x using Quotient.ind with
    | _ a => exact g.on_names a y

end Gram
end Realization
end CNNA.WordPolar.Shift
