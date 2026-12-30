import GlobalPolar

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

def wave (L : Shift p) (m : TreeN) (x : H p) := repeatMap L.S m (L.W x)

theorem powers_cancel (L : Shift p) (n : TreeN) (x : H p) :
        repeatMap L.T n (repeatMap L.S n x) = x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        change L.T (repeatMap L.T n (L.S (repeatMap L.S n x))) = x
        rw [← repeat_succ L.T,L.left_inverse]
        exact ih

theorem wave_layer (L : Shift p) (x y : H p) (m n : TreeN) :
        B p (L.wave m x) (L.layer m n (L.wave n y)) = B p (L.W x) (L.W y) := by
    unfold wave layer
    rw [L.pair_power,L.powers_cancel,L.powers_cancel,L.W_projection]

theorem wave_cut (L : Shift p) (x y : H p) (m n N : TreeN)
        (hm : TreeN.PathLT m N) (hn : TreeN.PathLT n N) :
        L.cut (L.wave m x) (L.wave n y) N N =
            ofQ (ffHistoryRawEntry m n) * B p (L.W x) (L.W y) := by
    unfold cut
    rw [single_sum _ n N _ hn,single_sum _ m N _ hm,L.wave_layer]
    · intro i hi
      rw [show B p (L.wave m x) (L.layer i n (L.wave n y)) = 𝟘 from
          L.orthogonal_layers x _ m i (Ne.symm hi),mul_zero]
    · intro j hj
      apply sum_zero
      intro i
      rw [L.layer_adjoint,show B p (L.wave n y) (L.layer j i (L.wave m x)) = 𝟘 from
          L.orthogonal_layers y _ n j (Ne.symm hj),mul_zero]

theorem from_waves (L : Shift p) (x y : H p)
        (h : ∀ i u, B p (L.wave i u) x = B p (L.wave i u) y) (z : H p) (M N : TreeN) :
        L.cut z x M N = L.cut z y M N := by
    unfold cut
    apply congrArg (fun f => sumBelow f N)
    funext j
    apply congrArg (fun f => sumBelow f M)
    funext i
    rw [L.layer_adjoint z x,L.layer_adjoint z y,omegaHaarCompletion_pair_comm,
        omegaHaarCompletion_pair_comm p y]
    exact congrArg (fun t => ofQ (ffHistoryRawEntry i j) * t) (h j (repeatMap L.T i z))

theorem stable_limit (f : TreeN → R) (a b : R) (h : TreeR.ConvergesTo f a) (N : TreeN)
        (he : ∀ n, TreeN.PathLE N n → f n = b) : a = b :=
    TreeR.le_antisymm (omegaConverges_le_of_eventual_bound _ _ _ h N
        (fun n hn => by rw [he n hn]; exact TreeR.le_refl _))
        (omegaConverges_ge_of_eventual_bound _ _ _ h N
        (fun n hn => by rw [he n hn]; exact TreeR.le_refl _))

namespace Realization.Gram
variable {L : Shift p} {P : Realization L} {c : CSeq QStar}

theorem waves_separate (g : Gram P c) (x y : H p)
        (h : ∀ i u, B p (L.wave i u) x = B p (L.wave i u) y) : x = y := by
    have hj : g.J x = g.J y := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have hx := g.matrix x z
        simp only [L.from_waves x y h] at hx
        exact TreeR.limit_unique hx (g.matrix y z)
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← g.isometry,← g.isometry w y,hj]

theorem entry (g : Gram P c) (m n : TreeN) (x y : H p) :
        B p (L.wave m x) (g.J (L.wave n y)) =
            mkR c * (ofQ (ffHistoryRawEntry m n) * B p (L.W x) (L.W y)) := by
    apply stable_limit _ _ _ (g.matrix _ _) (TreeN.maxN (s m) (s n))
    intro N hN
    rw [L.wave_cut x y m n N (TreeN.lt_of_succ_le (TreeN.le_of_maxN_le_left hN))
        (TreeN.lt_of_succ_le (TreeN.le_of_maxN_le_right hN))]

theorem previous_entry (g : Gram P c) (m n : TreeN) (x y : H p) :
        B p (L.wave m x) (g.J (L.T (L.wave n y))) =
            mkR c * (ofQ (before m n) * B p (L.W x) (L.W y)) := by
    cases n with
    | nil =>
        change B p _ (g.J (L.T (L.W y))) = mkR c * (ofQ (𝟘:QStar) * _)
        rw [L.W_kernel,g.antisymmetric,omegaHaarCompletion_pair_zero_left,neg_zero,
            TreeR.ofQ_zero,zero_mul,mul_zero]
    | cons i n =>
        change B p _ (g.J (L.T (L.S (L.wave n y)))) = _
        rw [L.left_inverse]
        exact g.entry m n x y

theorem modulus_entry (g : Gram P c) (m n : TreeN) (x y : H p) :
        B p (L.wave m x) (g.magnitude (L.wave n y)) =
            mkR c * (ofQ (energyEntry m n) * B p (L.W x) (L.W y)) := by
    rw [magnitude,omegaHaarCompletion_pair_neg_right,K,sub,g.additive,g.negative,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
        g.previous_entry,neg_add,neg_neg,add_comm]
    change mkR c * (ofQ (before m n) * _) +
        -B p (L.wave m x) (g.J (L.wave (s n) y)) = _
    rw [g.entry,energyEntry,TreeR.ofQ_add,TreeR.ofQ_neg,right_distrib,
        neg_mul,left_distrib,mul_neg]

theorem symmetric_test (g : Gram P c) (m n : TreeN) (x y : H p) :
        B p (L.wave m x) (g.magnitude (L.wave n y)) =
        B p (L.wave n y) (g.magnitude (L.wave m x)) := by
    rw [g.modulus_entry,g.modulus_entry,energy_symmetric,omegaHaarCompletion_pair_comm]

def dual (g : Gram P c) (x : H p) := F p (L.K (g.J x))

theorem dual_pair (g : Gram P c) (x y : H p) :
        B p y (g.dual x) = B p x (g.magnitude y) := by
    rw [dual,omegaHaarCompletion_pair_neg_right,L.K_skew,neg_neg,
        g.magnitude_pair,omegaHaarCompletion_pair_comm]

theorem dual_test (g : Gram P c) (n : TreeN) (x : H p) :
        g.dual (L.wave n x) = g.magnitude (L.wave n x) := by
    apply g.waves_separate
    intro i u
    rw [g.dual_pair,g.symmetric_test]

theorem self_dual (g : Gram P c) (x : H p) : g.dual x = g.magnitude x := by
    apply g.waves_separate
    intro i u
    rw [g.dual_pair,← g.dual_test i u,g.dual_pair]

theorem boundary_vanishes (g : Gram P c) : L.Boundary c := by
    intro x y
    have h := TreeR.converges_add (g.form_limit x y) (TreeR.converges_neg (g.form_limit y x))
    rw [← g.self_dual x,g.dual_pair,add_neg_cancel] at h
    exact h

end Realization.Gram
end CNNA.WordPolar.Shift
