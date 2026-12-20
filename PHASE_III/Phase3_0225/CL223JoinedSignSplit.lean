import Phase3_0225.CL223JoinedMean

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.JoinedSignSplit
open JoinedStar SharedTicks JoinedMean MeanResponse

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
local notation "Q" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "h" => (ofQ omegaHalfQ)

def lossFirst (p : N) (x : H p) := contrast p x (first p x)
def lossSecond (p : N) (i : I) (x : H p) := contrast p x (second p i x)

private theorem anti_zero {a : F} (ha : a = -a) : a = 𝟘 := by
    have hh := congrArg (fun z : F => a+z) ha
    rw [add_neg_cancel] at hh
    have ht := r166Half_double a
    rw [hh, mul_zero] at ht
    exact ht.symm

private theorem scale_fixed (p : N) (U : H p → H p)
    (adj : ∀ a b, B p a (U b) = B p (U a) b)
    (c : F) (x : H p) (hx : U x = x) : U (Q p c x) = Q p c x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [adj w, omegaHaarCompletion_pair_scale_right, ← adj, hx, omegaHaarCompletion_pair_scale_right]

private theorem oppose (p : N) (U : H p → H p)
    (adj : ∀ a b, B p a (U b) = B p (U a) b) (sq : ∀ x, U (U x) = x) (x : H p) :
    U (contrast p x (U x)) = G p (contrast p x (U x)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold contrast
    rw [adj w, omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
        ← adj w x, ← adj w (U x), sq x, omegaHaarCompletion_pair_neg_right,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
        ← mul_neg, neg_add, neg_neg, add_comm (B p w (U x))]

private theorem swap_difference_fixed (p : N) (U : H p → H p)
    (adj : ∀ a b, B p a (U b) = B p (U a) b) (a b : H p)
    (hf : U (D p b a) = D p b a) : U (D p a b) = D p a b := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    have hv := congrArg (B p w) hf
    rw [adj w, omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right] at hv
    have hn := congrArg Neg.neg hv
    rw [neg_add, neg_add, neg_neg, neg_neg, add_comm (-B p (U w) b), add_comm (-B p w b)] at hn
    rw [adj w, omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right]
    exact hn

private theorem interchange (a b c d : F) (e : a + -b = c + -d) : a + -c = b + -d := by
    calc
        a + -c = (a + -b) + (b + -c) := by
            rw [add_assoc a, ← add_assoc (-b), neg_add_cancel, zero_add]
        _ = (c + -d) + (b + -c) := congrArg (fun z => z + (b + -c)) e
        _ = b + -d := by
            rw [add_add_add_comm c (-d) b (-c), add_comm c b, add_comm (-d) (-c),
                add_assoc b, ← add_assoc c, add_neg_cancel, zero_add]

private theorem reversed_residual_fixed (p : N) (i : I) (x : H p) :
    second p i (D p (first p x) x) = D p (first p x) x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    have ht := congrArg (B p w) (residual_fixed p i x)
    rw [first_self, omegaHaarCompletion_pair_difference_right,
        ← first_self p w (second p i x), ← first_self p w x,
        omegaHaarCompletion_pair_difference_right] at ht
    rw [second_self p i w, omegaHaarCompletion_pair_difference_right,
        ← second_self p i w (first p x), ← second_self p i w x,
        ← (competition p i x).1, omegaHaarCompletion_pair_difference_right]
    exact interchange _ _ _ _ ht

theorem first_signs (p : N) (i : I) (x : H p) :
    first p (lossFirst p x) = G p (lossFirst p x) ∧ second p i (lossFirst p x) = lossFirst p x := by
    refine ⟨oppose p (first p) (first_self p) (first_square p) x, ?_⟩
    exact scale_fixed p (second p i) (second_self p i) h _
        (swap_difference_fixed p (second p i) (second_self p i) _ _ (reversed_residual_fixed p i x))

theorem second_signs (p : N) (i : I) (x : H p) :
    first p (lossSecond p i x) = lossSecond p i x ∧ second p i (lossSecond p i x) = G p (lossSecond p i x) := by
    refine ⟨?_, oppose p (second p i) (second_self p i) (second_square p i) x⟩
    exact scale_fixed p (first p) (first_self p) h _
        (swap_difference_fixed p (first p) (first_self p) _ _ (residual_fixed p i x))

private theorem scalar_split (u v w : F) :
    h*v+h*w+(h*(u+-v)+h*(u+-w)) = u := by
    have hc (z : F) : z+(u+-z) = u := by
        rw [← add_assoc, add_comm z u, add_assoc, add_neg_cancel, add_zero]
    rw [add_add_add_comm, ← left_distrib, ← left_distrib, hc v, hc w,
        ← right_distrib, half_sum, one_mul]

theorem reconstruct (p : N) (i : I) (x : H p) :
    A p (keep p i x) (A p (lossFirst p x) (lossSecond p i x)) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold keep MeanProjection.M mean weighted lossFirst lossSecond contrast
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right]
    exact scalar_split _ _ _

private theorem paired_zero (p : N) (U : H p → H p)
    (adj : ∀ a b, B p a (U b) = B p (U a) b) (a b : H p)
    (ha : U a = a) (hb : U b = G p b) : B p a b = 𝟘 := by
    have hx := adj a b
    rw [ha, hb, omegaHaarCompletion_pair_neg_right] at hx
    exact anti_zero hx.symm

theorem pairwise_orthogonal (p : N) (i : I) (x : H p) :
    B p (keep p i x) (lossFirst p x) = 𝟘 ∧
    B p (keep p i x) (lossSecond p i x) = 𝟘 ∧ B p (lossFirst p x) (lossSecond p i x) = 𝟘 := by
    obtain ⟨ha,hb⟩ := output_stable p i x
    obtain ⟨hc,hd⟩ := first_signs p i x
    obtain ⟨he,hf⟩ := second_signs p i x
    exact ⟨paired_zero p (first p) (first_self p) _ _ ha hc,
           paired_zero p (second p i) (second_self p i) _ _ hb hf,
           paired_zero p (second p i) (second_self p i) _ _ hd hf⟩

private theorem add_energy (p : N) (a b : H p) (hab : B p a b = 𝟘) :
    E p a + E p b = E p (A p a b) := by
    rw [← omegaHaarCompletion_pair_self p (A p a b), omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
        hab, omegaHaarCompletion_pair_comm p b a, hab, add_zero, zero_add,
        omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self]

theorem energy_split (p : N) (i : I) (x : H p) :
    E p (keep p i x) + (E p (lossFirst p x) + E p (lossSecond p i x)) = E p x := by
    obtain ⟨ha,hb,hc⟩ := pairwise_orthogonal p i x
    have hh : B p (keep p i x) (A p (lossFirst p x) (lossSecond p i x)) = 𝟘 := by
        rw [omegaHaarCompletion_pair_add_right, ha, hb, zero_add]
    rw [add_energy p _ _ hc, add_energy p _ _ hh, reconstruct]

private theorem neg_cov (p : N) (U : H p → H p)
    (adj : ∀ a b, B p a (U b) = B p (U a) b) (x : H p) : U (G p x) = G p (U x) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [adj w, omegaHaarCompletion_pair_neg_right, ← adj, omegaHaarCompletion_pair_neg_right]

theorem no_double_negative (p : N) (i : I) (x : H p)
    (ht : first p x = G p x) (hs : second p i x = G p x) : x = Z p := by
    have hg : first p (second p i x) = x := by
        rw [hs, neg_cov p (first p) (first_self p), ht]
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_neg_right, neg_neg]
    have hx := (MeanProjection.product_fixed p _ _ (actual p i) x).mp hg
    have hh : B p x x = -B p x x := by
        have hn := congrArg (B p x) (hx.1.symm.trans ht)
        rw [omegaHaarCompletion_pair_neg_right] at hn
        exact hn
    exact (omegaHaarCompletion_pair_definite p x).mp (anti_zero hh)

private theorem same_contrast (p : N) (a : H p) : contrast p a a = Z p := by
    unfold contrast
    rw [(omegaHaarCompletion_difference_zero_iff p a a).mpr rfl, omegaHaarCompletion_scale_zeroVector]

theorem loss_channels_separate (p : N) (i : I) (x : H p) :
    lossFirst p (lossFirst p x) = lossFirst p x ∧
    lossSecond p i (lossSecond p i x) = lossSecond p i x ∧
    lossFirst p (lossSecond p i x) = Z p ∧ lossSecond p i (lossFirst p x) = Z p := by
    obtain ⟨ta,sa⟩ := first_signs p i x
    obtain ⟨tb,sb⟩ := second_signs p i x
    refine ⟨?_, ?_, ?_, ?_⟩
    · change contrast p (lossFirst p x) (first p (lossFirst p x)) = _
      rw [ta]
      exact (opposite p (lossFirst p x)).2
    · change contrast p (lossSecond p i x) (second p i (lossSecond p i x)) = _
      rw [sb]
      exact (opposite p (lossSecond p i x)).2
    · change contrast p (lossSecond p i x) (first p (lossSecond p i x)) = _
      rw [tb]
      exact same_contrast p (lossSecond p i x)
    · change contrast p (lossFirst p x) (second p i (lossFirst p x)) = _
      rw [sa]
      exact same_contrast p (lossFirst p x)

theorem loss_carried (p : N) (i : I) :
    lossFirst p (y p i) = y p i ∧ lossSecond p i (y p i) = Z p := by
    constructor
    · unfold lossFirst first
      rw [y_first]
      exact (opposite p (y p i)).2
    · unfold lossSecond second contrast
      rw [y_second, (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
          omegaHaarCompletion_scale_zeroVector]

end LocalStar.Rootless.JoinedSignSplit
