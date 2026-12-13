import Phase3_0119.SelectionTransport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero

set_option maxHeartbeats 150000

def ffMassScales (o : N) (V : H o → H o) : Prop :=
    ∀ a x, V (S o a x) = S o a (V x)

theorem ff_mass_transport_scales (o : N) (t : TreeZ) : ffMassScales o (p3selTransport t o) :=
    p3sel_transport_scale t o

theorem ff_mass_boost_product_invariant (o : N)
    (b plus minus : H o → H o) (a d : R) (had : a*d = 𝟙)
    (hp : ffMassScales o plus)
    (hplus : ∀ x, b (plus x) = S o a (plus (b x)))
    (hminus : ∀ x, b (minus x) = S o d (minus (b x))) (x : H o) :
    b (plus (minus x)) = plus (minus (b x)) := by
    rw [hplus,hminus,hp,omegaHaarCompletion_scale_mul,had,omegaHaarCompletion_scale_one]

private theorem ff_mass_coeff_sub_ne {a b : R} (h : a ≠ b) : a + -b ≠ 𝟘 :=
    fun h' => h (CRing.eq_of_add_neg_eq_zero h')

theorem ff_mass_scale_eq_distinct (o : N) (a d : R) (hne : a ≠ d) (x : H o)
    (he : S o a x = S o d x) : x = Z o := by
    have hh := congrArg (B o x) he
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hh
    have hz : (a + -d) * B o x x = 𝟘 := by rw [right_distrib,neg_mul,hh,add_neg_cancel]
    exact (omegaHaarCompletion_pair_definite o x).mp
      (TreeR.eq_zero_of_mul_eq_zero_of_ne (ff_mass_coeff_sub_ne hne) hz)

theorem ff_mass_boost_proportional_minus_zero (o : N)
    (b plus minus : H o → H o) (a d k : R)
    (hne : a ≠ d) (hb : ffMassScales o b) (hs : ∀ y, ∃ x, b x = y)
    (hplus : ∀ x, b (plus x) = S o a (plus (b x)))
    (hminus : ∀ x, b (minus x) = S o d (minus (b x)))
    (hline : ∀ x, minus x = S o k (plus x)) :
    ∀ y, minus y = Z o := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    have h₁ : S o a (minus (b x)) = S o d (minus (b x)) := by
      calc
        _ = S o a (S o k (plus (b x))) := congrArg (S o a) (hline (b x))
        _ = S o k (S o a (plus (b x))) := by
          rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm a k]
        _ = S o k (b (plus x)) := congrArg (S o k) (hplus x).symm
        _ = b (minus x) := ((congrArg b (hline x)).trans (hb k (plus x))).symm
        _ = S o d (minus (b x)) := hminus x
    exact hx ▸ ff_mass_scale_eq_distinct o _ _ hne _ h₁

theorem ff_mass_boost_proportional_product_zero (o : N)
    (b plus minus : H o → H o) (a d k : R)
    (hne : a ≠ d) (hb : ffMassScales o b) (hs : ∀ y, ∃ x, b x = y)
    (hp : ffMassScales o plus)
    (hplus : ∀ x, b (plus x) = S o a (plus (b x)))
    (hminus : ∀ x, b (minus x) = S o d (minus (b x)))
    (hline : ∀ x, minus x = S o k (plus x)) (x : H o) :
    plus (minus x) = Z o := by
    have h := ff_mass_boost_proportional_minus_zero o b plus minus a d k hne hb hs hplus hminus hline x
    calc
      _ = plus (Z o) := congrArg plus h
      _ = plus (S o 𝟘 x) := congrArg plus (omegaHaarCompletion_scale_zero o x).symm
      _ = _ := by rw [hp,omegaHaarCompletion_scale_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mass_transport_scales
#print axioms LocalStar.Rootless.ff_mass_boost_product_invariant
#print axioms LocalStar.Rootless.ff_mass_scale_eq_distinct
#print axioms LocalStar.Rootless.ff_mass_boost_proportional_minus_zero
#print axioms LocalStar.Rootless.ff_mass_boost_proportional_product_zero
