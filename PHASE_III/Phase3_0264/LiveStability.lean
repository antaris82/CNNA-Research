import Phase3_0264.BankLeakage
import Phase3_0264.ReleaseGain
import Phase3_0264.RelativeInput

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "two" => ((𝟙:F)+𝟙)
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

private theorem combine (x y k l a d f i w q : F)
    (hy : y+f = x+i+d)
    (hg : (DurationBound.four*q)*d ≤ k + a*i)
    (hb : l ≤ (two*q)*f + (two*q)*i) (hw : w = (DurationBound.four*q+two*q)+a) :
    ((DurationBound.four*q)*y+l)+(two*q)*f ≤ ((DurationBound.four*q)*x+k)+w*i := by
    have hh := TreeR.add_le_add_right ((two*q)*f) (TreeR.add_le_add_left ((DurationBound.four*q)*y) hb)
    have h₁ : (DurationBound.four*q)*y+((two*q)*f+(two*q)*i)+(two*q)*f =
            (DurationBound.four*q)*(y+f)+(two*q)*i := by
        rw [add_assoc,add_right_comm ((two*q)*f),← right_distrib,← right_distrib]
        rw [DurationBound.four,right_distrib two two,← add_assoc,← left_distrib]
    rw [h₁,hy,left_distrib,left_distrib] at hh
    refine TreeR.le_trans hh (TreeR.le_trans (TreeR.add_le_add_right _ (TreeR.add_le_add_left _ hg)) ?_)
    rw [hw,right_distrib (DurationBound.four*q + two*q) a,right_distrib (DurationBound.four*q) (two*q)]
    have he : DurationBound.four*q*x + DurationBound.four*q*i + (k+a*i) + two*q*i =
            DurationBound.four*q*x + k + (DurationBound.four*q*i+two*q*i+a*i) := by
        simp only [add_assoc,add_comm,add_left_comm]
    rw [he]
    exact TreeR.le_refl _

variable (p : N) (c : Site) (b : TreeN)
local notation "Q" => (cl104Beta b * cl104Beta b)
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "D" => TailLedger.incoming p c.toPorts b

def potential (x : V p) : F := (DurationBound.four*Q)*X x + (Q*Q)*(H x*H x)
def coefficient (x : V p) : F :=
    (DurationBound.four*Q + two*Q) + (DurationBound.four*Q+DurationBound.four*DurationBound.four)*DurationBound.four*(pilot p c x*pilot p c x)*E p x

local notation "C" => coefficient p c b
local notation "L" => potential p c b

theorem feedback (x : V p) :
    X (G x) + R (G x)*R (G x) =
        X x + I x*I x + (H (P x)*H (P x) + -(H x*H x)) := by
    rw [step,TailLedger.one_step,(preserve p c x).2.1,activeEnergy,activeEnergy,(preserve p c x).1]
    have hh (a c d v : F) : a+c+d = v+c+d+(a+ -v) := by
        rw [add_comm a c,add_right_comm c a d,add_comm v c,add_right_comm c v d,
            add_assoc (c+d) v,add_left_comm v a,add_neg_cancel,add_zero]
    exact hh _ _ _ _

theorem dissipative (x : V p) :
    L (G x) + (two*Q)*(R (G x)*R (G x)) ≤ L x + C x * (I x*I x) :=
    combine _ _ _ _ _ _ _ _ _ _ (feedback p c b x) (gain_step p c b x) (leakage p c b x) rfl

theorem response_bound (x : V p) (n : TreeN) :
    L (O x n) + (two*Q)*J (O x n) n ≤ L x + C x * D x n := by
    induction n with
    | nil =>
        change L x + (two*Q)*𝟘 ≤ L x + C x*𝟘
        rw [mul_zero,mul_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have hc : C (O x n) = C x := by rw [coefficient,coefficient,pilot_orbit,orbit_energy]
        have hh := dissipative p c b (O x n)
        rw [hc,same_inlet] at hh
        change L (G (O x n)) + (two*Q)*J (G (O x n)) (s n) ≤
            L x + C x * (D x n + I (U n x)*I (U n x))
        rw [write,left_distrib,← add_assoc,add_right_comm (L (G (O x n))) ((two*Q)*J (O x n) n)]
        have ht := TreeR.add_le_add_right ((two*Q)*J (O x n) n) hh
        rw [add_right_comm (L (O x n))] at ht
        rw [left_distrib (C x),← add_assoc]
        exact TreeR.le_trans ht (TreeR.add_le_add_right _ ih)

local notation "F₄" => DurationBound.four
local notation "B" => omegaHaarCompletion_pair

private theorem product_nn {x y : F} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
    have hh := TreeR.mul_le_mul_of_nonneg_left hx hy
    rwa [mul_zero] at hh

private theorem product_le {x y z w : F} (hx : 𝟘 ≤ x) (hxy : x ≤ y) (hz : 𝟘 ≤ z)
    (hzw : z ≤ w) : x*z ≤ y*w := by
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hx hxy) hzw
    have hi := TreeR.mul_le_mul_of_nonneg_left hz hxy
    rw [mul_comm z x,mul_comm z y] at hi
    exact TreeR.le_trans hi hh

private theorem two_nn : 𝟘 ≤ two := by
    have h := omegaReal_square_nonneg (𝟙 : F)
    rw [one_mul] at h
    exact c109_add_nonneg h h

private theorem four_nn : 𝟘 ≤ F₄ := c109_add_nonneg two_nn two_nn

def capacity (b : TreeN) (m : F) : F :=
    let q := cl104Beta b * cl104Beta b
    (F₄*q+two*q)+(F₄*q+F₄*F₄)*F₄*(m*m)

theorem coefficient_limit (x : V p) (m : F) (hm : E p x ≤ m) : C x ≤ capacity b m := by
    have hp : pilot p c x * pilot p c x ≤ E p x := by
        rw [← omegaHaarCompletion_pair_self]
        exact ff_amp_unit_pair_square p _ _ (LoadedContact.same p c _)
    have hq := omegaReal_square_nonneg (cl104Beta b)
    have hc := product_nn (c109_add_nonneg (product_nn four_nn hq) (product_nn four_nn four_nn)) four_nn
    rw [coefficient,capacity]
    rw [mul_assoc ((F₄*Q+F₄*F₄)*F₄)]
    exact TreeR.add_le_add_left _ (TreeR.mul_le_mul_of_nonneg_left hc
        (product_le (omegaReal_square_nonneg _) (TreeR.le_trans hp hm)
            (omegaHaarCompletion_energy_nonneg p x) hm))

theorem potential_upper (x : V p) (m : F) : L x ≤ capacity b m * X x := by
    have hq := omegaReal_square_nonneg (cl104Beta b)
    have hh : Q*Q ≤ two*Q := by
        have ha := omegaReal_square_nonneg (cl104A b)
        have h₀ := TreeR.add_le_add_left Q ha
        rw [add_zero,cl104_beta_sq] at h₀
        have h₁ := TreeR.mul_le_mul_of_nonneg_left hq h₀
        rw [mul_one] at h₁
        have h₂ := TreeR.add_le_add_left Q hq
        rw [add_zero] at h₂
        rw [right_distrib,one_mul]
        exact TreeR.le_trans h₁ h₂
    have hh₀ := omegaReal_square_nonneg (H x)
    have hh₁ := TreeR.add_le_add_left (H x*H x) (omegaReal_square_nonneg (record p c.toPorts x))
    rw [add_zero] at hh₁
    have ha := product_le (omegaReal_square_nonneg Q) hh hh₀ hh₁
    have hc := product_nn (c109_add_nonneg (product_nn four_nn hq) (product_nn four_nn four_nn)) four_nn
    have hk := product_nn (product_nn hc (omegaReal_square_nonneg m)) (active_nonnegative p c.toPorts x)
    rw [potential,capacity]
    rw [right_distrib (F₄*Q+two*Q),right_distrib (F₄*Q) (two*Q)]
    have he := TreeR.add_le_add (TreeR.add_le_add_left ((F₄*Q)*X x) ha) hk
    rwa [add_zero] at he

theorem potential_lower (x : V p) : (two*Q)*X x ≤ L x := by
    have hh := product_nn (product_nn two_nn (omegaReal_square_nonneg (cl104Beta b)))
        (active_nonnegative p c.toPorts x)
    have hk := product_nn (omegaReal_square_nonneg Q) (omegaReal_square_nonneg (H x))
    have ht := TreeR.add_le_add (TreeR.add_le_add_left ((two*Q)*X x) hh) hk
    rw [add_zero,add_zero,← right_distrib,← right_distrib] at ht
    exact ht

theorem relative_stability (r u : F) (v : V p) (m : F)
    (hm : E p (A p (loaded p c r u) v) ≤ m) (n : TreeN) :
    let x := A p (loaded p c r u) v
    (two*Q)*(X (O x n) + J (O x n) n) ≤ capacity b m * E p v := by
    let x := A p (loaded p c r u) v
    have ht := TreeR.add_le_add_right ((two*Q)*J (O x n) n) (potential_lower p c b (O x n))
    rw [← left_distrib] at ht
    have hh := TreeR.le_trans ht (response_bound p c b x n)
    have hd : 𝟘 ≤ D x n := by
        clear hh ht
        induction n with
        | nil => exact TreeR.le_refl _
        | cons i n ih => exact c109_add_nonneg ih (omegaReal_square_nonneg _)
    have hi := TreeR.mul_le_mul_of_nonneg_left hd (coefficient_limit p c b x m hm)
    rw [mul_comm (D x n),mul_comm (D x n)] at hi
    have h₁ := TreeR.le_trans hh (TreeR.add_le_add (potential_upper p c b x m) hi)
    have he : X x = X v := (relative_initial p c r u v).1
    have hf : D x n = D v n := relative_input p c b r u v n
    rw [← left_distrib,he,hf] at h₁
    have hq := omegaReal_square_nonneg (cl104Beta b)
    have hc := product_nn (c109_add_nonneg (product_nn four_nn hq) (product_nn four_nn four_nn)) four_nn
    have hk : 𝟘 ≤ capacity b m :=
        c109_add_nonneg (c109_add_nonneg (product_nn four_nn hq) (product_nn two_nn hq))
            (product_nn hc (omegaReal_square_nonneg m))
    exact TreeR.le_trans h₁ (TreeR.mul_le_mul_of_nonneg_left hk (joint_input_bound p c b v n))

local notation "Z" => LoadedContact.charge p c

theorem charge_bound (x : V p) (n : TreeN) :
    Z x + -Z (O x n) ≤ X (O x n) + J (O x n) n := by
    have hd : 𝟘 ≤ D x n := by
        induction n with
        | nil => exact TreeR.le_refl _
        | cons i n ih => exact c109_add_nonneg ih (omegaReal_square_nonneg _)
    have hh := all_inputs p c b x n
    change Z (O x n)+X (O x n)+J (O x n) n = Z x+X x+D x n at hh
    rw [add_assoc,add_assoc] at hh
    have ht := TreeR.add_le_add_left (Z x) (c109_add_nonneg (active_nonnegative p c.toPorts x) hd)
    rw [add_zero,← hh] at ht
    have hz := TreeR.add_le_add_right (-(Z (O x n))) ht
    rwa [add_right_comm (Z (O x n)),add_neg_cancel,zero_add] at hz

theorem capacity_pos (m : F) : 𝟘 < capacity b m := by
    have hq : 𝟘 < cl104Beta b * cl104Beta b := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h₁ : (𝟘:F) < 𝟙 := by
        rw [← ofQ_zero,← ofQ_one]
        exact TreeR.ofQ_lt_ofQ TOField.zero_lt_one
    have h₂ : (𝟘:F) < two := by
        have h := TreeR.add_lt_add_right 𝟙 h₁
        rw [zero_add] at h
        exact TreeR.lt_trans h₁ h
    have h₃ := TreeR.mul_pos h₂ hq
    have hs := product_nn four_nn (TreeR.le_of_lt hq)
    have hc := product_nn (c109_add_nonneg hs (product_nn four_nn four_nn)) four_nn
    have ht := TreeR.add_le_add (TreeR.add_le_add_right (two*Q) hs) (product_nn hc (omegaReal_square_nonneg m))
    rw [zero_add,add_zero] at ht
    exact TreeR.lt_of_lt_of_le h₃ ht

private theorem strict_reflection {z x y : F} (hz : 𝟘 < z) (h : z*x < z*y) : x < y := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := z) (Or.inr hz)
    have hh := (mul_comm i z).trans hi
    have hu : 𝟘 < i := by
        rcases TreeR.apart_of_mul_eq_one hh with ht|ht
        · have hv := TreeR.mul_lt_mul_of_pos_left hz ht
          rw [hi,mul_zero] at hv
          have hp : (𝟘:F) < 𝟙 := by
              rw [← ofQ_zero,← ofQ_one]
              exact TreeR.ofQ_lt_ofQ TOField.zero_lt_one
          exact (TreeR.lt_irrefl _ (TreeR.lt_trans hv hp)).elim
        · exact ht
    have hv := TreeR.mul_lt_mul_of_pos_left hu h
    rwa [← mul_assoc,← mul_assoc,hh,one_mul,one_mul] at hv

theorem uniform_quiet (m t : F) (ht : 𝟘 < t) :
    ∃ δ : F, 𝟘 < δ ∧ ∀ (r u : F) (v : V p), E p v < δ →
        let x := A p (loaded p c r u) v
        E p x ≤ m → ∀ n : TreeN,
            Z x + -Z (O x n) < t ∧ J (O x n) n < t ∧ X (O x n) + J (O x n) n < t := by
    have hq : 𝟘 < Q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h₂ : 𝟘 < two*Q := by
        rw [right_distrib,one_mul]
        have hh := TreeR.add_lt_add_right Q hq
        rw [zero_add] at hh
        exact TreeR.lt_trans hq hh
    have hc := capacity_pos b m
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := capacity b m) (Or.inr hc)
    let δ := i * (two*Q*t)
    have he : capacity b m * δ = two*Q*t := by
        unfold δ
        rw [← mul_assoc,hi,one_mul]
    have hn : 𝟘 < δ := by
        apply strict_reflection hc
        rw [mul_zero,he]
        exact TreeR.mul_pos h₂ ht
    refine ⟨δ,hn,?_⟩
    intro r u v hv x hm n
    have hx := TreeR.mul_lt_mul_of_pos_left hc hv
    rw [he] at hx
    have hu := TreeR.lt_of_le_of_lt (relative_stability p c b r u v m hm n) hx
    have hw : X (O x n) + J (O x n) n < t :=
        strict_reflection h₂ hu
    have hy := TreeR.add_le_add_right (J (O x n) n) (active_nonnegative p c.toPorts (O x n))
    rw [zero_add] at hy
    exact ⟨TreeR.lt_of_le_of_lt (charge_bound p c b x n) hw,TreeR.lt_of_le_of_lt hy hw,hw⟩

end CNNA.Radiative
