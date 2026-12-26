import Phase3_0266.OutletBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim)
open CNNA.LoadedContact (pulse loaded)
open CNNA.Radiative (occupation autonomous_release orbit)

namespace CNNA.VanishingDark

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site) (b : TreeN)
local notation "A" => occupation p c
local notation "Y" => ffLateralOut p c.g.second

private theorem cell (z x y : F) :
    z*(x*x) ≤ z*(𝟙+z)*((x + -y)*(x + -y)) + (𝟙+z)*(y*y) := by
    have h : z*(x*x) + (z*x + -((𝟙+z)*y))*(z*x + -((𝟙+z)*y)) =
        z*(𝟙+z)*((x + -y)*(x + -y)) + (𝟙+z)*(y*y) :=
        by
          let pz := PE.var o
          let px := PE.var (s o)
          let py := PE.var (s (s o))
          exact fast_sound (lookup [z,x,y]) (show fastCheck
            (pz*(px*px)+(pz*px + -((PE.one+pz)*py))*(pz*px + -((PE.one+pz)*py)))
            (pz*(PE.one+pz)*((px + -py)*(px + -py))+(PE.one+pz)*(py*py)) = true from by decide +kernel)
    have g := TreeR.add_le_add_left (z*(x*x)) (omegaReal_square_nonneg (z*x + -((𝟙+z)*y)))
    rwa [add_zero,h] at g

theorem finite_band (x y : V p) (n : TreeN) (z : F) :
    z*A x n ≤ z*(𝟙+z)*A (D p x y) n + (𝟙+z)*A y n := by
    induction n with
    | nil =>
        change z*𝟘 ≤ z*(𝟙+z)*𝟘 + (𝟙+z)*𝟘
        rw [mul_zero,mul_zero,mul_zero,zero_add]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have g := TreeR.add_le_add ih (cell z (B p (Y (s n)) x) (B p (Y (s n)) y))
        rw [occupation,occupation,occupation,omegaHaarCompletion_pair_difference_right,
            left_distrib z,left_distrib (z*(𝟙+z)),left_distrib (𝟙+z),add_add_add_comm]
        exact g

theorem finite_comparison (x y : V p) (U : V p → V p) (n : TreeN)
    (hu : ∀ v w, B p (U v) (U w) = B p v w) (z : F) (hz : 𝟘 < z) :
    z*A (U x) n ≤ z*(𝟙+z)*E p (D p x y) + (𝟙+z)*A (U y) n := by
    have hb := OutletBudget.bound p c (D p (U x) (U y)) n
    rw [IsometricLimit.distance p U hu] at hb
    have h₀ : 𝟘 ≤ z*(𝟙+z) := by
        rw [left_distrib,mul_one]
        exact c109_add_nonneg (TreeR.le_of_lt hz) (omegaReal_square_nonneg z)
    exact TreeR.le_trans (finite_band p c _ _ n z)
        (TreeR.add_le_add_right _ (TreeR.mul_le_mul_of_nonneg_left h₀ hb))

theorem tradeoff (x y : V p) (U : TreeN → V p → V p) (j : TreeN → TreeN) (q η : F)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hx : ConvergesTo (fun n => A (U n x) (j n)) q)
    (hy : ConvergesTo (fun n => A (U n y) (j n)) η)
    (z : F) (hz : 𝟘 < z) :
    z*q ≤ z*(𝟙+z)*E p (D p x y) + (𝟙+z)*η :=
    omegaConverges_le_of_pointwise _ _ _ _
        (TreeR.converges_mul (omegaRealConverges_constant z) hx)
        (TreeR.converges_add (omegaRealConverges_constant (z*(𝟙+z)*E p (D p x y)))
            (TreeR.converges_mul (omegaRealConverges_constant (𝟙+z)) hy))
        (fun n => finite_comparison p c x y (U n) (j n) (hu n) z hz)

private theorem shrink (q d : F) (h : ∀ z : F, 𝟘 < z → z*q ≤ z*(𝟙+z)*d) : q ≤ d := by
    let f := fun n => ofQ (eps (K := QStar) n)
    have hp (n : TreeN) : 𝟘 < f n := by
        rw [← ofQ_zero]
        exact ofQ_lt_ofQ (eps_pos _)
    have hf : ConvergesTo f 𝟘 := by
        intro k
        refine ⟨k,fun n hn => ?_⟩
        rw [zero_add]
        exact ⟨ofQ_le_ofQ (eps_le_eps hn),
            c109_add_nonneg (TreeR.le_of_lt (hp n)) (TreeR.le_of_lt (hp k))⟩
    have upper (n : TreeN) : q ≤ (𝟙+f n)*d := by
        have hh := h (f n) (hp n)
        rw [mul_assoc] at hh
        exact TreeR.le_of_not_lt (fun gt =>
            TreeR.not_lt_of_le hh (TreeR.mul_lt_mul_of_pos_left (hp n) gt))
    have hg := omegaConverges_le_of_pointwise _ _ _ _ (omegaRealConverges_constant q)
        (TreeR.converges_mul (TreeR.converges_add (omegaRealConverges_constant 𝟙) hf)
            (omegaRealConverges_constant d)) upper
    rwa [add_zero,one_mul] at hg

theorem limit_cost (x y : V p) (U : TreeN → V p → V p) (j : TreeN → TreeN) (q : F)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hy : ConvergesTo (fun n => A (U n y) (j n)) 𝟘)
    (hx : ConvergesTo (fun n => A (U n x) (j n)) q) :
    q ≤ E p (D p x y) := by
    apply shrink
    intro z hz
    have h := tradeoff p c x y U j q 𝟘 hu hx hy z hz
    rwa [mul_zero,add_zero] at h


private theorem penalty (d η z : F) (hz : 𝟘 < z)
    (h : z*((𝟙+z)*(𝟙+z)*d) ≤ z*(𝟙+z)*d + (𝟙+z)*η) : z*z*d ≤ η := by
    have h₁ : z*((𝟙+z)*(𝟙+z)*d) = z*(𝟙+z)*d + (𝟙+z)*(z*z*d) :=
        by
          let pz := PE.var o
          let pd := PE.var (s o)
          exact fast_sound (lookup [z,d]) (show fastCheck
            (pz*((PE.one+pz)*(PE.one+pz)*pd))
            (pz*(PE.one+pz)*pd+(PE.one+pz)*(pz*pz*pd)) = true from by decide +kernel)
    rw [h₁] at h
    have hh := TreeR.add_le_add_right (-(z*(𝟙+z)*d)) h
    rw [add_comm (z*(𝟙+z)*d) _,add_assoc,add_neg_cancel,add_zero,
        add_comm (z*(𝟙+z)*d) _,add_assoc,add_neg_cancel,add_zero] at hh
    have hp : 𝟘 < 𝟙+z := by
        have h₀ : 𝟘 ≤ (𝟙 : F) := by
            have hh₀ := omegaReal_square_nonneg (𝟙 : F)
            rwa [one_mul] at hh₀
        have gt := TreeR.add_lt_add_right 𝟙 hz
        rw [zero_add,add_comm z] at gt
        exact TreeR.lt_of_le_of_lt h₀ gt
    exact TreeR.le_of_not_lt (fun gt =>
        TreeR.not_lt_of_le hh (TreeR.mul_lt_mul_of_pos_left hp gt))

theorem dark_floor (x y : V p) (U : TreeN → V p → V p) (j : TreeN → TreeN) (z η : F)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hz : 𝟘 < z)
    (hx : ConvergesTo (fun n => A (U n x) (j n)) ((𝟙+z)*(𝟙+z)*E p (D p x y)))
    (hy : ConvergesTo (fun n => A (U n y) (j n)) η) :
    z*z*E p (D p x y) ≤ η :=
    penalty _ η z hz (tradeoff p c x y U j _ η hu hx hy z hz)

theorem hidden_cost (x y : V p) (U : TreeN → V p → V p) (j : TreeN → TreeN) (r t : F)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hy : ConvergesTo (fun n => A (U n y) (j n)) 𝟘)
    (hx : ConvergesTo (fun n => A (U n x) (j n)) (r*r+t*t))
    (l : TreeN) (hi : E p (trim p c (D p x y) l) ≤ t*t) :
    r*r ≤ E p (D p (D p x y) (trim p c (D p x y) l)) := by
    have h := limit_cost p c x y U j _ hu hy hx
    rw [PairBudget.split p (D p x y) (FullReturn.inletCut c.toPorts l)] at h
    have h₁ := TreeR.le_trans h (TreeR.add_le_add_right _ hi)
    have h₂ := TreeR.add_le_add_right (-(t*t)) h₁
    rwa [add_assoc,add_neg_cancel,add_zero,add_comm (t*t) _,add_assoc,add_neg_cancel,add_zero] at h₂

theorem fixed_tail (x y : V p) (r t : F) (hr : 𝟘 < r*r) :
    ∃ m, ∀ l, m ≤ₚ l → E p (trim p c (D p x y) l) ≤ t*t →
    ∀ (U : TreeN → V p → V p) (j : TreeN → TreeN),
    (∀ n v w, B p (U n v) (U n w) = B p v w) → ConvergesTo (fun n => A (U n y) (j n)) 𝟘 →
    ¬ ConvergesTo (fun n => A (U n x) (j n)) (r*r+t*t) := by
    obtain ⟨w,hw,hw'⟩ := TreeR.exists_rat_between hr
    rw [← ofQ_zero] at hw
    obtain ⟨i,hi⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hw)
    obtain ⟨m,hm⟩ := InfiniteBlocks.small_error p c (D p x y) i
    refine ⟨m,fun l hl hv U j hu hy hx => ?_⟩
    have h := hidden_cost p c x y U j r t hu hy hx l hv
    have ht := TreeR.lt_of_le_of_lt (hm l hl) (TreeR.lt_trans (ofQ_lt_ofQ hi) hw')
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h ht)

private theorem symm_poly (x y v : F) :
    (x + -v) + -(v + -y) = (y + -v) + -(v + -x) := by
    let px := PE.var o
    let py := PE.var (s o)
    let pv := PE.var (s (s o))
    exact fast_sound (lookup [x,y,v]) (show fastCheck
      ((px + -pv) + -(pv + -py)) ((py + -pv) + -(pv + -px)) = true from by decide +kernel)

theorem no_reproduction (r u t : F) (ht : u*t = 𝟙) (hr : 𝟘 < r*r) (d : TreeN)
    (U : TreeN → V p → V p) (j : TreeN → TreeN)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hy : ConvergesTo (fun n => A (U n (loaded p c r u)) (j n)) 𝟘) :
    let x := pulse p c r u t d
    ConvergesTo (fun n => A (orbit p c b x (s (s d)+n)) (s n)) (r*r+t*t) ∧
        ¬ ConvergesTo (fun n => A (U n x) (j n)) (r*r+t*t) := by
    have hh := (autonomous_release p c b r u t ht d).2.2.2.2.1
    refine ⟨hh,fun hc => ?_⟩
    have h := limit_cost p c (pulse p c r u t d) (loaded p c r u) U j _ hu hy hc
    have e := (PairBudget.actual_distances p c b r u t ht d o).1
    have he : E p (D p (pulse p c r u t d) (loaded p c r u)) =
        E p (D p (loaded p c r u) (pulse p c r u t d)) := by
        rw [PairBudget.separation,PairBudget.separation,
            omegaHaarCompletion_pair_comm p (pulse p c r u t d) (loaded p c r u)]
        exact symm_poly _ _ _
    rw [he,e] at h
    have hl := TreeR.add_lt_add_right (t*t) hr
    rw [zero_add] at hl
    exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hl h)

end CNNA.VanishingDark
