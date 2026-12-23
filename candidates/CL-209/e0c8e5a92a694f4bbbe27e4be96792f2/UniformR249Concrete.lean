import UniformR249Orbit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.UniformR249Concrete
open Energy FTree UniformPlaneWindow UniformR249Orbit
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "P" => r164EdgeProjection
local notation "W" => p3psWord
local notation "two" => omegaRealTwo
local notation "Q" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "three" => TreeN.one
local notation "four" => (s TreeN.one)

def c0 : Child (r248Arity three) := Child.first (TreeN.zero_lt_succ _)
def c1 : Child (r248Arity three) := Child.second (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _)))
def a (p : N) := r249Deep p three four [c0]
def b (p : N) := r249Deep p three four [c1]
def q (p : N) := r249Base p three

def basis (p : N) (side : Bool) : H p :=
    let e := r249Eval p three [] c0
    let f := r249Eval p three [] c1
    if side then D p e f else A p e f

def spectralQ (side : Bool) : QStar :=
    let e := r248CEnergy three four
    let cross := (-inv (r249M three))*e
    if side then e + -cross else e+cross

def dark (p : N) (side : Bool) : H p := omegaHaarCompletion_residual p (q p) (ffSiblingSum p (a p) (b p) (basis p side))
def word (p : N) := [a p,b p,q p]

theorem exact_grams (p : N) (side : Bool) :
    B p (basis p side) (dark p side) = 𝟘 ∧
    En p (dark p side) = (ofQ (spectralQ side) + -(ofQ (spectralQ side)*ofQ (spectralQ side))) * En p (basis p side) := by
    cases side with
    | false =>
        have h := ff_r249_ternary_quaternary_shared_rotation p false
        exact ⟨h.1,by rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]; exact h.2.1⟩
    | true =>
        have h := ff_r249_ternary_quaternary_shared_rotation p true
        exact ⟨h.1,by rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]; exact h.2.1⟩

theorem basis_norm (p : N) (side : Bool) : En p (basis p side) = if side then 𝟙+(𝟙+𝟙) else 𝟙 := by
    let e := r249Eval p three [] c0
    let f := r249Eval p three [] c1
    have he : B p e e = 𝟙 := r249_eval_unit p _ [] _
    have hf : B p f f = 𝟙 := r249_eval_unit p _ [] _
    let k : QStar := -inv (r249M three)
    have hd : c0 ≠ c1 := Child.first_ne_second _ _
    have h : B p e f = ofQ k := by
        change B p (r249Block p three [] (r249Amplitude three c0)) f = _
        rw [r249_eval_pair p three [] c1 _ (r249_amp_balanced _ _),r249_amp_other _ _ _ (Ne.symm hd)]
    have h' : B p f e = ofQ k := (omegaHaarCompletion_pair_comm p f e).trans h
    cases side with
    | false =>
        change En p (A p e f) = 𝟙
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,he,hf,h,h',← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_add]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
    | true =>
        change En p (D p e f) = 𝟙+(𝟙+𝟙)
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,he,hf,h,h',← ofQ_one,← ofQ_neg,
            ← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_neg,← ofQ_add,← ofQ_add,← ofQ_add]
        exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem factor_bounds (k : QStar) (hk0 : (𝟘 : QStar) < k) (hk1 : k ≤ 𝟙+r242HalfQ) :
    (𝟘 : QStar) < k*r248CEnergy three four ∧ k*r248CEnergy three four < 𝟙 := by
    have ep := r249C_energy_pos three four (TreeN.lt_succ_self _)
    have eb := r249C_energy_le_half three four (TreeN.le_of_lt (TreeN.lt_succ_self _))
    exact ⟨TOField.mul_pos hk0 ep, TOField.lt_of_le_of_lt
        (TOField.mul_le_mul (TOField.le_of_lt hk0) hk1 (TOField.le_of_lt ep) eb)
        (by decide +kernel : (𝟙+r242HalfQ)*r242HalfQ < (𝟙 : QStar))⟩

private theorem spectral_interval (side : Bool) : (𝟘 : QStar) < spectralQ side ∧ spectralQ side < 𝟙 := by
    let k : QStar := -inv (r249M three)
    let e := r248CEnergy three four
    cases side with
    | false =>
        change (𝟘 : QStar) < e + k*e ∧ e+k*e < 𝟙
        have he : e + k*e = (𝟙+k)*e := by rw [right_distrib,one_mul]
        rw [he]
        exact factor_bounds (𝟙+k) (by decide +kernel) (by decide +kernel)
    | true =>
        change (𝟘 : QStar) < e + -(k*e) ∧ e+ -(k*e) < 𝟙
        have hs : e + -(k*e) = (𝟙 + -k)*e := by
            rw [right_distrib,one_mul]
            exact congrArg (fun z : QStar => e+z) (neg_mul k e).symm
        rw [hs]
        exact factor_bounds (𝟙 + -k) (by decide +kernel) (by decide +kernel)

theorem spectral_pos (side : Bool) : (𝟘 : QStar) < spectralQ side + -(spectralQ side*spectralQ side) := by
    have h := spectral_interval side
    have hp : (𝟘:QStar) < 𝟙 + -spectralQ side := by
        have h' := TOField.add_lt_add_right (-spectralQ side) h.2
        rwa [add_neg_cancel] at h'
    change (𝟘:QStar) < spectralQ side + -(spectralQ side*spectralQ side)
    have h' := TOField.mul_pos h.1 hp
    rwa [left_distrib,mul_one,mul_neg] at h'

theorem positive_bands (p : N) (side : Bool) : 𝟘 < En p (basis p side) ∧ 𝟘 < En p (dark p side) := by
    have hv : 𝟘 < En p (basis p side) := by
        rw [basis_norm]
        cases side with
        | false => exact TreeR.zero_lt_one
        | true =>
            have h := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
            rw [zero_add] at h
            have h' := TreeR.add_lt_add_right 𝟙 h
            rw [add_assoc] at h'
            exact TreeR.lt_trans TreeR.zero_lt_one (TreeR.lt_trans h h')
    refine ⟨hv,?_⟩
    rw [(exact_grams p side).2,← ofQ_mul,← ofQ_neg,← ofQ_add]
    have h := TreeR.ofQ_lt_ofQ (spectral_pos side)
    rw [ofQ_zero] at h
    exact TreeR.mul_pos h hv

theorem one_band (p : N) (side : Bool) (δ : F) (hδ : 𝟘 < δ) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k → ∀ (z : F × F) (n : TreeN),
        let x := chart p (basis p side) (dark p side) z.1 z.2
        En p (tail p (omegaEdgeExhaustion k) (advance p (word p) n x)) ≤ (two*δ)*En p x := by
    cases side with
    | false =>
        have h := ff_r249_ternary_quaternary_shared_rotation p false
        exact orbit_relative p (word p) (basis p false) (dark p false) (ofQ (spectralQ false)) δ
            h.2.2.1 h.2.2.2 h.1 hδ (positive_bands p false).1 (positive_bands p false).2
    | true =>
        have h := ff_r249_ternary_quaternary_shared_rotation p true
        exact orbit_relative p (word p) (basis p true) (dark p true) (ofQ (spectralQ true)) δ
            h.2.2.1 h.2.2.2 h.1 hδ (positive_bands p true).1 (positive_bands p true).2

theorem both_bands (p : N) (δ : F) (hδ : 𝟘 < δ) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k → ∀ (side : Bool) (z : F × F) (n : TreeN),
        let x := chart p (basis p side) (dark p side) z.1 z.2
        En p (tail p (omegaEdgeExhaustion k) (advance p (word p) n x)) ≤ (two*δ)*En p x := by
    obtain ⟨j,hj⟩ := one_band p false δ hδ
    obtain ⟨l,hl⟩ := one_band p true δ hδ
    refine ⟨j+l,?_⟩
    intro k hk side z n
    cases side with
    | false => exact hj k (TreeN.le_trans (TreeN.le_add _ _) hk) z n
    | true =>
        have h : TreeN.PathLE l k := by
            apply TreeN.le_trans _ hk
            rw [TreeN.add_comm]
            exact TreeN.le_add _ _
        exact hl k h z n

theorem cross_band_read (p : N) (δ : F) (hδ : 𝟘 < δ) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k →
        ∀ (i h : Bool) (u z : F × F) (m n : TreeN),
        let x := chart p (basis p i) (dark p i) u.1 u.2
        let y := chart p (basis p h) (dark p h) z.1 z.2
        let e := defect p (omegaEdgeExhaustion k) (advance p (word p) m x) (advance p (word p) n y)
        e*e ≤ ((two*δ)*En p x)*((two*δ)*En p y) := by
    obtain ⟨j,hj⟩ := both_bands p δ hδ
    refine ⟨j,?_⟩
    intro k hk i h u z m n x y e
    have hx := hj k hk i u m
    have hy := hj k hk h z n
    change En p (tail p (omegaEdgeExhaustion k) (advance p (word p) m x)) ≤ (two*δ)*En p x at hx
    change En p (tail p (omegaEdgeExhaustion k) (advance p (word p) n y)) ≤ (two*δ)*En p y at hy
    rw [← advance_energy p (word p) m x] at hx
    rw [← advance_energy p (word p) n y] at hy
    have h' := square_bound p (omegaEdgeExhaustion k) (omegaEdgeExhaustion_nodup k)
        (advance p (word p) m x) (advance p (word p) n y) (two*δ)
        ((TreeR.nonneg_iff _).2 (rnonneg_mul ((TreeR.nonneg_iff _).1 omegaRealTwo_nonneg) ((TreeR.nonneg_iff _).1 (TreeR.le_of_lt hδ)))) hx hy
    rw [advance_energy,advance_energy] at h'
    exact h'

end LocalStar.Rootless.UniformR249Concrete
