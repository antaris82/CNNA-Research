import UniformR249Concrete

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.UniformR249Joint
open Energy FTree UniformPlaneWindow UniformR249Orbit UniformR249Concrete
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

variable (p : N)
theorem basis_cross : B p (basis p false) (basis p true) = 𝟘 := by
    let e := r249Eval p three [] c0
    let f := r249Eval p three [] c1
    have he : B p e e = 𝟙 := r249_eval_unit p _ [] _
    have hf : B p f f = 𝟙 := r249_eval_unit p _ [] _
    have hc : B p f e = B p e f := omegaHaarCompletion_pair_comm p f e
    change B p (A p e f) (D p e f) = 𝟘
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,he,hf,hc]
    rw [add_assoc, ← add_assoc (-(B p e f)),neg_add_cancel,zero_add,add_neg_cancel]

theorem basis_fixed (side : Bool) : Q p (q p) (basis p side) = basis p side := by
    have he : Q p (q p) (r249Eval p three [] c0) = r249Eval p three [] c0 := r249_eval_fixed p three [] c0
    have hf : Q p (q p) (r249Eval p three [] c1) = r249Eval p three [] c1 := r249_eval_fixed p three [] c1
    cases side with
    | false => change Q p (q p) (A p (r249Eval p three [] c0) (r249Eval p three [] c1)) = A p (r249Eval p three [] c0) (r249Eval p three [] c1); rw [omegaHaarCompletion_reminimize_add,he,hf]
    | true => change Q p (q p) (D p (r249Eval p three [] c0) (r249Eval p three [] c1)) = D p (r249Eval p three [] c0) (r249Eval p three [] c1); rw [omegaHaarCompletion_reminimize_difference,he,hf]

theorem bright_dark_cross (i j : Bool) : B p (basis p i) (dark p j) = 𝟘 := by
    rw [← basis_fixed p i]
    exact omegaHaarCompletion_reminimize_residual_pair_zero p (q p) _ _

theorem dark_cross : B p (dark p false) (dark p true) = 𝟘 := by
    have h := ff_foil_primitive_word_pair p (word p) (basis p false) (basis p true)
    have h₀ := (ff_r249_ternary_quaternary_shared_rotation p false).2.2.1
    have h₁ := (ff_r249_ternary_quaternary_shared_rotation p true).2.2.1
    change W p (word p) (basis p false) = A p (S p (𝟙+ -(two*ofQ (spectralQ false))) (basis p false)) (S p two (dark p false)) at h₀
    change W p (word p) (basis p true) = A p (S p (𝟙+ -(two*ofQ (spectralQ true))) (basis p true)) (S p two (dark p true)) at h₁
    rw [h₀,h₁,basis_cross,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        basis_cross,bright_dark_cross,omegaHaarCompletion_pair_comm p (dark p false) (basis p true),bright_dark_cross] at h
    simp only [mul_zero,add_zero,zero_add] at h
    have ht : (𝟘:F) < two := by
        unfold omegaRealTwo
        have h := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
        rw [zero_add] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h
    have hn : two ≠ 𝟘 := fun h => TreeR.lt_irrefl _ (h ▸ ht)
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne hn (TreeR.eq_zero_of_mul_eq_zero_of_ne hn h)

def plane (side : Bool) (z : F × F) := chart p (basis p side) (dark p side) z.1 z.2

theorem plane_cross (x y : F × F) : B p (plane p false x) (plane p true y) = 𝟘 := by
    unfold plane chart
    rw [omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        basis_cross,bright_dark_cross,omegaHaarCompletion_pair_comm p (dark p false) (basis p true),bright_dark_cross,dark_cross]
    simp only [mul_zero,add_zero]

theorem joint_energy (x y : H p) (hx : B p x y = 𝟘) : En p (A p x y) = En p x + En p y := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        hx,omegaHaarCompletion_pair_comm p y x,hx,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem tail_add (L : List (OmegaOrientedEdge o)) (x y : H p) :
    tail p L (A p x y) = A p (tail p L x) (tail p L y) := by
    have h := tail_chart p L x y 𝟙 𝟙
    unfold chart at h
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one] at h
    exact h

def joint (x y : F × F) := A p (plane p false x) (plane p true y)

def separate (x y : F × F) (m n : TreeN) := A p (advance p (word p) m (plane p false x)) (advance p (word p) n (plane p true y))

theorem separate_orthogonal (x y : F × F) (m n : TreeN) :
    B p (advance p (word p) m (plane p false x)) (advance p (word p) n (plane p true y)) = 𝟘 := by
    have h₀ := ff_r249_ternary_quaternary_shared_rotation p false
    have h₁ := ff_r249_ternary_quaternary_shared_rotation p true
    have a := chart_advance p (word p) (basis p false) (dark p false) (ofQ (spectralQ false)) h₀.2.2.1 h₀.2.2.2 x m
    have b := chart_advance p (word p) (basis p true) (dark p true) (ofQ (spectralQ true)) h₁.2.2.1 h₁.2.2.2 y n
    change advance p (word p) m (plane p false x) = plane p false (iterate (ofQ (spectralQ false)) x m) at a
    change advance p (word p) n (plane p true y) = plane p true (iterate (ofQ (spectralQ true)) y n) at b
    rw [a,b,plane_cross]

theorem separate_energy (x y : F × F) (m n : TreeN) : En p (separate p x y m n) = En p (joint p x y) := by
    unfold separate joint
    rw [joint_energy p _ _ (separate_orthogonal p x y m n),advance_energy,advance_energy,
        joint_energy p _ _ (plane_cross p x y)]

theorem joint_orbit (x y : F × F) (n : TreeN) : advance p (word p) n (joint p x y) = separate p x y n n := by
    unfold advance joint separate
    exact ff_run_add p _ _ _

theorem joint_window (δ : F) (hδ : 𝟘 < δ) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k →
        ∀ (x y : F × F) (m n : TreeN),
        En p (tail p (omegaEdgeExhaustion k) (separate p x y m n)) ≤ (two*(two*δ))*En p (joint p x y) := by
    obtain ⟨j,hj⟩ := both_bands p δ hδ
    refine ⟨j,?_⟩
    intro k hk x y m n
    have h₀ := hj k hk false x m
    have h₁ := hj k hk true y n
    change En p (tail p (omegaEdgeExhaustion k) (advance p (word p) m (plane p false x))) ≤ (two*δ)*En p (plane p false x) at h₀
    change En p (tail p (omegaEdgeExhaustion k) (advance p (word p) n (plane p true y))) ≤ (two*δ)*En p (plane p true y) at h₁
    unfold separate joint
    rw [tail_add,joint_energy p _ _ (plane_cross p x y)]
    apply TreeR.le_trans (p3h_energy_add_bound p _ _)
    have h := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₀)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₁)
    rw [left_distrib]
    rw [mul_assoc (two) (two*δ),mul_assoc (two) (two*δ)]
    exact h

theorem joint_read_window (δ : F) (hδ : 𝟘 < δ) :
    ∃ j : TreeN, ∀ k : TreeN, TreeN.PathLE j k →
        ∀ (x y z w : F × F) (m n r t : TreeN),
        En p (joint p x y) ≤ 𝟙 → En p (joint p z w) ≤ 𝟙 →
        let e := defect p (omegaEdgeExhaustion k) (separate p x y m n) (separate p z w r t)
        e ≤ two*(two*δ) ∧ -e ≤ two*(two*δ) := by
    obtain ⟨j,hj⟩ := joint_window p δ hδ
    refine ⟨j,?_⟩
    intro k hk x y z w m n r t hb hc e
    let f := two*(two*δ)
    have f0 : 𝟘 ≤ f := (TreeR.nonneg_iff _).2 (rnonneg_mul
        ((TreeR.nonneg_iff _).1 omegaRealTwo_nonneg) (rnonneg_mul
        ((TreeR.nonneg_iff _).1 omegaRealTwo_nonneg) ((TreeR.nonneg_iff _).1 (TreeR.le_of_lt hδ))))
    have hx := hj k hk x y m n
    have hy := hj k hk z w r t
    rw [← separate_energy p x y m n] at hx
    rw [← separate_energy p z w r t] at hy
    have h := square_bound p (omegaEdgeExhaustion k) (omegaEdgeExhaustion_nodup k)
        (separate p x y m n) (separate p z w r t) f f0 hx hy
    rw [separate_energy,separate_energy] at h
    have ha := TreeR.mul_le_mul_of_nonneg_left f0 hb
    have hb' := TreeR.mul_le_mul_of_nonneg_left f0 hc
    rw [mul_one] at ha hb'
    have hn : 𝟘 ≤ f*En p (joint p z w) := (TreeR.nonneg_iff _).2 (rnonneg_mul
        ((TreeR.nonneg_iff _).1 f0) ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _)))
    have h₀ := TreeR.mul_le_mul_of_nonneg_left hn ha
    rw [mul_comm (f*En p (joint p z w)),mul_comm (f*En p (joint p z w))] at h₀
    have h₁ := TreeR.mul_le_mul_of_nonneg_left f0 hb'
    have hsq : e*e ≤ f*f := TreeR.le_trans h (TreeR.le_trans h₀ h₁)
    refine ⟨r67C_le_of_sq_le e f f0 hsq,r67C_le_of_sq_le (-e) f f0 ?_⟩
    rw [neg_mul_neg]
    exact hsq

end LocalStar.Rootless.UniformR249Joint
