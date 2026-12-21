import MovingReadBudget

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.UniformProbeBridge
open Energy MovingReadBudget

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "dist" => r86C_haarDist
local notation "norm" => r85D_energyNorm
local notation "F" => TreeR QStar

private theorem norm_motion (p : N) (w : List OmegaHaarAnchorIndex) (x : H p) :
    norm p (motion p w x) = norm p x := by
  unfold r85D_energyNorm
  rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
  exact congrArg r84C_sqrtR (p3dk_primitive_word_pair p w x x)

def ReadsBelow (p : N) (w : List OmegaHaarAnchorIndex) (v u : H p) (ε : F) : Prop :=
  ∀ x, B p (motion p w x) u + -(B p x v) ≤ norm p x * ε

theorem reads_below_iff_probe_dist (p : N) (w : List OmegaHaarAnchorIndex)
    (v u : H p) (ε : F) (hε : 𝟘 ≤ ε) :
    ReadsBelow p w v u ε ↔ dist p u (motion p w v) ≤ ε := by
  constructor
  · intro h
    let a := D p u (motion p w v)
    let x := motion p (p3dnReverseWord w) a
    have hw := exact_state_probe_witness p w v u
    have hx := h x
    change B p (motion p w x) u + -(B p x v) = omegaHaarCompletion_energy p a at hw
    rw [hw, norm_motion p (p3dnReverseWord w) a, ← r85D_energyNorm_square p a] at hx
    apply TreeR.le_of_not_lt
    intro hlt
    change ε < norm p a at hlt
    have ha := TreeR.lt_of_le_of_lt hε hlt
    exact (TreeR.not_lt_of_le hx) (TreeR.mul_lt_mul_of_pos_left ha hlt)
  · intro h x
    rw [exact_state_defect]
    have hUpper := r85D_pair_le_norm_mul p (motion p w x) (D p u (motion p w v))
    rw [norm_motion] at hUpper
    exact TreeR.le_trans hUpper (TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p x) h)

theorem family_reads_below_iff {I : Type} (p : N) (w : List OmegaHaarAnchorIndex)
    (v u : I → H p) (ε : F) (hε : 𝟘 ≤ ε) :
    (∀ x i, B p (motion p w x) (u i) + -(B p x (v i)) ≤ norm p x * ε) ↔
      (∀ i, dist p (u i) (motion p w (v i)) ≤ ε) := by
  constructor
  · intro h i
    exact (reads_below_iff_probe_dist p w (v i) (u i) ε hε).1 (fun x => h x i)
  · intro h x i
    exact (reads_below_iff_probe_dist p w (v i) (u i) ε hε).2 (h i) x

theorem probe_dist_le_from_approx_read (p : N) (w : List OmegaHaarAnchorIndex)
    (T : H p → H p) (v u : H p) (δ M ε : F) (hδ : 𝟘 ≤ δ) (hM : 𝟘 ≤ M) (hε : 𝟘 ≤ ε)
    (hn : norm p u ≤ M)
    (hT : ∀ x, dist p (T x) (motion p w x) ≤ norm p x * δ)
    (hr : ∀ x, B p (T x) u + -(B p x v) ≤ norm p x * ε) :
    dist p u (motion p w v) ≤ ε + δ*M := by
  have hcap : 𝟘 ≤ ε + δ*M := by
    have hh := TreeR.mul_le_mul_of_nonneg_left hδ hM
    rw [mul_zero] at hh
    have h := TreeR.add_le_add hε hh
    rwa [zero_add] at h
  apply (reads_below_iff_probe_dist p w v u _ hcap).1
  intro x
  have hDef : B p (motion p w x) u + -(B p x v) =
      (B p (T x) u + -(B p x v)) + B p (D p (motion p w x) (T x)) u := by
    rw [omegaHaarCompletion_pair_difference_left]
    generalize B p (motion p w x) u = a
    generalize B p (T x) u = c
    generalize B p x v = v'
    rw [← add_assoc, add_comm (c + -v') a, add_assoc a (c + -v') (-c),
      add_comm c (-v'), add_assoc (-v') c (-c), add_neg_cancel, add_zero]
  rw [hDef]
  have hCS := r85D_pair_le_norm_mul p (D p (motion p w x) (T x)) u
  change _ ≤ dist p (motion p w x) (T x) * norm p u at hCS
  rw [r87C_haarDist_comm p (motion p w x) (T x)] at hCS
  have hn₁ := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p u) (hT x)
  rw [mul_comm (norm p u),mul_comm (norm p u)] at hn₁
  have hδx := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p x) hδ
  rw [mul_zero] at hδx
  have hn₂ := TreeR.mul_le_mul_of_nonneg_left hδx hn
  have hk := TreeR.add_le_add (hr x) (TreeR.le_trans hCS (TreeR.le_trans hn₁ hn₂))
  rwa [mul_assoc, ← left_distrib] at hk

theorem approx_family_two_sided {I : Type} (p : N) (w : List OmegaHaarAnchorIndex)
    (T : H p → H p) (v u : I → H p) (δ M η : F) (hη : ∀ i, dist p (u i) (motion p w (v i)) ≤ η)
    (hn : ∀ i, norm p (u i) ≤ M)
    (hT : ∀ x, dist p (T x) (motion p w x) ≤ norm p x * δ) :
    ∀ x i, (B p (T x) (u i) + -(B p x (v i)) ≤ norm p x * (δ*M+η)) ∧
      (B p x (v i) + -(B p (T x) (u i)) ≤ norm p x * (δ*M+η)) := by
  intro x i
  have h₁ := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p (u i)) (hT x)
  rw [mul_comm (norm p (u i)),mul_comm (norm p (u i))] at h₁
  have h₂ := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.le_trans (r85D_energyNorm_nonneg p (D p (T x) (motion p w x))) (hT x)) (hn i)
  have h₃ := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p x) (hη i)
  have h := TreeR.add_le_add (TreeR.le_trans h₁ h₂) h₃
  rw [mul_assoc, ← left_distrib] at h
  exact ⟨TreeR.le_trans (read_upper p w x (v i) (T x) (u i)) h,
    TreeR.le_trans (read_reverse_upper p w x (v i) (T x) (u i)) h⟩

theorem approx_family_probe_dist {I : Type} (p : N) (w : List OmegaHaarAnchorIndex)
    (T : H p → H p) (v u : I → H p) (δ M ε : F) (hδ : 𝟘 ≤ δ) (hM : 𝟘 ≤ M) (hε : 𝟘 ≤ ε)
    (hn : ∀ i, norm p (u i) ≤ M)
    (hT : ∀ x, dist p (T x) (motion p w x) ≤ norm p x * δ)
    (hr : ∀ x i, B p (T x) (u i) + -(B p x (v i)) ≤ norm p x * ε) :
    ∀ i, dist p (u i) (motion p w (v i)) ≤ ε + δ*M :=
  fun i => probe_dist_le_from_approx_read p w T (v i) (u i) δ M ε hδ hM hε (hn i) hT (fun x => hr x i)

end LocalStar.Rootless.UniformProbeBridge
