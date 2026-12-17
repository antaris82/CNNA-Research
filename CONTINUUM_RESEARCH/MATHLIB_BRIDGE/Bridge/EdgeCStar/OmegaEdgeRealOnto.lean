import Bridge.EdgeCStar.OmegaEdgeRealOperators
import Rootless_Global.G547HaarCompletionEmbedding
import Phase3_0100.GlobalCommutant
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeRealOnto.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeRealOnto.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy ListOps

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "V" => OmegaRealHilbert
local notation "A" => V →L[ℝ] V
local notation "ρ" => omegaRealEmbed p
local notation "E" => omegaHaarCompletion_energy p
local notation "Δ" => omegaHaarCompletion_difference p

theorem omega_real_embed_difference (x y : H) :
    ρ (Δ x y) = ρ x - ρ y := by
    have hn : ρ (omegaHaarCompletion_neg p y) = -ρ y := by
        apply eq_neg_of_add_eq_zero_left
        rw [add_comm, ← omega_real_embed_add, omegaHaarCompletion_add_neg_cancel, omega_real_embed_zero]
    unfold omegaHaarCompletion_difference
    rw [omega_real_embed_add, hn, sub_eq_add_neg]

private theorem diff_sample_iff (x y : H) (r : QStar) :
    (∀ l : List OmegaRealEdge, NodupL l →
      omegaRealEnergyOn (fun v =>
        (omegaHaarNamedEnergyCompletion_pinned p x).potential v +
        -(omegaHaarNamedEnergyCompletion_pinned p y).potential v) l ≤ TreeR.ofQ r) ↔
      ‖ρ x - ρ y‖ ^ 2 ≤ rationalValue r := by
    have h := omegaHaarCompletion_energy_exact p (Δ x y)
    rw [← omega_real_embed_difference, omega_real_embed_energy, ← real_ofQ, ← real_le]
    constructor
    · intro hh
      apply h.2
      rintro _ ⟨l,hl,rfl⟩
      rw [omegaHaarCompletion_difference_pinned]
      exact hh l hl
    · intro hh l hl
      apply TreeR.le_trans ?_ hh
      apply h.1
      refine ⟨l,hl,?_⟩
      rw [omegaHaarCompletion_difference_pinned]

def realStage (a : OmegaHaarNamedStage) : V := ρ (omegaHaarCompletion_includeNamed p a)

private theorem strong_stage_bound (X : OmegaHaarNamedEnergyCauchy p) (k : TreeN) :
    ∃ n : TreeN, ∀ m : TreeN, TreeN.PathLE n m →
      ‖ρ (omegaHaarNamedEnergy_class p X) - realStage p (X.stage m)‖ ^ 2 ≤
        rationalValue (TOField.eps (K := QStar) k) := by
    obtain ⟨n,hn⟩ := omegaHaarNamedEnergyLimit_strong p X k
    refine ⟨n, fun m hm => ?_⟩
    apply (diff_sample_iff p _ _ _).mp
    intro l hl
    rw [omegaHaarCompletion_includeNamed_pinned]
    exact hn m hm l hl

theorem omega_real_stage_dense : DenseRange (realStage p) := by
    have hd := omega_real_embed_dense p
    have hm : Set.range ρ ⊆ closure (Set.range (realStage p)) := by
        rintro _ ⟨X,rfl⟩
        induction X using Quotient.ind with
        | _ X =>
          apply Metric.mem_closure_iff.mpr
          intro ε hε
          obtain ⟨k,hk⟩ := precision_cofinal (ε ^ 2) (sq_pos_of_pos hε)
          obtain ⟨n,hn⟩ := strong_stage_bound p X k
          refine ⟨realStage p (X.stage n), ⟨X.stage n,rfl⟩, ?_⟩
          rw [dist_eq_norm]
          exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hn n (TreeN.le_refl n)).trans_lt hk)
    intro x
    exact (closure_minimal hm isClosed_closure) (hd x)

private def stageTolerance (k : TreeN) : ℝ :=
    Real.sqrt (rationalValue (TOField.eps (K := QStar) k)) / 2

private theorem stageTolerance_pos (k : TreeN) : 0 < stageTolerance k := by
    exact div_pos (Real.sqrt_pos.mpr (positive_precision k)) (by norm_num)

private theorem stageTolerance_mono {k n : TreeN} (h : TreeN.PathLE k n) :
    stageTolerance n ≤ stageTolerance k := by
    unfold stageTolerance
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt ((rational_le _ _).mp (TOField.eps_le_eps h))) (by norm_num)

private theorem approx_exists (u : V) (k : TreeN) :
    ∃ a : OmegaHaarNamedStage, dist u (realStage p a) < stageTolerance k := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp
      (omega_real_stage_dense p u) _ (stageTolerance_pos k)
    exact ⟨a,ha⟩

private def approximatingStage (u : V) (k : TreeN) : OmegaHaarNamedStage :=
    Classical.choose (approx_exists p u k)

private theorem approximatingStage_spec (u : V) (k : TreeN) :
    dist u (realStage p (approximatingStage p u k)) < stageTolerance k :=
    Classical.choose_spec (approx_exists p u k)

private def realNamedLimit (u : V) : OmegaHaarNamedEnergyCauchy p where
  stage := approximatingStage p u
  modulus := id
  cauchy := by
    intro k n m hn hm l hl
    change TreeN.PathLE k n at hn
    change TreeN.PathLE k m at hm
    have h1 := (approximatingStage_spec p u n).le.trans (stageTolerance_mono hn)
    have h2 := (approximatingStage_spec p u m).le.trans (stageTolerance_mono hm)
    let X := omegaHaarCompletion_includeNamed p (approximatingStage p u n)
    let Y := omegaHaarCompletion_includeNamed p (approximatingStage p u m)
    have hs : dist (ρ X) (ρ Y) ≤ Real.sqrt (rationalValue (TOField.eps (K := QStar) k)) := by
      have hh := dist_triangle (ρ X) u (ρ Y)
      rw [dist_comm (ρ X) u] at hh
      change dist u (ρ X) ≤ _ at h1
      change dist u (ρ Y) ≤ _ at h2
      unfold stageTolerance at h1 h2
      linarith
    have hb := (sq_le_sq₀ (dist_nonneg : 0 ≤ dist (ρ X) (ρ Y)) (Real.sqrt_nonneg _)).mpr hs
    rw [dist_eq_norm, Real.sq_sqrt (positive_precision k).le] at hb
    have hh := (diff_sample_iff p X Y _).mpr hb l hl
    rw [omegaHaarCompletion_includeNamed_pinned, omegaHaarCompletion_includeNamed_pinned] at hh
    exact hh

def omegaRealReconstruct (u : V) : H :=
    omegaHaarNamedEnergy_class p (realNamedLimit p u)

theorem omega_real_reconstruct_right (u : V) : ρ (omegaRealReconstruct p u) = u := by
    let x := omegaRealReconstruct p u
    by_contra hne
    have hd : 0 < dist (ρ x) u := dist_pos.mpr hne
    obtain ⟨k,hk⟩ := precision_cofinal ((dist (ρ x) u / 2) ^ 2)
      (sq_pos_of_pos (div_pos hd (by norm_num)))
    obtain ⟨n,hn⟩ := strong_stage_bound p (realNamedLimit p u) k
    let m := TreeN.maxN n k
    have h1 := (hn m (TreeN.le_maxN_left _ _)).trans_lt hk
    have h2 := (approximatingStage_spec p u m).le.trans
      (stageTolerance_mono (TreeN.le_maxN_right n k))
    let v := realStage p (approximatingStage p u m)
    change ‖ρ x-v‖ ^ 2 < (dist (ρ x) u / 2) ^ 2 at h1
    have dd := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp h1
    have hh := dist_triangle (ρ x) v u
    rw [dist_eq_norm (ρ x) v, dist_comm v u] at hh
    change dist u v ≤ stageTolerance k at h2
    have hs : Real.sqrt (rationalValue (TOField.eps (K := QStar) k)) < dist (ρ x) u / 2 := by
        apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [Real.sq_sqrt (positive_precision k).le]
        exact hk
    unfold stageTolerance at h2
    linarith

theorem omega_real_embed_surjective : Function.Surjective (ρ) :=
    fun u => ⟨omegaRealReconstruct p u, omega_real_reconstruct_right p u⟩

theorem omega_real_reconstruct_left (x : H) : omegaRealReconstruct p (ρ x) = x :=
    omega_real_embed_injective p (omega_real_reconstruct_right p (ρ x))

theorem omega_real_commutant_scalar (T : A)
    (ht : ∀ a, Commute T (omegaRealSector p a)) :
    ∃ r : ℝ, T = r • (1 : A) := by
    let U : R165Endo p := fun x => omegaRealReconstruct p (T (ρ x))
    have hu (x : H) : ρ (U x) = T (ρ x) := omega_real_reconstruct_right p _
    have hcomm : R181SectorCommutant p U := by
        intro a x
        apply omega_real_embed_injective p
        rw [hu, ← omega_real_sector_apply, ← omega_real_sector_apply, hu]
        exact congrArg (fun f : A => f (ρ x)) (ht a).eq
    have hadd (x y : H) :
        U (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (U x) (U y) := by
        apply omega_real_embed_injective p
        rw [hu, omega_real_embed_add, omega_real_embed_add, hu, hu, map_add]
    have hscale (r : TreeRStar) (x : H) :
        U (omegaHaarCompletion_scale p r x) = omegaHaarCompletion_scale p r (U x) := by
        apply omega_real_embed_injective p
        rw [hu, omega_real_embed_scale, omega_real_embed_scale, hu, map_smul]
    let r := p3cxAnchorScalar p U ⟨p,TreeN.zero⟩
    refine ⟨realValue r, omega_real_extend_unique p _ _ ?_⟩
    intro x
    change T (ρ x) = realValue r • ρ x
    rw [← hu, p3cx_global_real_commutant_scalar p U hcomm hadd hscale, omega_real_embed_scale]

theorem omega_real_sector_bicommutant :
    Set.centralizer (Set.centralizer (Set.range (omegaRealSector p))) = (Set.univ : Set A) := by
    apply Set.eq_univ_of_forall
    intro f g hg
    obtain ⟨r,rfl⟩ := omega_real_commutant_scalar p g (fun a =>
      (hg _ (Set.mem_range_self a)).symm)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes r f

end
end CNNAComparison
