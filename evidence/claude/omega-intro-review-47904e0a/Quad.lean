import Rootless_Global.G0j20IntrinsicDtNMatrixAction

/-! Claude: E_A(g) = sum over A of g(x) * (current at x). Check lemma for the review, not a candidate. -/
open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.IntroReview

theorem cross_zero (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs) (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeCrossEnergy vs g (fun _ => 𝟘) 𝟘 := by
  obtain ⟨E, hE⟩ := omegaFiniteFreeEnergy_exists vs hne g
  refine ⟨E, 𝟘, E, hE, ⟨_, omegaPrimitiveFreeResponse_const vs (fun _ => 𝟘) 𝟘 (fun _ _ => rfl)⟩, ?_, ?_⟩
  · have e : (fun v => g v + (𝟘 : QStar)) = g := funext fun v => add_zero (g v)
    rw [e]; exact hE
  · rw [mul_zero, add_zero, add_zero]

theorem cross_list (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (g h A : OmegaNode TreeN.zero → QStar)
    (hA : ∀ x, OmegaFiniteTerminalFlux vs g x (A x)) (L : List (OmegaNode TreeN.zero)) :
    OmegaFiniteFreeCrossEnergy vs g (fun v => sumL L (fun x => h x * pt x v)) (sumL L (fun x => h x * A x)) := by
  induction L with
  | nil => exact cross_zero vs hne g
  | cons x L ih =>
    exact omegaFiniteFreeCrossEnergy_add_right vs hne g (omegaScale TreeN.zero (h x) (omegaTerminalPoint x)) _ _ _
      (omegaFiniteFreeCrossEnergy_smul_right vs hne g (omegaTerminalPoint x) (A x) (h x) (hA x)) ih

theorem delta_sum {L : List (OmegaNode TreeN.zero)} (hL : NodupL L) {v : OmegaNode TreeN.zero} (hv : InL v L)
    (g : OmegaNode TreeN.zero → QStar) : sumL L (fun x => g x * pt x v) = g v := by
  have e : ∀ x, InL x L → g x * pt x v = pt v x * g x := by
    intro x _
    by_cases h : x = v
    · subst h; rw [pt_self]; exact mul_comm _ _
    · rw [pt_ne h, pt_ne (fun k => h k.symm), mul_zero, zero_mul]
  rw [sumL_congr e]
  exact sumL_pt_mem hL hv g

/-- The energy form of the finite response: `E_A(g) = <g, Lambda_A g>`. -/
theorem energy_eq_current_pairing (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (g A : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hA : ∀ x, OmegaFiniteTerminalFlux vs g x (A x)) (hE : OmegaFiniteFreeEnergy vs g E) :
    E = sumL (FTree.dedupL vs) (fun x => g x * A x) := by
  have hc := cross_list vs hne g g A hA (FTree.dedupL vs)
  obtain ⟨E', F, G, h1, h2, h3, hp⟩ := hc
  have ag : ∀ v, InL v vs → sumL (FTree.dedupL vs) (fun x => g x * pt x v) = g v := fun v hv =>
    delta_sum (FTree.nodup_dedupL vs) ((FTree.mem_dedupL vs v).mpr hv) g
  have h2' := (omegaFiniteFreeEnergy_congr_values vs _ g ag F).mp h2
  have h3' := (omegaFiniteFreeEnergy_congr_values vs _ (fun v => g v + g v) (fun v hv => congrArg (fun t => g v + t) (ag v hv)) G).mp h3
  exact (omegaFiniteFreeCrossEnergy_self vs hne g _ E ⟨E', F, G, h1, h2', h3', hp⟩ hE).symm

end LocalStar.Rootless.IntroReview
#print axioms LocalStar.Rootless.IntroReview.energy_eq_current_pairing
