import Phase3_0149.AdjointLayerOscillation
import Phase3_0149.ComplementForkDynamics

open CSR CRing TreeR
namespace LocalStar.Rootless



local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))

theorem p3ab_no_homogeneous_word (p : N) (z : TreeZ) (b : TreeN) (w : List N)
    (x : H p) (hx : p3arK p z b x = x) (hu : ip p x x = 𝟙) :
    p3wlEvalLetters p (p3fdStageWord b w) x ≠ p3aoJ p z b x := by
  intro he
  let a := A (s (z+TreeZ.oneZ)) b
  have hP := (p3ar_relative_kernel p z b x).mp hx
  have hz : P p a x = Z p := (p3ar_A_kernel p z b x).mp hP.2
  have hm : P p a (U p x) = U p x := by
    rw [← p3ar_projection_shift,hP.1]
  have hE := p3fd_stage_word_preserves_sector_energy p (s (z+TreeZ.oneZ)) b w x
  change ip p (P p a (p3wlEvalLetters p (p3fdStageWord b w) x))
    (P p a (p3wlEvalLetters p (p3fdStageWord b w) x)) = ip p (P p a x) (P p a x) at hE
  rw [he,p3ao_first_quarter p z b x hx,hm,hz,omegaHaarCompletion_pair_zero_left,
    p3sel_transport_pair,hu] at hE
  exact TreeR.zero_ne_one hE.symm

theorem p3ab_no_homogeneous_operator (z : TreeZ) (b : TreeN) (w : List N) :
    ¬ ∀ x : H (s z), p3wlEvalLetters (s z) (p3fdStageWord b w) x = p3aoJ (s z) z b x := by
  intro he
  obtain ⟨x,hx,hu⟩ := p3ao_exists_unit_start z b
  exact p3ab_no_homogeneous_word (s z) z b w x hx hu (he x)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ab_no_homogeneous_word
#print axioms LocalStar.Rootless.p3ab_no_homogeneous_operator
