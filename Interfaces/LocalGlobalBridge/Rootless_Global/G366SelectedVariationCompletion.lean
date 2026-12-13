import Rootless_Global.G365FiniteVariationBinaryCapacity
import Rootless_Global.G348SelectedFiniteInterpolation
import Rootless_Global.G349RationalStrongLiftCriterion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaFiniteSelectedVariation (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) : Prop :=
  ∃ moves : List OmegaCoMovingMove,
    (∀ m, InL m moves → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) ∧
    U = omegaFiniteCoMovingPotential moves

theorem omegaFiniteSelectedVariation_sub (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root cs U)
    (hV : OmegaFiniteSelectedVariation root cs V) :
    OmegaFiniteSelectedVariation root cs (fun x => U x + -V x) := by
  obtain ⟨hu, hsu, ⟨us, hus, hzu⟩⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs U).mp hU
  obtain ⟨hv, hsv, ⟨vs, hvs, hzv⟩⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs V).mp hV
  apply (omegaFiniteCoMoving_intrinsic_iff root cs hcs _).mpr
  refine ⟨?_, ?_, appL us vs, ?_, ?_⟩
  · intro x hx
    rw [hu x hx, hv x hx, neg_zero, add_zero]
  · intro v h c hc x hx
    show U x + -V x = U v + -V v
    rw [hsu v h c hc x hx, hsv v h c hc x hx]
  · intro x hx
    cases inL_appL_cases us vs hx with
    | inl h => exact hus x h
    | inr h => exact hvs x h
  · intro x hx hn
    rw [hzu x hx (fun h => hn (inL_appL_left vs h)),
      hzv x hx (fun h => hn (inL_appL_right us h)), neg_zero, add_zero]

theorem omegaFiniteSelectedVariation_bounded (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (hU : OmegaFiniteSelectedVariation root cs U) :
    omegaBoundedEnergy TreeN.zero U := by
  obtain ⟨moves, _, he⟩ := hU
  rw [he]
  exact omegaFiniteGradient_boundedEnergy TreeN.zero _ (omegaFiniteCoMoving_finiteGradient moves)

theorem omegaFiniteSelectedVariation_difference_square (root v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteSelectedVariation root cs U) (hV : OmegaFiniteSelectedVariation root cs V)
    (hv : OmegaSelectedDescendant root cs v)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (fun x => U x + -V x) M) :
    (U v + -V v) * (U v + -V v) ≤ M := by
  obtain ⟨moves, hm, he⟩ := omegaFiniteSelectedVariation_sub root cs hcs U V hU hV
  rw [he] at hM
  have hb := omegaFiniteCoMoving_binary_capacity_at_selected root v cs hcs moves hm hv
    c d hne hc hd M hM
  have hval := congrFun he v
  change U v + -V v = omegaFiniteCoMovingPotential moves v at hval
  rw [hval]
  exact hb

theorem omegaFiniteSelectedVariation_eval_modulus (root v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (hv : OmegaSelectedDescendant root cs v)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) :
    TOField.IsModulus (fun n => U n v) (fun k => μ (k + k)) := by
  intro k n m hn hm
  have h := omegaFiniteSelectedVariation_difference_square root v cs hcs (U n) (U m)
    (hU n) (hU m) hv c d hne hc hd (eps (K := QStar) (k + k)) (hμ (k + k) n m hn hm)
  rw [eps_add k k] at h
  exact Energy.abs_le_of_sq_le (eps_nonneg (K := QStar) k) h

theorem omegaFiniteSelectedVariation_limit_uniform (root anchor v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (ha : ¬ OmegaInCone TreeN.zero root anchor)
    (hv : OmegaSelectedDescendant root cs v)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs)
    (k n : TreeN) (hn : TreeN.PathLE (μ (k + k)) n) :
    TreeR.RClose (TreeR.ofQ (U n v)) (omegaGeneralLimitPotential U μ hμ anchor v) (eps k) := by
  have h := omegaGeneralLimitPotential_converges U μ hμ anchor v
  have hf : (fun i => TreeR.ofQ (U i v + -U i anchor)) = (fun i => TreeR.ofQ (U i v)) := by
    funext i
    have hz := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs (U i)).mp (hU i)).1 anchor ha
    rw [hz, neg_zero, add_zero]
  rw [hf] at h
  exact TreeR.close_of_cauchy_of_converges
    (TreeR.rcauchyMod_ofQ (omegaFiniteSelectedVariation_eval_modulus root v cs hcs U μ hU hμ hv c d hne hc hd)) h hn

theorem omegaFiniteSelectedVariation_limit_off_finite (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (ha : ¬ OmegaInCone TreeN.zero root anchor)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs)
    (k : TreeN) : ∃ S : List (OmegaNode TreeN.zero),
      ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S →
        TreeR.RClose (𝟘 : TreeR QStar) (omegaGeneralLimitPotential U μ hμ anchor v) (eps k) := by
  let n := μ (k + k)
  obtain ⟨_, _, ⟨S, _, hz⟩⟩ := (omegaFiniteCoMoving_intrinsic_iff root cs hcs (U n)).mp (hU n)
  refine ⟨S, ?_⟩
  intro v hv hn
  have h := omegaFiniteSelectedVariation_limit_uniform root anchor v cs hcs U μ hU hμ ha hv c d hne hc hd k n (TreeN.le_refl _)
  rw [hz v hv hn, TreeR.ofQ_zero] at h
  exact h

theorem omegaFiniteSelectedVariation_limit_ray_tail (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (ha : ¬ OmegaInCone TreeN.zero root anchor)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs)
    (ρ : OmegaForwardRay TreeN.zero) (hρ : OmegaSelectedForwardRay root cs ρ) (k : TreeN) :
    ∃ N : TreeN, ∀ j : TreeN,
      TreeR.RClose (𝟘 : TreeR QStar)
        (omegaGeneralLimitPotential U μ hμ anchor (omegaForwardVertex ρ (N + j))) (eps k) := by
  obtain ⟨S, hS⟩ := omegaFiniteSelectedVariation_limit_off_finite root anchor cs hcs U μ hU hμ ha c d hne hc hd k
  refine ⟨omegaFiniteCutBound ρ S, ?_⟩
  intro j
  exact hS _ (omegaSelectedForwardRay_descendant root cs ρ hρ _)
    (omegaForwardRay_tail_avoids ρ S j)


def omegaSelectedVariationTracked (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) : OmegaTrackedRationalEnergyData where
  potential := U
  modulus := μ
  cauchy := hμ
  bounded := fun n => omegaFiniteSelectedVariation_bounded root cs (U n) (hU n)

theorem omegaSelectedVariationTracked_strongEnergy (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (k n : TreeN) (hn : TreeN.PathLE (μ k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (omegaTrackedRationalLimitDifference
      (omegaSelectedVariationTracked root cs U μ hU hμ) anchor n) F ≤ TreeR.ofQ (eps (K := QStar) k) :=
  omegaTrackedRationalLimit_strongEnergy (omegaSelectedVariationTracked root cs U μ hU hμ) anchor k n hn F hF

theorem omegaSelectedVariationTracked_limit_off_finite (root anchor : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n))
    (hμ : OmegaGeneralEnergyCauchy U μ) (ha : ¬ OmegaInCone TreeN.zero root anchor)
    (c d : TreeN) (hne : c ≠ d) (hc : InL c cs) (hd : InL d cs) (k : TreeN) :
    ∃ S : List (OmegaNode TreeN.zero), ∀ v, OmegaSelectedDescendant root cs v → ¬ InL v S →
      TreeR.RClose (𝟘 : TreeR QStar)
        ((omegaTrackedRationalLimit (omegaSelectedVariationTracked root cs U μ hU hμ) anchor).potential v) (eps k) :=
  omegaFiniteSelectedVariation_limit_off_finite root anchor cs hcs U μ hU hμ ha c d hne hc hd k

theorem omegaFiniteSelectedVariation_limit_exterior (root anchor x : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n)) (hμ : OmegaGeneralEnergyCauchy U μ)
    (ha : ¬ OmegaInCone TreeN.zero root anchor) (hx : ¬ OmegaInCone TreeN.zero root x) :
    omegaGeneralLimitPotential U μ hμ anchor x = 𝟘 := by
  have h := omegaGeneralLimitPotential_converges U μ hμ anchor x
  have hf : (fun n => TreeR.ofQ (U n x + -U n anchor)) = (fun _ => (𝟘 : TreeR QStar)) := by
    funext n
    have hz := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs (U n)).mp (hU n)).1
    rw [hz x hx, hz anchor ha, neg_zero, add_zero, TreeR.ofQ_zero]
  rw [hf] at h
  have h0 : TreeR.ConvergesTo (fun _ => (𝟘 : TreeR QStar)) 𝟘 := by
    intro k
    exact ⟨TreeN.zero, fun _ _ => TreeR.rclose_self (𝟘 : TreeR QStar) (eps k) (eps_nonneg (K := QStar) k)⟩
  exact TreeR.limit_unique h h0

theorem omegaFiniteSelectedVariation_limit_sideConstant (root anchor v x : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (U : TreeN → OmegaNode TreeN.zero → QStar) (μ : TreeN → TreeN)
    (hU : ∀ n, OmegaFiniteSelectedVariation root cs (U n)) (hμ : OmegaGeneralEnergyCauchy U μ)
    (hv : OmegaSelectedDescendant root cs v) (c : TreeN) (hc : ¬ InL c cs)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) x) :
    omegaGeneralLimitPotential U μ hμ anchor x = omegaGeneralLimitPotential U μ hμ anchor v := by
  have h1 := omegaGeneralLimitPotential_converges U μ hμ anchor x
  have h2 := omegaGeneralLimitPotential_converges U μ hμ anchor v
  have hf : (fun n => TreeR.ofQ (U n x + -U n anchor)) =
      (fun n => TreeR.ofQ (U n v + -U n anchor)) := by
    funext n
    have hs := ((omegaFiniteCoMoving_intrinsic_iff root cs hcs (U n)).mp (hU n)).2.1
    rw [hs v hv c hc x hx]
  rw [hf] at h1
  exact TreeR.limit_unique h1 h2

end Rootless
end LocalStar
