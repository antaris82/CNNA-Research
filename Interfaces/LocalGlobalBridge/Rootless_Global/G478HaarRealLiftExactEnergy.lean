import Rootless_Global.G477HaarRealLiftHarmonicity
import Rootless_Global.G456HaarCommonCutConvergence
import Rootless_Global.G381RealEnergyPerturbation
import Rootless_Global.G295OneEdgeExactGlobalEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarEnergyForm_dom_form {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    (omegaHaarEnergyForm q hq hp).Dom (omegaHaarFormNorm q hq hp) TreeN.zero := by
  apply dom_of_le one_le_twoPow_zero
  intro p
  rw [one_mul]
  exact omegaHaarFiniteEnergyPair_form_le hq hp p

def omegaHaarFormEnergyValue {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x : Comp (omegaHaarFormNorm q hq hp)) : TreeR QStar :=
  cnorm2 (Comp.transfer (omegaHaarEnergyForm_dom_form hq hp) x)

theorem omegaHaarFormEnergyValue_stage_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)))
      (omegaHaarFormEnergyValue hq hp (cls X)) :=
  TreeR.ofQ_seq_converges (MC.pairCSeq (MC.transfer (omegaHaarEnergyForm_dom_form hq hp) X)
    (MC.transfer (omegaHaarEnergyForm_dom_form hq hp) X))

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)

theorem omegaHaarRealLiftMC_energy_upper (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (omegaHaarRealLiftMC b root hq hp X hX z label hl) F ≤ omegaHaarFormEnergyValue hq hp (cls X) := by
  apply omegaConverges_le_of_pointwise _ _ _ _
    (omegaHaarRealLiftMC_energyOn_converges b root hq hp X hX z label hl F)
    (omegaHaarFormEnergyValue_stage_converges hq hp X)
  intro n
  exact TreeR.ofQ_le_ofQ ((omegaHaarFiniteLift_energy_pair b root (X.seq n) (hX n) hq z label hl).1 F hF)

theorem omegaHaarRealLiftMC_stage_difference_reverse (k n : TreeN) (hn : TreeN.PathLE (X.mod k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v) +
      -omegaHaarRealLiftMC b root hq hp X hX z label hl v) F ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let A := fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  let V := omegaHaarRealLiftMC b root hq hp X hX z label hl
  have he : (fun v => A v + -V v) = fun v => -(V v + -A v) := by
    funext v
    exact (CRing.neg_sub' (A v) (V v)).symm
  change omegaRealEnergyOn (fun v => A v + -V v) F ≤ _
  rw [he,omegaRealEnergyOn_neg]
  exact omegaHaarRealLiftMC_strong b root hq hp X hX z label hl k n hn F hF

theorem omegaHaarRealLiftMC_energy_le_any_bound (M : TreeR QStar)
    (hM : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn (omegaHaarRealLiftMC b root hq hp X hX z label hl) F ≤ M) :
    omegaHaarFormEnergyValue hq hp (cls X) ≤ M := by
  let V := omegaHaarRealLiftMC b root hq hp X hX z label hl
  let E := omegaHaarFormEnergyValue hq hp (cls X)
  obtain ⟨B,hB⟩ := TreeR.archimedean E
  have hbudget : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn V F ≤ TreeR.ofQ (natCast B) := fun F hF =>
    TreeR.le_trans (omegaHaarRealLiftMC_energy_upper b root hq hp X hX z label hl F hF) (TreeR.le_of_lt hB)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let l := TreeN.succ k
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform (natCast B) (natCast_nonneg (K := QStar) B) l
  obtain ⟨N,hN⟩ := (omegaHaarFormEnergyValue_stage_converges hq hp X) l
  let n := TreeN.maxN (X.mod j) N
  have hn := TreeN.le_maxN_left (X.mod j) N
  let A := fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  have hupper : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn A F ≤ M + TreeR.ofQ (eps (K := QStar) l) := by
    intro F hF
    exact TreeR.le_trans (hj A V F (hbudget F hF)
      (omegaHaarRealLiftMC_stage_difference_reverse b root hq hp X hX z label hl j n hn F hF))
      (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) l)) (hM F hF))
  have hs : TreeR.ofQ (omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)) ≤ M + TreeR.ofQ (eps (K := QStar) l) := by
    apply omegaConverges_le_of_eventual_bound _ _ _
      (omegaHaarLiftCutEnergy_converges b root root (X.seq n) (hX n) hq z label hl) TreeN.zero
    intro H _
    let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) H
    have h := hupper F (omegaSectorEdgeCut_nodup _ _ _ _)
    change omegaRealEnergyOn (fun v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)) F ≤ _ at h
    rw [omegaRealEnergyOn_ofQ] at h
    exact h
  have he := (hN n (TreeN.le_maxN_right (X.mod j) N)).2
  have h := TreeR.le_trans he (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) l)) hs)
  change E ≤ (M + TreeR.ofQ (eps (K := QStar) l)) + TreeR.ofQ (eps (K := QStar) l) at h
  have hsums : TreeR.ofQ (eps (K := QStar) l) + TreeR.ofQ (eps (K := QStar) l) = TreeR.ofQ (eps (K := QStar) k) := by
    rw [← TreeR.ofQ_add]
    exact congrArg TreeR.ofQ (eps_succ_add k)
  rw [add_assoc M,hsums] at h
  exact h

theorem omegaHaarRealLiftMC_energy_exact :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarRealLiftMC b root hq hp X hX z label hl))
      (omegaHaarFormEnergyValue hq hp (cls X)) := by
  constructor
  · intro e he
    obtain ⟨F,hF,he⟩ := he
    rw [he]
    exact omegaHaarRealLiftMC_energy_upper b root hq hp X hX z label hl F hF
  · intro M hM
    apply omegaHaarRealLiftMC_energy_le_any_bound b root hq hp X hX z label hl M
    intro F hF
    exact hM _ ⟨F,hF,rfl⟩

end

theorem omegaHaarRealLift_energy_exact (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarRealLift b root hq hp z label hl x))
      (omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_energy_exact b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl

theorem omegaHaarRealLift_energy_exact_balanced (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp))
    (hx : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x)) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarRealLift b root hq hp z label hl x))
      (omegaHaarFormEnergyValue hq hp x) := by
  have he : omegaHaarFormBalanceProjection hq hp x = x := by
    apply omegaHaarFormEmbed_injective hq hp
    exact (omegaHaarFormBalanceProjection_embed hq hp x).trans (omegaHaarBalanceProjection_fixed hq _ hx)
  have h := omegaHaarRealLift_energy_exact b root hq hp z label hl x
  rw [he] at h
  exact h

end Rootless
end LocalStar
