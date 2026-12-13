import Rootless_Global.G446FiniteHaarBlockDecomposition
import Rootless_Global.G0eGaugeResponseDomain
import Rootless_Global.G340BalancedSectorCoMovingDirichlet

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaEnergyEmbed_add {q : TreeN} (Q : PosForm q) (p r : FinPot q) :
    Comp.add (Energy.embed Q p) (Energy.embed Q r) = Energy.embed Q (p.add r) := by
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  change Q.sq ((p.add r).sub (p.add r)) ≤ eps k * eps k
  rw [Q.sq_sub_self]
  exact mul_self_nonneg _

theorem omegaHaarBoundaryFamilySum_embed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (A : Word (Child q) → TreeN → QStar) (L : List (Word (Child q))) :
    omegaHaarBoundaryFamilySum hq (fun u => u) A L =
      Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarBlockPotSum hq A L) := by
  induction L with
  | nil =>
    change Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq (omegaHaarConstantCode q 𝟘)) =
      Energy.embed (omegaHaarWeightedForm q hq) FinPot.zero
    apply (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr
    intro w
    cases w with
    | nil => exact omegaHaarConstantCodePot_nil q hq 𝟘
    | cons c v => exact omegaHaarConstantCodePot_cons q hq 𝟘 c v
  | cons u L ih =>
    change Comp.add (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))))
      (omegaHaarBoundaryFamilySum hq (fun u => u) A L) =
      Energy.embed (omegaHaarWeightedForm q hq) ((omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add (omegaHaarBlockPotSum hq A L))
    rw [ih]
    exact omegaEnergyEmbed_add _ _ _

def omegaHaarCoefficientPotential (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) : OmegaNode TreeN.zero → QStar :=
  fun x => sumL (omegaHaarCoefficientList _ p) (fun u => omegaShiftedHaarMode (TreeN.succ b)
    (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b p u) x)

def omegaHaarFiniteLift (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) : OmegaNode TreeN.zero → QStar :=
  omegaAddConstant TreeN.zero (omegaHaarCoefficientPotential b root p) (p.fn [])

def omegaHaarCoefficientEnergy (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b))) : QStar :=
  sumL (omegaHaarCoefficientList _ p) (fun u => omegaBalancedAmplitudeNorm (TreeN.succ b) (omegaHaarCodeAmplitude b p u) *
    (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))

theorem omegaHaarCoefficientList_identity_nodup (q : TreeN) (p : FinPot q) :
    NodupL (mapL (fun u : Word (Child q) => u) (omegaHaarCoefficientList q p)) :=
  sectorNodupMap _ _ (fun _ _ h => h) (omegaHaarCoefficientList_nodup q p)

theorem omegaHaarCoefficientPotential_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaHaarCoefficientPotential b root p) (omegaHaarCoefficientEnergy b p) :=
  omegaHaarFamily_distinct_energy_exact b root (fun u => u) (omegaHaarCodeAmplitude b p) z label hl
    (omegaHaarCoefficientList _ p) (omegaHaarCoefficientList_identity_nodup _ p)
    (fun u _ => omegaHaarCodeAmplitude_balanced b p h u)

theorem omegaHaarFiniteLift_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaHaarFiniteLift b root p) (omegaHaarCoefficientEnergy b p) := by
  have he := omegaHaarCoefficientPotential_energy b root p h z label hl
  constructor
  · exact omegaEnergyBound_addConstant _ _ _ _ he.1
  · intro M hM
    apply he.2
    intro F hF
    have hh := hM F hF
    change omegaEnergyOn TreeN.zero (omegaAddConstant TreeN.zero (omegaHaarCoefficientPotential b root p) (p.fn [])) F ≤ M at hh
    rw [omegaEnergyOn_addConstant] at hh
    exact hh

theorem omegaHaarFiniteLift_selectedKirchhoff (b : TreeN) (root v : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    omegaSelectedNodeKirchhoff (omegaHaarFiniteLift b root p) v (omegaSelectedChildIndices (TreeN.succ b)) := by
  let U := omegaHaarCoefficientPotential b root p
  have hm := (omegaHaarFamily_global_kirchhoff (TreeN.succ b) root (fun u => u) (omegaHaarCodeAmplitude b p)
    z label hl (omegaHaarCoefficientList _ p) (fun u _ => omegaHaarCodeAmplitude_balanced b p h u) v).2
  change U (omegaParent TreeN.zero v) + FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => U (omegaStep TreeN.zero v c.idx)) =
    (natCast (TreeN.succ (TreeN.succ b)) + 𝟙) * U v at hm
  have hf := omegaMeanKirchhoff_implies_flux (TreeN.succ (TreeN.succ b)) (U (omegaParent TreeN.zero v)) (U v)
    (fun c => U (omegaStep TreeN.zero v c.idx)) hm
  have hK : omegaSelectedNodeKirchhoff U v (omegaSelectedChildIndices (TreeN.succ b)) := by
    unfold omegaSelectedNodeKirchhoff
    rw [omegaSelectedChildIndices_sum]
    change U (omegaParent TreeN.zero v) + -U (omegaStep TreeN.zero (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)) = _
    rw [omegaStep_parent]
    exact hf
  unfold omegaHaarFiniteLift omegaSelectedNodeKirchhoff
  rw [omegaEdgeDrop_addConstant]
  have hh : sumL (omegaSelectedChildIndices (TreeN.succ b))
      (fun c => omegaEdgeDrop TreeN.zero (omegaAddConstant TreeN.zero U (p.fn [])) (v,c)) =
        sumL (omegaSelectedChildIndices (TreeN.succ b)) (fun c => omegaEdgeDrop TreeN.zero U (v,c)) :=
    sumL_congr (fun c _ => omegaEdgeDrop_addConstant TreeN.zero U (p.fn []) (v,c))
  rw [hh]
  exact hK

theorem omegaHaarFiniteLift_side_constant (b : TreeN) (root v : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (k : TreeN)
    (hk : ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteLift b root p (omegaStep TreeN.zero v k) = omegaHaarFiniteLift b root p v := by
  exact congrArg (fun x : QStar => x + p.fn [])
    ((omegaHaarFamily_global_kirchhoff (TreeN.succ b) root (fun u => u) (omegaHaarCodeAmplitude b p)
      z label hl (omegaHaarCoefficientList _ p) (fun u _ => omegaHaarCodeAmplitude_balanced b p h u) v).1 k hk)

theorem omegaHaarFiniteLift_trace (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (h : OmegaHaarFiniteBalanced p)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero (omegaHaarFiniteLift b root p) M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b TreeN.zero root (omegaHaarFiniteLift b root p) M hM (omegaEnergyBound_nonneg _ _ _ hM) hp =
      Energy.embed (omegaHaarWeightedForm (TreeN.succ (TreeN.succ b)) (natCast_pos (TreeN.zero_lt_succ _))) p := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let U := omegaHaarCoefficientPotential b root p
  let A := omegaHaarCodeAmplitude b p
  let L := omegaHaarCoefficientList q p
  let E := omegaHaarCoefficientEnergy b p
  have hU : omegaEnergyBound TreeN.zero U E := (omegaHaarCoefficientPotential_energy b root p h z label hl).1
  have h0 : omegaEnergyBound TreeN.zero (fun _ => p.fn []) 𝟘 := by
    intro F _
    rw [omegaEnergyOn_const]
    exact le_refl _
  change omegaPotentialCylinderTrace b TreeN.zero root (fun x => U x + p.fn []) M hM (omegaEnergyBound_nonneg _ _ _ hM) hp = _
  rw [omegaPotentialCylinderTrace_add b TreeN.zero root U (fun _ => p.fn []) E 𝟘 M hU h0 hM hp]
  rw [show omegaPotentialCylinderTrace b TreeN.zero root U E hU (omegaEnergyBound_nonneg _ _ _ hU) hp =
    omegaHaarBoundaryFamilySum hq (fun u => u) A L from
      omegaHaarFamily_trace_sum b root (fun u => u) A z label hl L (omegaHaarCoefficientList_identity_nodup q p)
        (fun u _ => omegaHaarCodeAmplitude_balanced b p h u) hp E hU]
  rw [omegaPotentialCylinderTrace_constant b TreeN.zero root (p.fn []) 𝟘 h0 (omegaEnergyBound_nonneg _ _ _ h0) hp,
    omegaHaarBoundaryFamilySum_embed hq A L]
  change Comp.add (Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarBlockPotSum hq A L))
    (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq (omegaHaarConstantCode q (p.fn [])))) = _
  apply (omegaEnergyEmbed_add _ _ _).trans
  apply (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr
  intro w
  exact (add_comm _ _).trans (omegaBalancedPot_block_decomposition b p hq h w)

def omegaFiniteCylinderHarmonicLift (b : TreeN) (root : OmegaNode TreeN.zero)
    (C : OmegaFiniteCylinderCode (TreeN.succ (TreeN.succ b))) : OmegaNode TreeN.zero → QStar :=
  omegaHaarFiniteLift b root (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) C)

theorem omegaFiniteCylinderHarmonicLift_correct (b : TreeN) (root : OmegaNode TreeN.zero)
    (C : OmegaFiniteCylinderCode (TreeN.succ (TreeN.succ b)))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    let U := omegaFiniteCylinderHarmonicLift b root C
    let p := omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) C
    let E := omegaHaarCoefficientEnergy b p
    ∃ hE : OmegaExactPrimitiveEnergy TreeN.zero U E,
      (∀ v, omegaSelectedNodeKirchhoff U v (omegaSelectedChildIndices (TreeN.succ b))) ∧
      omegaPotentialCylinderTrace b TreeN.zero root U E hE.1 (omegaEnergyBound_nonneg _ _ _ hE.1) hp =
        omegaFiniteCylinderEmbed _ (natCast_pos (TreeN.zero_lt_succ _)) (Quot.mk _ C) := by
  let p := omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) C
  have hb : OmegaHaarFiniteBalanced p := omegaHaarWordPot_balanced _
  exact ⟨omegaHaarFiniteLift_energy b root p hb z label hl,
    fun v => omegaHaarFiniteLift_selectedKirchhoff b root v p hb z label hl,
    omegaHaarFiniteLift_trace b root p hb z label hl _ _ hp⟩

end Rootless
end LocalStar
