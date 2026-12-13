import Rootless_Global.G449FiniteHaarEnergyOperator

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem omegaHaarCodeAmplitude_congr (b : TreeN) {p r : FinPot (TreeN.succ (TreeN.succ b))}
    (h : FinPot.Eqv p r) (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    omegaHaarCodeAmplitude b p u = omegaHaarCodeAmplitude b r u := by
  unfold omegaHaarCodeAmplitude
  apply congrArg (omegaFiniteSectorAmplitudeExtend b)
  funext c
  exact h (c::u)

theorem omegaHaarCodeAmplitude_add (b : TreeN) (p r : FinPot (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) :
    omegaHaarCodeAmplitude b (p.add r) u = fun k => omegaHaarCodeAmplitude b p u k + omegaHaarCodeAmplitude b r u k :=
  omegaFiniteSectorAmplitudeExtend_add b _ _

theorem omegaShiftedHaarMode_zeroAmplitude (b : TreeN) (root v : OmegaNode TreeN.zero) :
    omegaShiftedHaarMode b root (fun _ => 𝟘) v = 𝟘 := by
  unfold omegaShiftedHaarMode
  split
  · unfold omegaNoteSectorProfile
    exact zero_mul _
  · rfl

theorem omegaShiftedHaarMode_addAmplitude (b : TreeN) (root v : OmegaNode TreeN.zero) (A B : TreeN → QStar) :
    omegaShiftedHaarMode b root (fun c => A c + B c) v =
      omegaShiftedHaarMode b root A v + omegaShiftedHaarMode b root B v := by
  letI : Decidable (OmegaInCone TreeN.zero root v) := omegaConeDecidable root v
  unfold omegaShiftedHaarMode
  by_cases h : OmegaInCone TreeN.zero root v
  · simp only [ite_eq_left h]
    unfold omegaNoteSectorProfile
    exact right_distrib _ _ _
  · simp only [ite_eq_right h,zero_add]

theorem omegaHaarCodeAmplitude_zero_off_depth (b : TreeN) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (h : TreeN.PathLT p.dep (Word.depth u)) :
    omegaHaarCodeAmplitude b p u = fun _ => 𝟘 := by
  funext k
  unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
  split
  · apply p.vanishFrom
    change TreeN.PathLE (TreeN.succ p.dep) (TreeN.succ (Word.depth u))
    exact succ_le_succ' (TreeN.le_of_lt h)
  · rfl

theorem omegaHaarCoefficientPotential_on (b : TreeN) (root v : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (N : TreeN) (hN : TreeN.PathLE p.dep N) :
    omegaHaarCoefficientPotential b root p v =
      sumL (Tfull (TreeN.succ (TreeN.succ b)) N).verts (fun u => omegaShiftedHaarMode (TreeN.succ b)
        (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b p u) v) := by
  unfold omegaHaarCoefficientPotential omegaHaarCoefficientList
  apply sumL_sub_carrier (Tfull _ p.dep).nodup (Tfull _ N).nodup
  · intro u hu
    exact (Tfull_mem N u).mpr (TreeN.le_trans ((Tfull_mem p.dep u).mp hu) hN)
  · intro u _ hu
    cases TreeN.le_or_lt (Word.depth u) p.dep with
    | inl h => exact (hu ((Tfull_mem p.dep u).mpr h)).elim
    | inr h => rw [omegaHaarCodeAmplitude_zero_off_depth b p u h,omegaShiftedHaarMode_zeroAmplitude]

theorem omegaHaarFiniteLift_congr (b : TreeN) (root : OmegaNode TreeN.zero)
    {p r : FinPot (TreeN.succ (TreeN.succ b))} (h : FinPot.Eqv p r) :
    omegaHaarFiniteLift b root p = omegaHaarFiniteLift b root r := by
  funext v
  let N := TreeN.maxN p.dep r.dep
  unfold omegaHaarFiniteLift omegaAddConstant
  rw [omegaHaarCoefficientPotential_on b root v p N (TreeN.le_maxN_left _ _),
    omegaHaarCoefficientPotential_on b root v r N (TreeN.le_maxN_right _ _),h []]
  apply congrArg (fun a : QStar => a + r.fn [])
  apply sumL_congr
  intro u _
  rw [omegaHaarCodeAmplitude_congr b h u]

theorem omegaFiniteCylinderHarmonicLift_congr (b : TreeN) (root : OmegaNode TreeN.zero)
    (C D : OmegaFiniteCylinderCode (TreeN.succ (TreeN.succ b))) (h : OmegaFiniteCylinderEquiv C D) :
    omegaFiniteCylinderHarmonicLift b root C = omegaFiniteCylinderHarmonicLift b root D :=
  omegaHaarFiniteLift_congr b root (omegaCylinderCodePot_congr (natCast_pos (TreeN.zero_lt_succ _)) C D h)

theorem omegaHaarFiniteLift_add (b : TreeN) (root : OmegaNode TreeN.zero)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteLift b root (p.add r) = fun v => omegaHaarFiniteLift b root p v + omegaHaarFiniteLift b root r v := by
  funext v
  let M := TreeN.maxN p.dep r.dep
  let N := TreeN.maxN (p.add r).dep M
  have hp : TreeN.PathLE p.dep N := TreeN.le_trans (TreeN.le_maxN_left p.dep r.dep) (TreeN.le_maxN_right (p.add r).dep M)
  have hr : TreeN.PathLE r.dep N := TreeN.le_trans (TreeN.le_maxN_right p.dep r.dep) (TreeN.le_maxN_right (p.add r).dep M)
  let L := (Tfull (TreeN.succ (TreeN.succ b)) N).verts
  let F := fun u => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b p u) v
  let G := fun u => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b r u) v
  unfold omegaHaarFiniteLift omegaAddConstant
  rw [omegaHaarCoefficientPotential_on b root v (p.add r) N (TreeN.le_maxN_left _ _),
    omegaHaarCoefficientPotential_on b root v p N hp, omegaHaarCoefficientPotential_on b root v r N hr]
  have he : sumL L (fun u => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b (p.add r) u) v) =
      sumL L F + sumL L G := by
    rw [← sumL_add L F G]
    apply sumL_congr
    intro u _
    rw [omegaHaarCodeAmplitude_add]
    exact omegaShiftedHaarMode_addAmplitude _ _ _ _ _
  change sumL L (fun u => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b (p.add r) u) v) + (p.fn [] + r.fn []) =
    (sumL L F + p.fn []) + (sumL L G + r.fn [])
  rw [he]
  exact add_add_add_comm _ _ _ _

theorem omegaHaarFiniteLift_polarized_energy (b : TreeN) (root : OmegaNode TreeN.zero)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p) (hr : OmegaHaarFiniteBalanced r)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun v => omegaHaarFiniteLift b root p v + omegaHaarFiniteLift b root r v)
      ((omegaHaarFiniteEnergyPair p p + omegaHaarFiniteEnergyPair p r) +
        (omegaHaarFiniteEnergyPair p r + omegaHaarFiniteEnergyPair r r)) := by
  have he := omegaHaarFiniteLift_energy_pair b root (p.add r) (omegaHaarFiniteBalanced_add p r hp hr) hq z label hl
  rw [omegaHaarFiniteLift_add b root p r,omegaHaarFiniteEnergyPair_add_left,
    omegaHaarFiniteEnergyPair_add_right p p r,omegaHaarFiniteEnergyPair_add_right r p r,
    omegaHaarFiniteEnergyPair_comm r p] at he
  exact he

end Rootless
end LocalStar
