import Rootless_Global.G359ProjectiveCylinderPairing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSectorCylinderChildCharge_eq
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    (w : Word (Child (TreeN.succ (TreeN.succ b))))
    (c d e : Child (TreeN.succ (TreeN.succ b))) :
    omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) =
      omegaSectorLimitCylinderCharge b z label hl B (e :: c :: w) := by
  change omegaBalancedCylinderCurrent (TreeN.succ b) z label hl
      (omegaFiniteSectorAmplitudeExtend b B) (c :: w) d =
    omegaBalancedCylinderCurrent (TreeN.succ b) z label hl
      (omegaFiniteSectorAmplitudeExtend b B) (c :: w) e
  rw [omegaBalancedCylinderCurrent_exact, omegaBalancedCylinderCurrent_exact]
  rfl

theorem omegaSectorCylinder_nestedDetail_zero
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    (w : Word (Child (TreeN.succ (TreeN.succ b))))
    (c : Child (TreeN.succ (TreeN.succ b)))
    (a : Child (TreeN.succ (TreeN.succ b)) → QStar)
    (ha : FinSum.sumC (TreeN.succ (TreeN.succ b)) a = 𝟘) :
    FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun d => omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) * a d) = 𝟘 := by
  let d₀ : Child (TreeN.succ (TreeN.succ b)) :=
    Child.first (TreeN.zero_lt_succ _)
  have he : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun d => omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) * a d) =
      FinSum.sumC (TreeN.succ (TreeN.succ b))
        (fun d => omegaSectorLimitCylinderCharge b z label hl B (d₀ :: c :: w) * a d) := by
    apply FinSum.sumC_congr
    intro d
    rw [omegaSectorCylinderChildCharge_eq b z label hl B w c d d₀]
  rw [he, FinSum.sumC_mul_left, ha, mul_zero]

theorem omegaSectorCylinder_nestedDetail_refinement_zero
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    (w : Word (Child (TreeN.succ (TreeN.succ b))))
    (c : Child (TreeN.succ (TreeN.succ b)))
    (a : Child (TreeN.succ (TreeN.succ b)) → QStar)
    (ha : FinSum.sumC (TreeN.succ (TreeN.succ b)) a = 𝟘)
    (S : OmegaCylinderDatum (TreeN.succ (TreeN.succ b)) (c :: w))
    (h : OmegaCylinderDatumRefines
      (OmegaCylinderDatum.split (c :: w) (fun d => OmegaCylinderDatum.atom (d :: c :: w) (a d))) S) :
    omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) S = 𝟘 := by
  rw [← omegaSectorCylinder_pairing_refinement b z label hl B h]
  exact omegaSectorCylinder_nestedDetail_zero b z label hl B w c a ha

end Rootless
end LocalStar
