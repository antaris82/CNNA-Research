import Rootless_Global.G308CylinderRefinement
import Rootless_Global.G355ProjectiveDtNCylinderCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

inductive OmegaCylinderDatum (b : TreeN) : Word (Child b) → Type where
  | atom (w : Word (Child b)) (a : QStar) : OmegaCylinderDatum b w
  | split (w : Word (Child b))
      (children : ∀ c : Child b, OmegaCylinderDatum b (c :: w)) : OmegaCylinderDatum b w

def omegaCylinderDatumPairing {b : TreeN} (J : Word (Child b) → QStar) :
    {w : Word (Child b)} → OmegaCylinderDatum b w → QStar
  | _, .atom w a => J w * a
  | _, .split _ children => FinSum.sumC b (fun c => omegaCylinderDatumPairing J (children c))

inductive OmegaCylinderDatumRefines {b : TreeN} :
    {w : Word (Child b)} → OmegaCylinderDatum b w → OmegaCylinderDatum b w → Prop where
  | refl {w} (T : OmegaCylinderDatum b w) : OmegaCylinderDatumRefines T T
  | uniform (w : Word (Child b)) (a : QStar) :
      OmegaCylinderDatumRefines (OmegaCylinderDatum.atom w a)
        (OmegaCylinderDatum.split w (fun c => OmegaCylinderDatum.atom (c :: w) a))
  | split (w : Word (Child b))
      (T S : ∀ c : Child b, OmegaCylinderDatum b (c :: w)) :
      (∀ c, OmegaCylinderDatumRefines (T c) (S c)) →
        OmegaCylinderDatumRefines (OmegaCylinderDatum.split w T) (OmegaCylinderDatum.split w S)
  | trans {w} {T S R : OmegaCylinderDatum b w} :
      OmegaCylinderDatumRefines T S → OmegaCylinderDatumRefines S R →
        OmegaCylinderDatumRefines T R

theorem omegaProjectiveCylinder_pairing_uniform
    (b : TreeN) (J : Word (Child b) → QStar)
    (hJ : OmegaProjectiveCylinderCurrent b J) (w : Word (Child b)) (a : QStar) :
    J w * a = FinSum.sumC b (fun c => J (c :: w) * a) := by
  calc
    J w * a = a * J w := mul_comm _ _
    _ = a * FinSum.sumC b (fun c => J (c :: w)) := by rw [hJ w]
    _ = FinSum.sumC b (fun c => a * J (c :: w)) :=
      (FinSum.sumC_mul_left b a (fun c => J (c :: w))).symm
    _ = FinSum.sumC b (fun c => J (c :: w) * a) := by
      apply FinSum.sumC_congr
      intro c
      exact mul_comm _ _

theorem omegaProjectiveCylinder_pairing_refinement
    (b : TreeN) (J : Word (Child b) → QStar)
    (hJ : OmegaProjectiveCylinderCurrent b J)
    {w : Word (Child b)} {T S : OmegaCylinderDatum b w}
    (h : OmegaCylinderDatumRefines T S) :
    omegaCylinderDatumPairing J T = omegaCylinderDatumPairing J S := by
  induction h with
  | refl T => rfl
  | uniform w a => exact omegaProjectiveCylinder_pairing_uniform b J hJ w a
  | split w T S h ih =>
      change FinSum.sumC b (fun c => omegaCylinderDatumPairing J (T c)) =
        FinSum.sumC b (fun c => omegaCylinderDatumPairing J (S c))
      apply FinSum.sumC_congr
      intro c
      exact ih c
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem omegaSectorCylinder_pairing_refinement
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    {w : Word (Child (TreeN.succ (TreeN.succ b)))}
    {T S : OmegaCylinderDatum (TreeN.succ (TreeN.succ b)) w}
    (h : OmegaCylinderDatumRefines T S) :
    omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) T =
      omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) S :=
  omegaProjectiveCylinder_pairing_refinement _ _
    (omegaSectorLimitCylinderCharge_projective b z label hl B) h

end Rootless
end LocalStar
