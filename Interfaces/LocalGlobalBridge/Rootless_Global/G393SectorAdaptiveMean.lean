import Rootless_Global.G387SectorNestedDetailCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCylinderDatumMean {b : TreeN} :
    {w : Word (Child b)} → OmegaCylinderDatum b w → QStar
  | _, .atom _ a => a
  | _, .split _ children => inv (natCast b) * FinSum.sumC b (fun c => omegaCylinderDatumMean (children c))

theorem omegaSectorCylinder_uniform_child
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    (w : Word (Child (TreeN.succ (TreeN.succ b))))
    (c d : Child (TreeN.succ (TreeN.succ b))) :
    omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) =
      inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))) *
        omegaSectorLimitCylinderCharge b z label hl B (c :: w) := by
  let q := TreeN.succ (TreeN.succ b)
  let J := omegaSectorLimitCylinderCharge b z label hl B
  have hp := omegaSectorLimitCylinderCharge_projective b z label hl B (c :: w)
  have he : FinSum.sumC q (fun e => J (e :: c :: w)) =
      FinSum.sumC q (fun _ => J (d :: c :: w)) := by
    apply FinSum.sumC_congr
    intro e
    exact omegaSectorCylinderChildCharge_eq b z label hl B w c e d
  have hq : natCast (K := QStar) q ≠ 𝟘 := ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ _))
  rw [he, LocalStar.sumC_const] at hp
  have hh := congrArg (fun x : QStar => inv (natCast (K := QStar) q) * x) hp
  rw [← mul_assoc, LocalStar.inv_mul_self hq, one_mul] at hh
  exact hh

theorem omegaSectorCylinder_adaptiveMean
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    {w : Word (Child (TreeN.succ (TreeN.succ b)))}
    (T : OmegaCylinderDatum (TreeN.succ (TreeN.succ b)) w)
    (hn : w ≠ []) :
    omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) T =
      omegaSectorLimitCylinderCharge b z label hl B w * omegaCylinderDatumMean T := by
  induction T with
  | atom w a => rfl
  | split w children ih =>
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons c w =>
      change FinSum.sumC _ (fun d => omegaCylinderDatumPairing _ (children d)) =
        omegaSectorLimitCylinderCharge b z label hl B (c :: w) *
          (inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))) *
            FinSum.sumC _ (fun d => omegaCylinderDatumMean (children d)))
      have he : FinSum.sumC _ (fun d => omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) (children d)) =
          FinSum.sumC _ (fun d => omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) *
            omegaCylinderDatumMean (children d)) := by
        apply FinSum.sumC_congr
        intro d
        exact ih d (fun h => nomatch h)
      rw [he]
      have hf : (fun d => omegaSectorLimitCylinderCharge b z label hl B (d :: c :: w) *
          omegaCylinderDatumMean (children d)) = (fun d =>
          (inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b))) *
            omegaSectorLimitCylinderCharge b z label hl B (c :: w)) * omegaCylinderDatumMean (children d)) := by
        funext d
        rw [omegaSectorCylinder_uniform_child]
      rw [hf, FinSum.sumC_mul_left]
      rw [mul_comm (inv (natCast (K := QStar) (TreeN.succ (TreeN.succ b)))) _, mul_assoc]

theorem omegaSectorDtN_adaptiveCylinderPairing
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b) (c : Child (TreeN.succ (TreeN.succ b)))
    (T : OmegaCylinderDatum (TreeN.succ (TreeN.succ b)) [c]) :
    omegaCylinderDatumPairing (omegaSectorLimitCylinderCharge b z label hl B) T =
      -(omegaSectorDtNLimitOperator b B c) * omegaCylinderDatumMean T := by
  rw [omegaSectorCylinder_adaptiveMean b z label hl B T (fun h => nomatch h)]
  have h := omegaSectorDtNLimitOperator_firstCylinder b z label hl B c
  have hh := congrArg (fun x : QStar => -x) h
  rw [neg_neg] at hh
  rw [← hh]

end Rootless
end LocalStar
