import Rootless_Global.G450HarmonicLiftCoherence
import Rootless_Global.G350SectorDtNLimitOperator

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarBlock_energyPair_sectorCurrent (b : TreeN)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b))))
    (A : OmegaFiniteSectorAmplitude b) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c) = 𝟘) :
    omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq
      (omegaHaarBlockCode u (omegaFiniteSectorAmplitudeExtend b A))) p =
      FinSum.sumC (TreeN.succ (TreeN.succ b))
        (fun c => A c * omegaSectorDtNLimitOperator b (fun d => p.fn (d::u)) c) := by
  have ha : ∀ c : Child (TreeN.succ (TreeN.succ b)), omegaFiniteSectorAmplitudeExtend b A c.idx = A c :=
    fun c => congrFun (omegaFiniteSectorAmplitudeTable_extend b A) c
  have hb : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => omegaFiniteSectorAmplitudeExtend b A c.idx) = 𝟘 :=
    (FinSum.sumC_congr ha).trans hA
  rw [omegaHaarFiniteEnergyPair_block_test hq u (omegaFiniteSectorAmplitudeExtend b A) hb p,
    omegaHaarWeightedPair_block_test hq u (omegaFiniteSectorAmplitudeExtend b A) hb p,
    ← mul_assoc, omegaHaarEnergyRate_weight _ _ hq]
  change omegaSectorDtNLimitCoefficient b * FinSum.sumC (TreeN.succ (TreeN.succ b))
    (fun c => omegaFiniteSectorAmplitudeExtend b A c.idx * p.fn (c::u)) = _
  rw [← FinSum.sumC_mul_left]
  apply FinSum.sumC_congr
  intro c
  rw [ha c]
  change omegaSectorDtNLimitCoefficient b * (A c * p.fn (c::u)) =
    A c * (omegaSectorDtNLimitCoefficient b * p.fn (c::u))
  exact mul_left_comm _ _ _

theorem omegaHaarBlock_energyPair_sectorDtN_converges (b : TreeN)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (u : Word (Child (TreeN.succ (TreeN.succ b))))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (anchor : OmegaNode TreeN.zero)
    (A : OmegaFiniteSectorAmplitude b) (p : FinPot (TreeN.succ (TreeN.succ b)))
    (hA : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c) = 𝟘) :
    TreeR.ConvergesTo
      (fun n => omegaFiniteSectorDtNForm b z label hl anchor n A (fun c => p.fn (c::u)))
      (TreeR.ofQ (omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq
        (omegaHaarBlockCode u (omegaFiniteSectorAmplitudeExtend b A))) p)) := by
  rw [omegaHaarBlock_energyPair_sectorCurrent b hq u A p hA]
  exact omegaSectorDtNForms_operator_converges b z label hl anchor A (fun c => p.fn (c::u))

end Rootless
end LocalStar
