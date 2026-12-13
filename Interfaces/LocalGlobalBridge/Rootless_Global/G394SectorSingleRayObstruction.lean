import Rootless_Global.G388CylinderSectorMask
import Rootless_Global.G269SectorTailBound

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaSectorWeight_noteDecay (b n : TreeN) :
    omegaSectorCylinderWeight (TreeN.succ (TreeN.succ b)) n =
      omegaNoteDecay (TreeN.succ b) n := by
  induction n with
  | nil =>
    change inv (𝟙 : QStar) = 𝟙
    rw [inv_one]
  | cons c n ih =>
    cases c
    change inv (omegaNoteArity (TreeN.succ b) *
        omegaWordLevelCount (TreeN.succ (TreeN.succ b)) n) =
      inv (omegaNoteArity (TreeN.succ b)) * omegaNoteDecay (TreeN.succ b) n
    rw [inv_mul_distrib (ne_zero_of_pos (omegaNoteArity_positive (TreeN.succ b)))
      (ne_zero_of_pos (omegaCylinderLevelCount_pos (TreeN.succ (TreeN.succ b)) n
        (omegaNoteArity_positive (TreeN.succ b))))]
    change inv (omegaNoteArity (TreeN.succ b)) *
      omegaSectorCylinderWeight (TreeN.succ (TreeN.succ b)) n = _
    rw [ih]

theorem omegaBranchingSingleSector_norm (b : TreeN)
    (j : Child (TreeN.succ (TreeN.succ b))) (n : TreeN) :
    omegaCylinderPair (TreeN.succ (TreeN.succ b)) n
      (omegaCylinderSectorMask (FinSum.delta j 𝟙))
      (omegaCylinderSectorMask (FinSum.delta j 𝟙)) ≤ eps (K := QStar) n := by
  rw [omegaCylinderSectorMask_norm (FinSum.delta j 𝟙) (omegaCylinderDelta_idempotent j),
    FinSum.sumC_delta, omegaCylinderSectorMaskMass_one, mul_one, omegaSectorWeight_noteDecay]
  exact omegaNoteBranching_decay_le_eps b n

theorem omegaBranchingSingleSector_restriction_obstruction (b : TreeN)
    (j : Child (TreeN.succ (TreeN.succ b))) (δ : QStar) (hδ : (𝟘 : QStar) < δ) :
    ∃ n : TreeN,
      omegaCylinderPair (TreeN.succ (TreeN.succ b)) n
        (omegaCylinderSectorMask (FinSum.delta j 𝟙))
        (omegaCylinderSectorMask (FinSum.delta j 𝟙)) < δ ∧
      omegaCylinderPair TreeN.one n
        (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w))
        (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w)) = 𝟙 := by
  obtain ⟨n, hn⟩ := exists_eps_lt hδ
  refine ⟨n, lt_of_le_of_lt (omegaBranchingSingleSector_norm b j n) hn, ?_⟩
  apply omegaCylinderSectorMask_restricted_norm
  · rw [natCast_one]; exact zero_lt_one
  · intro c
    exact FinSum.delta_self j 𝟙

end Rootless
end LocalStar
