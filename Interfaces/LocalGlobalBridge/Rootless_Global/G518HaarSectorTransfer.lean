import Rootless_Global.G517PrimitiveTraceMap

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b d : TreeN) (root other : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
variable (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)

local notation "P" => omegaHaarFormNorm (TreeN.succ (TreeN.succ b)) hq hp
local notation "R" => omegaHaarFormNorm (TreeN.succ (TreeN.succ d)) hr hs
local notation "U" => omegaHaarRealLift b root hq hp z label hl

def omegaHaarSectorTransferMC (X : MC P) : MC R :=
  omegaPrimitiveTruncation_formMC d other hr hs hposr (U (cls X))
    (omegaHaarRealLift_truncationFromMC b root other hq hp z label hl X)

theorem omegaHaarSectorTransferMC_trace (X : MC P) :
    OmegaRealCylinderTraceOf hr other (U (cls X))
      (omegaHaarFormEmbed hr hs (cls (omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl X))) :=
  omegaPrimitiveTruncation_formMC_trace d other hr hs hposr (U (cls X))
    (omegaHaarRealLift_truncationFromMC b root other hq hp z label hl X)

theorem omegaHaarSectorTransferMC_balanced (X : MC P) (n : TreeN) :
    OmegaHaarFiniteBalanced ((omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl X).seq n) :=
  omegaPrimitiveTruncation_formMC_balanced d other hr hs hposr (U (cls X))
    (omegaHaarRealLift_truncationFromMC b root other hq hp z label hl X) n

theorem omegaHaarSectorTransferMC_resp (X Y : MC P) (h : MRel P X Y) :
    cls (omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl X) =
      cls (omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl Y) := by
  have he : U (cls X) = U (cls Y) := congrArg U ((cls_eq_iff X Y).mpr h)
  have ht := omegaHaarSectorTransferMC_trace b d root other hq hp hr hs hposr z label hl X
  rw [he] at ht
  apply omegaHaarFormEmbed_injective hr hs
  exact omegaRealCylinderTrace_unique hr other _ _ _ ht
    (omegaHaarSectorTransferMC_trace b d root other hq hp hr hs hposr z label hl Y)

def omegaHaarSectorTransfer : Comp P → Comp R :=
  Quotient.lift (fun X => cls (omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl X))
    (fun X Y h => omegaHaarSectorTransferMC_resp b d root other hq hp hr hs hposr z label hl X Y h)

theorem omegaHaarSectorTransfer_trace (x : Comp P) :
    OmegaRealCylinderTraceOf hr other (U x)
      (omegaHaarFormEmbed hr hs (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x)) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarSectorTransferMC_trace b d root other hq hp hr hs hposr z label hl X

theorem omegaHaarSectorTransfer_tracked (x : Comp P) :
    OmegaHaarTrackedFormDomain hr hs
      (omegaHaarFormEmbed hr hs (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x)) := by
  induction x using Quotient.ind with
  | _ X => exact ⟨omegaHaarSectorTransferMC b d root other hq hp hr hs hposr z label hl X,rfl,
                  omegaHaarSectorTransferMC_balanced b d root other hq hp hr hs hposr z label hl X⟩

theorem omegaHaarSectorTransfer_balanced (x : Comp P) :
    OmegaHaarTrackedBoundary (TreeN.succ (TreeN.succ d)) hr
      (omegaHaarFormEmbed hr hs (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x)) :=
  omegaHaarTrackedFormDomain_boundary hr hs _
    (omegaHaarSectorTransfer_tracked b d root other hq hp hr hs hposr z label hl x)

theorem omegaHaarSectorTransfer_projection_fixed (x : Comp P) :
    omegaHaarFormBalanceProjection hr hs (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) =
      omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x := by
  apply omegaHaarFormEmbed_injective hr hs
  exact (omegaHaarFormBalanceProjection_embed hr hs _).trans
    (omegaHaarBalanceProjection_fixed hr _ (omegaHaarSectorTransfer_balanced b d root other hq hp hr hs hposr z label hl x))

end

theorem omegaHaarSectorTransfer_self (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarSectorTransfer b b root root hq hp hq hp hpos z label hl x = omegaHaarFormBalanceProjection hq hp x := by
  apply omegaHaarFormEmbed_injective hq hp
  exact omegaRealCylinderTrace_unique hq root _ _ _
    (omegaHaarSectorTransfer_trace b b root root hq hp hq hp hpos z label hl x)
    (omegaHaarRealLift_trace_projected b root hq hp hpos z label hl x)

end Rootless
end LocalStar
