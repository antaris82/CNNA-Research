import Unit15TRotateStripe
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Transport
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)
local notation "M" => r169Frame

variable {p}

theorem cascade_iso {n : TreeN} {f i r j : Bank p n → Bank p n}
    (hf : Iso p n f i) (hr : Iso p n r j) : Iso p n (f ∘ r) (j ∘ i) := by
    refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
    · exact (congrArg j (hf.back (r x))).trans (hr.back x)
    · exact (congrArg f (hr.forth (i x))).trans (hf.forth x)
    · exact (congrArg f (hr.sum x y)).trans (hf.sum (r x) (r y))
    · exact (congrArg f (hr.scalar q x)).trans (hf.scalar q (r x))
    · exact (hf.inner (r x) (r y)).trans (hr.inner x y)

variable (p)
def both (n : TreeN) (f : Bank p n → Bank p n) (x : Bank p (s n)) : Bank p (s n) :=
    (f x.1,f x.2)

theorem both_iso {n : TreeN} {f i : Bank p n → Bank p n} (h : Iso p n f i) :
    Iso p (s n) (both p n f) (both p n i) := by
    refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
    · exact Prod.ext (h.back x.1) (h.back x.2)
    · exact Prod.ext (h.forth x.1) (h.forth x.2)
    · exact Prod.ext (h.sum x.1 y.1) (h.sum x.2 y.2)
    · exact Prod.ext (h.scalar q x.1) (h.scalar q x.2)
    · have e := congr (congrArg join (h.inner x.1 y.1)) (h.inner x.2 y.2)
      exact e

def cross (c t : F) (n : TreeN) (x : Bank p (s n)) : Bank p (s n) :=
    (stripe p c t n x.1 x.2,stripe p c (-t) n x.2 x.1)

theorem cross_back (c t : F) (h : c*c+t*t=𝟙) (n : TreeN) (x : Bank p (s n)) :
    cross p c (-t) n (cross p c t n x) = x := by
    have e := stripe_undo p c (-t) (reverse_angle c t h) n x.2 x.1
    rw [neg_neg] at e
    unfold cross
    rw [neg_neg]
    exact Prod.ext (stripe_undo p c t h n x.1 x.2) e

theorem cross_iso (c t : F) (h : c*c+t*t=𝟙) (n : TreeN) :
    Iso p (s n) (cross p c t n) (cross p c (-t) n) := by
    refine ⟨cross_back p c t h n,fun x => ?_,fun x y => ?_,fun q x => ?_,fun x y => ?_⟩
    · have e := cross_back p c (-t) (reverse_angle c t h) n x
      rwa [neg_neg] at e
    · exact Prod.ext (stripe_sum p c t n x.1 y.1 x.2 y.2) (stripe_sum p c (-t) n x.2 y.2 x.1 y.1)
    · exact Prod.ext (stripe_scale p c t n q x.1 x.2) (stripe_scale p c (-t) n q x.2 x.1)
    · exact stripe_pair p c t h n x.1 x.2 y.1 y.2

end CNNA.PaperEUnit.Transport
