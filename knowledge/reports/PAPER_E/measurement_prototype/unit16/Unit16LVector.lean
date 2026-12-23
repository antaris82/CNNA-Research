import Unit16LSplit
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Tag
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

def paired (v w : V p) : V p := (mix p g v.1 w.1,mix p g v.2 w.2)
theorem twiceV (x y : V p) : paired p g (paired p g x y) (paired p g y x) = x :=
  Prod.ext (twice p g x.1 y.1) (twice p g x.2 y.2)

theorem sumV (x y z w : V p) :
    paired p g (plus p x y) (plus p z w) = plus p (paired p g x z) (paired p g y w) := by
  simp only [paired,plus,mix_sum]

theorem scaleV (q : C) (x y : V p) :
    paired p g (externalScalar p q x) (externalScalar p q y) = externalScalar p q (paired p g x y) := by
  simp only [paired,externalScalar,r169Frame,mix_sum,mix_scale]

theorem pairV (x y z w : V p) :
    join (externalHermitian p (paired p g x y) (paired p g z w))
       (externalHermitian p (paired p g y x) (paired p g w z)) =
    join (externalHermitian p x z) (externalHermitian p y w) := by
  simp only [join,externalHermitian_coordinates,paired]
  apply Prod.ext
  · dsimp only
    rw [add_add_add_comm,mix_pair,mix_pair,add_add_add_comm]
  · dsimp only
    rw [add_add_add_comm,← neg_add,mix_pair,mix_pair,neg_add,add_add_add_comm]

def side (x y : Bank p u) : Bank p u := (paired p g x.1 y.1,paired p g x.2 y.2)

theorem twiceB (x y : Bank p u) : side p g (side p g x y) (side p g y x) = x :=
  Prod.ext (twiceV p g x.1 y.1) (twiceV p g x.2 y.2)

theorem sumB (x y z w : Bank p u) :
    side p g (addBank p u x y) (addBank p u z w) =
    addBank p u (side p g x z) (side p g y w) :=
  Prod.ext (sumV p g x.1 y.1 z.1 w.1) (sumV p g x.2 y.2 z.2 w.2)

theorem scaleB (q : C) (x y : Bank p u) :
    side p g (scale p q u x) (scale p q u y) = scale p q u (side p g x y) :=
  Prod.ext (scaleV p g q x.1 y.1) (scaleV p g q x.2 y.2)

theorem four (a b c d : C) : join (join a b) (join c d) = join (join a c) (join b d) :=
  Prod.ext (add_add_add_comm a.1 b.1 c.1 d.1) (add_add_add_comm a.2 b.2 c.2 d.2)

theorem pairB (x y z w : Bank p u) :
    join (form p u (side p g x y) (side p g z w)) (form p u (side p g y x) (side p g w z)) =
    join (form p u x z) (form p u y w) := by
  have he (v v' : Bank p u) :
      form p u v v' = join (externalHermitian p v.1 v'.1) (externalHermitian p v.2 v'.2) := rfl
  rw [he,he,he,he,four]
  exact (congr (congrArg join (pairV p g x.1 y.1 z.1 w.1)) (pairV p g x.2 y.2 z.2 w.2)).trans (four _ _ _ _)

end CNNA.PaperEUnit.Tag
