import Unit16AGate
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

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
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

abbrev State (p : N) := V p × Bank p u

def re (x : State p) : Ports p := ⟨x.1.1,x.2.1.1,x.2.2.1⟩
def im (x : State p) : Ports p := ⟨x.1.2,x.2.1.2,x.2.2.2⟩
def pack (x y : Ports p) : State p := ((x.src,y.src),(x.l,y.l),(x.r,y.r))

def transfer (x : State p) := pack (swap r g (re x)) (swap r g (im x))

def scalar (q : C) (x : State p) : State p :=
  (externalScalar p q x.1,scale p q u x.2)

def sums (x y : State p) : State p :=
  (plus p x.1 y.1,addBank p u x.2 y.2)

def herm (x y : State p) :=
  join (externalHermitian p x.1 y.1) (r179ComplexScale J (form p u x.2 y.2))

private theorem sum_parts (a b c d e f : F) :
    a + c + J*((b+d)+(e+f)) = (a + J*(b+e)) + (c + J*(d+f)) := by
  rw [add_add_add_comm b d,left_distrib,add_add_add_comm]

private theorem diff_parts (a b c d e f : F) :
    a + -c + J*((b+ -d)+(e+ -f)) = (a + J*(b+e)) + -(c + J*(d+f)) := by
  rw [add_add_add_comm b (-d),← neg_add,left_distrib,mul_neg,add_add_add_comm,neg_add]

theorem herm_parts (x y : State p) :
    herm x y = (pair (re x) (re y) + pair (im x) (im y),
      pair (re x) (im y) + -pair (im x) (re y)) := by
  have hf (w z : Bank p u) : form p u w z =
      join (externalHermitian p w.1 z.1) (externalHermitian p w.2 z.2) := rfl
  rw [herm,hf,externalHermitian_coordinates,externalHermitian_coordinates p x.2.1 y.2.1,
    externalHermitian_coordinates p x.2.2 y.2.2]
  dsimp only [r179ComplexScale,join,re,im,pair]
  apply Prod.ext
  · exact sum_parts _ _ _ _ _ _
  · exact diff_parts _ _ _ _ _ _

structure Unitary (U V' : State p → State p) : Prop where
  back : ∀ x, V' (U x) = x
  forth : ∀ x, U (V' x) = x
  sum : ∀ x y, U (sums x y) = sums (U x) (U y)
  scalarLaw : ∀ q x, U (scalar q x) = scalar q (U x)
  inner : ∀ x y, herm (U x) (U y) = herm x y

theorem twice (x : State p) : transfer r g (transfer r g x) = x := by
  change pack (swap r g (swap r g (re x))) (swap r g (swap r g (im x))) = x
  rw [inverse,inverse]
  rfl

theorem unitary : Unitary (transfer r g) (transfer r g) := by
  refine ⟨twice r g,twice r g,?_,?_,?_⟩
  · intro x y
    change pack (swap r g (plusR (re x) (re y))) (swap r g (plusR (im x) (im y))) = _
    rw [additive,additive]
    rfl
  · intro q x
    change pack
      (swap r g (plusR (scaleR (re x) q.1) (scaleR (im x) (-q.2))))
      (swap r g (plusR (scaleR (re x) q.2) (scaleR (im x) q.1))) = _
    rw [additive,additive,homogeneous,homogeneous,homogeneous,homogeneous]
    rfl
  · intro x y
    have hr (z : State p) : re (transfer r g z) = swap r g (re z) := rfl
    have hi (z : State p) : im (transfer r g z) = swap r g (im z) := rfl
    simp only [herm_parts,hr,hi,isometry]

end CNNA.PaperEUnit.Arrival
