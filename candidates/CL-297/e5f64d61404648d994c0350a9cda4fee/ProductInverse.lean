import ProductOrbit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ProductPacket CNNA.ProductCoin CNNA.ProductStep CNNA.ProductOrbit CNNA.ReflectedRouting
namespace CNNA.ProductInverse

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "I" => r173RotationInv
variable (p : N) (site : CNNA.SixArm.Site)

private theorem nf : false≠true := fun e => Bool.noConfusion e

def liftedUncoin (c : Cell) (u v : C) (L : Packet) : Packet :=
    liftedTurn (port c false false) (port c false true) (I v)
      (liftedTurn (port c true false) (port c true true) (I v)
        (liftedTurn (port c false false) (port c true false) (I u)
          (liftedTurn (port c false true) (port c true true) (I u) L)))

theorem uncoin_exact (c : Cell) (u v : C) (hu : G u) (hv : G v) (L : Packet) :
        emit p site (liftedUncoin c u v L)=uncoin p site c u v (emit p site L) := by
    unfold liftedUncoin uncoin
    rw [lifted_exact p site (second_ne c _ _ _ _ nf) _ (r173Rotation_inv_unit v hv),
        lifted_exact p site (second_ne c _ _ _ _ nf) _ (r173Rotation_inv_unit v hv),
        lifted_exact p site (first_ne c _ _ _ _ nf) _ (r173Rotation_inv_unit u hu),
        lifted_exact p site (first_ne c _ _ _ _ nf) _ (r173Rotation_inv_unit u hu)]

theorem redo_coin (c : Cell) (u v : C) (hu : G u) (hv : G v) (x : H p) :
        coin p site c u v (uncoin p site c u v x)=x := by
    unfold uncoin coin rowTurn colTurn
    rw [turn_reverse p site (second_ne c _ _ _ _ nf) v hv,
        turn_reverse p site (second_ne c _ _ _ _ nf) v hv,
        turn_reverse p site (first_ne c _ _ _ _ nf) u hu,
        turn_reverse p site (first_ne c _ _ _ _ nf) u hu]

def reverseLayer (u v : C) : List Cell → Packet → Packet
    | [],L => L
    | c::cs,L => reverseLayer u v cs (liftedUncoin c u v L)

def carrierReverse (u v : C) : List Cell → H p → H p
    | [],x => x
    | c::cs,x => carrierReverse u v cs (uncoin p site c u v x)

theorem reverse_exact (u v : C) (hu : G u) (hv : G v) (cs : List Cell) (L : Packet) :
        emit p site (reverseLayer u v cs L)=carrierReverse p site u v cs (emit p site L) := by
    induction cs generalizing L with
    | nil => rfl
    | cons c cs ih =>
        rw [reverseLayer,carrierReverse,ih,uncoin_exact p site c u v hu hv]

theorem reverse_carrier (u v : C) (hu : G u) (hv : G v) (cs : List Cell) (x : H p) :
        carrierReverse p site u v cs (carrierLayer p site u v cs x)=x := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [carrierReverse,carrierLayer,undo_coin p site c u v hu hv,ih]

theorem forward_carrier (u v : C) (hu : G u) (hv : G v) (cs : List Cell) (x : H p) :
        carrierLayer p site u v cs (carrierReverse p site u v cs x)=x := by
    induction cs generalizing x with
    | nil => rfl
    | cons c cs ih => rw [carrierReverse,carrierLayer,ih,redo_coin p site c u v hu hv]

def unstep (negative : Bool) (u v : C) (cs : List Cell) (L : Packet) : Packet :=
    reverseLayer u v cs (pulled negative L)

theorem inverse_step (negative : Bool) (u v : C) (hu : G u) (hv : G v) (cs : List Cell) (L : Packet) :
        emit p site (unstep negative u v cs (ProductStep.step negative u v cs L))=emit p site L := by
    rw [unstep,ProductStep.step,undo,reverse_exact p site u v hu hv,layer_exact p site u v hu hv,
        reverse_carrier p site u v hu hv]

theorem reverse_step (negative : Bool) (u v : C) (hu : G u) (hv : G v) (cs : List Cell) (L : Packet) :
        emit p site (ProductStep.step negative u v cs (unstep negative u v cs L))=emit p site L := by
    have he : emit p site (layer u v cs (reverseLayer u v cs (pulled negative L)))=emit p site (pulled negative L) := by
      rw [layer_exact p site u v hu hv,reverse_exact p site u v hu hv,forward_carrier p site u v hu hv]
    unfold ProductStep.step unstep
    have h := representation_independent p site negative _ _ he
    rwa [redo] at h

theorem full_step_reversible (negative : Bool) (u v : C) (hu : G u) (hv : G v) (L : Packet) :
        emit p site (unstep negative u v (cellsOf L) (fullStep negative u v L))=emit p site L :=
    inverse_step p site negative u v hu hv (cellsOf L) L

end CNNA.ProductInverse
