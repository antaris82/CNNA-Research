import ReflectedRouting

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ReflectedRouting
namespace CNNA.ProductPacket

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference

abbrev Entry := Port × F
abbrev Packet := List Entry
variable (p : N) (site : CNNA.SixArm.Site)

def atom (x : Entry) : H p := S p x.2 (basis p site x.1)

def emit : Packet → H p
    | [] => Z p
    | a::as => P p (atom p site a) (emit as)

def pushed (negative : Bool) (L : Packet) : Packet := L.map (transport negative)
def pulled (negative : Bool) (L : Packet) : Packet := L.map (untransport negative)

theorem atom_same (a : Port) (x y : F) :
        B p (atom p site (a,x)) (atom p site (a,y))=x*y := by
    unfold atom
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,basis_self,mul_one]

theorem atom_off (a b : Port) (x y : F) (h : a≠b) :
        B p (atom p site (a,x)) (atom p site (b,y))=𝟘 := by
    unfold atom
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,basis_off p site h,mul_zero,mul_zero]

theorem atom_transport (negative : Bool) (x y : Entry) :
        B p (atom p site (transport negative x)) (atom p site (transport negative y)) =
        B p (atom p site x) (atom p site y) := by
    rcases x with ⟨a,v⟩
    rcases y with ⟨b,w⟩
    by_cases e : a=b
    · subst b
      change B p (atom p site (route a,signed negative a v)) (atom p site (route a,signed negative a w))=_
      rw [atom_same,atom_same,signed_pair]
    · change B p (atom p site (route a,signed negative a v)) (atom p site (route b,signed negative b w))=_
      rw [atom_off p site _ _ _ _ (fun h => e (route_injective h)),atom_off p site _ _ _ _ e]

theorem atom_pushed (negative : Bool) (a : Entry) (L : Packet) :
        B p (atom p site (transport negative a)) (emit p site (pushed negative L)) =
        B p (atom p site a) (emit p site L) := by
    induction L with
    | nil =>
      change B p _ (Z p)=B p _ (Z p)
      rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    | cons b L ih =>
      change B p (atom p site (transport negative a)) (P p (atom p site (transport negative b)) (emit p site (pushed negative L))) = _
      rw [emit,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,atom_transport,ih]

theorem pushed_pair (negative : Bool) (L K : Packet) :
        B p (emit p site (pushed negative L)) (emit p site (pushed negative K)) =
        B p (emit p site L) (emit p site K) := by
    induction L with
    | nil =>
      change B p (Z p) _=B p (Z p) _
      rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
    | cons a L ih =>
      change B p (P p (atom p site (transport negative a)) (emit p site (pushed negative L))) (emit p site (pushed negative K)) = _
      rw [emit,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,atom_pushed,ih]

theorem pushed_energy (negative : Bool) (L : Packet) :
        omegaHaarCompletion_energy p (emit p site (pushed negative L)) =
        omegaHaarCompletion_energy p (emit p site L) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,pushed_pair]

theorem undo (negative : Bool) (L : Packet) : pulled negative (pushed negative L)=L := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      change untransport negative (transport negative a)::pulled negative (pushed negative L)=a::L
      rw [transport_inverse,ih]

theorem redo (negative : Bool) (L : Packet) : pushed negative (pulled negative L)=L := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      change transport negative (untransport negative a)::pushed negative (pulled negative L)=a::L
      rw [transport_reverse,ih]

theorem representation_independent (negative : Bool) (L K : Packet)
        (h : emit p site L=emit p site K) :
        emit p site (pushed negative L)=emit p site (pushed negative K) := by
    let x := emit p site (pushed negative L)
    let y := emit p site (pushed negative K)
    let e := D p x y
    have hz : B p e e=𝟘 := by
      unfold e x y
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,pushed_pair,pushed_pair,pushed_pair,pushed_pair,h]
      simp only [add_neg_cancel,neg_zero,add_zero]
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_pair_self_zero p e).mp hz).trans (omegaHaarCompletion_zero_pinned p).symm

def readPort (x : H p) (a : Port) : F := B p x (basis p site a)

theorem read_atom (a : Port) (x : Entry) :
        readPort p site (atom p site x) a = if x.1=a then x.2 else 𝟘 := by
    unfold readPort atom
    rw [omegaHaarCompletion_pair_scale_left]
    split
    · rename_i h
      rw [h,basis_self,mul_one]
    · rename_i h
      rw [basis_off p site h,mul_zero]

def coeff (a : Port) : Packet → F
    | [] => 𝟘
    | x::xs => (if x.1=a then x.2 else 𝟘)+coeff a xs

theorem read_emit (a : Port) (L : Packet) : readPort p site (emit p site L) a=coeff a L := by
    induction L with
    | nil => exact omegaHaarCompletion_pair_zero_left _ _
    | cons x L ih =>
      unfold emit readPort
      rw [omegaHaarCompletion_pair_add_left,← readPort,← readPort,read_atom,ih]
      rfl

theorem coeff_push (negative : Bool) (a : Port) (L : Packet) :
        coeff (route a) (pushed negative L)=signed negative a (coeff a L) := by
    induction L with
    | nil =>
      change (𝟘 : F)=signed negative a 𝟘
      unfold signed
      split
      · exact neg_zero.symm
      · rfl
    | cons x L ih =>
      rcases x with ⟨b,v⟩
      change (if route b=route a then signed negative b v else 𝟘)+coeff (route a) (pushed negative L)=signed negative a ((if b=a then v else 𝟘)+coeff a L)
      by_cases h : b=a
      · subst b
        rw [ite_eq_left rfl,ite_eq_left rfl,ih]
        unfold signed
        split
        · rw [neg_add]
        · rfl
      · rw [ite_eq_right h,ite_eq_right (fun e => h (route_injective e)),zero_add,zero_add,ih]

theorem exact_carrier_routing (negative : Bool) (a : Port) (L : Packet) :
        readPort p site (emit p site (pushed negative L)) (route a) =
        signed negative a (readPort p site (emit p site L) a) := by
    rw [read_emit,read_emit,coeff_push]

end CNNA.ProductPacket
