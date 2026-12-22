import ProductPorts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.TreeCellCoordinates CNNA.ProductPorts
namespace CNNA.ReflectedRouting

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar

def route : Port → Port
    | ⟨⟨b,c,n⟩,false,false⟩ => ⟨⟨b,c+𝟙,n⟩,false,false⟩
    | ⟨⟨b,c,n⟩,true,true⟩ => ⟨⟨b,c+ -𝟙,n⟩,true,true⟩
    | ⟨⟨b,c,n⟩,true,false⟩ => ⟨⟨b,c,s n⟩,true,false⟩
    | ⟨⟨b,c,[]⟩,false,true⟩ => ⟨⟨b,c,o⟩,true,false⟩
    | ⟨⟨b,c,_::n⟩,false,true⟩ => ⟨⟨b,c,n⟩,false,true⟩

def back : Port → Port
    | ⟨⟨b,c,n⟩,false,false⟩ => ⟨⟨b,c+ -𝟙,n⟩,false,false⟩
    | ⟨⟨b,c,n⟩,true,true⟩ => ⟨⟨b,c+𝟙,n⟩,true,true⟩
    | ⟨⟨b,c,n⟩,false,true⟩ => ⟨⟨b,c,s n⟩,false,true⟩
    | ⟨⟨b,c,[]⟩,true,false⟩ => ⟨⟨b,c,o⟩,false,true⟩
    | ⟨⟨b,c,_::n⟩,true,false⟩ => ⟨⟨b,c,n⟩,true,false⟩

theorem back_route (a : Port) : back (route a)=a := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v
    · change Port.mk ⟨b,(c+𝟙)+ -𝟙,n⟩ false false=_
      rw [next_prev]
    · cases n with
      | nil => rfl
      | cons a n => cases a; rfl
    · rfl
    · change Port.mk ⟨b,(c+ -𝟙)+𝟙,n⟩ true true=_
      rw [prev_next]

theorem route_back (a : Port) : route (back a)=a := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v
    · change Port.mk ⟨b,(c+ -𝟙)+𝟙,n⟩ false false=_
      rw [prev_next]
    · rfl
    · cases n with
      | nil => rfl
      | cons a n => cases a; rfl
    · change Port.mk ⟨b,(c+𝟙)+ -𝟙,n⟩ true true=_
      rw [next_prev]

theorem route_injective {a b : Port} (h : route a=route b) : a=b := by
    have e := congrArg back h
    rwa [back_route,back_route] at e

theorem route_parity (a : Port) : (route a).cell.parity=a.cell.parity := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v <;> cases n <;> rfl

def hit : Port → Bool
    | ⟨⟨_,_,[]⟩,false,true⟩ => true
    | _ => false

def exitHit : Port → Bool
    | ⟨⟨_,_,[]⟩,true,false⟩ => true
    | _ => false

theorem hit_iff_exit (a : Port) : exitHit (route a)=hit a := by
    rcases a with ⟨⟨b,c,n⟩,u,v⟩
    cases u <;> cases v <;> cases n <;> try rfl
    case false.true.cons a n => cases n <;> rfl

theorem contact_exact (b : Bool) (c : TreeZ) :
        route ⟨⟨b,c,o⟩,false,true⟩=⟨⟨b,c,o⟩,true,false⟩ := rfl

theorem contact_only (b : Bool) (c : TreeZ) :
        back ⟨⟨b,c,o⟩,true,false⟩=⟨⟨b,c,o⟩,false,true⟩ := rfl

def signed (negative : Bool) (a : Port) (x : F) : F :=
    if negative && hit a then -x else x

theorem signed_twice (negative : Bool) (a : Port) (x : F) :
        signed negative a (signed negative a x)=x := by
    unfold signed
    split
    · rw [neg_neg]
    · rfl

theorem signed_pair (negative : Bool) (a : Port) (x y : F) :
        signed negative a x * signed negative a y=x*y := by
    unfold signed
    split
    · rw [neg_mul_neg]
    · rfl

def transport (negative : Bool) (x : Port × F) : Port × F :=
    (route x.1,signed negative x.1 x.2)

def untransport (negative : Bool) (x : Port × F) : Port × F :=
    (back x.1,signed negative (back x.1) x.2)

theorem transport_inverse (negative : Bool) (x : Port × F) :
        untransport negative (transport negative x)=x := by
    rcases x with ⟨a,v⟩
    unfold untransport transport
    simp only [back_route,signed_twice]

theorem transport_reverse (negative : Bool) (x : Port × F) :
        transport negative (untransport negative x)=x := by
    rcases x with ⟨a,v⟩
    unfold untransport transport
    simp only [route_back,signed_twice]

end CNNA.ReflectedRouting
