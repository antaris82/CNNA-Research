import ProductCoin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ProductPacket CNNA.ProductCoin CNNA.ReflectedRouting
namespace CNNA.ProductStep

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "C" => r173RotationCoord

variable (p : N) (site : CNNA.SixArm.Site)

theorem emit_append (L K : Packet) :
        emit p site (L++K)=P p (emit p site L) (emit p site K) := by
    induction L with
    | nil =>
      change emit p site K=P p (Z p) (emit p site K)
      rw [omegaHaarCompletion_zero_add]
    | cons a L ih =>
      change P p (atom p site a) (emit p site (L++K))=P p (P p (atom p site a) (emit p site L)) (emit p site K)
      rw [ih,omegaHaarCompletion_add_assoc]

theorem turn_zero (a b : Port) (q : C) : turn p site a b q (Z p)=Z p :=
    r174AmbientRotation_fixed_of_orthogonal p _ _ _ q
      (omegaHaarCompletion_pair_zero_left _ _) (omegaHaarCompletion_pair_zero_left _ _)

theorem turn_reverse {a b : Port} (h : a≠b) (q : C) (hq : G q) (x : H p) :
        turn p site a b q (turn p site a b (I q) x)=x := by
    unfold turn
    rw [r174AmbientRotation_comp p _ _ x (frame p site h),r173Rotation_mul_inv q hq,r174AmbientRotation_one]

theorem turn_add {a b : Port} (h : a≠b) (q : C) (hq : G q) (x y : H p) :
        turn p site a b q (P p x y)=P p (turn p site a b q x) (turn p site a b q y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    let w := turn p site a b (I q) z
    have he : turn p site a b q w=z := turn_reverse p site h q hq z
    calc
      B p z (turn p site a b q (P p x y)) = B p (turn p site a b q w) (turn p site a b q (P p x y)) := by rw [he]
      _ = B p w (P p x y) := turn_pair p site h q hq w _
      _ = B p w x+B p w y := omegaHaarCompletion_pair_add_right _ _ _ _
      _ = B p (turn p site a b q w) (turn p site a b q x)+B p (turn p site a b q w) (turn p site a b q y) := by rw [turn_pair p site h q hq,turn_pair p site h q hq]
      _ = B p z (P p (turn p site a b q x) (turn p site a b q y)) := by rw [he,omegaHaarCompletion_pair_add_right]

def spread (a b : Port) (q : C) (x : Entry) : Packet :=
    if x.1=a then
      let v := M q (x.2,𝟘)
      [(a,v.1),(b,v.2)]
    else if x.1=b then
      let v := M q (𝟘,x.2)
      [(a,v.1),(b,v.2)]
    else [x]

theorem emit_pair (a b : Port) (v : C) :
        emit p site [(a,v.1),(b,v.2)]=r169Frame p (basis p site a) (basis p site b) v.1 v.2 := by
    change P p (atom p site (a,v.1)) (P p (atom p site (b,v.2)) (Z p))=_
    rw [omegaHaarCompletion_add_zero]
    rfl

theorem spread_exact {a b : Port} (h : a≠b) (q : C) (x : Entry) :
        turn p site a b q (atom p site x)=emit p site (spread a b q x) := by
    rcases x with ⟨k,v⟩
    by_cases ha : k=a
    · subst k
      have he : atom p site (a,v)=r169Frame p (basis p site a) (basis p site b) v 𝟘 := by
        unfold atom r169Frame
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
      rw [spread,ite_eq_left rfl,emit_pair,he,turn,r174AmbientRotation_onFrame p _ _ (frame p site h),
          r173RotationAction_coordinates p _ _ q (frame p site h)]
      rfl
    · by_cases hb : k=b
      · subst k
        have he : atom p site (b,v)=r169Frame p (basis p site a) (basis p site b) 𝟘 v := by
          unfold atom r169Frame
          rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
        rw [spread,ite_eq_right ha,ite_eq_left rfl,emit_pair,he,turn,r174AmbientRotation_onFrame p _ _ (frame p site h),
            r173RotationAction_coordinates p _ _ q (frame p site h)]
        rfl
      · rw [spread,ite_eq_right ha,ite_eq_right hb]
        change turn p site a b q (atom p site (k,v))=P p (atom p site (k,v)) (Z p)
        rw [omegaHaarCompletion_add_zero]
        apply r174AmbientRotation_fixed_of_orthogonal
        · unfold atom
          rw [omegaHaarCompletion_pair_scale_left,basis_off p site ha,mul_zero]
        · unfold atom
          rw [omegaHaarCompletion_pair_scale_left,basis_off p site hb,mul_zero]

def liftedTurn (a b : Port) (q : C) (L : Packet) : Packet :=
    L.flatMap (spread a b q)

theorem lifted_exact {a b : Port} (h : a≠b) (q : C) (hq : G q) (L : Packet) :
        emit p site (liftedTurn a b q L)=turn p site a b q (emit p site L) := by
    induction L with
    | nil =>
      change Z p=turn p site a b q (Z p)
      rw [turn_zero]
    | cons k L ih =>
      change emit p site (spread a b q k ++ liftedTurn a b q L)=turn p site a b q (P p (atom p site k) (emit p site L))
      rw [emit_append,ih,← spread_exact p site h,turn_add p site h q hq]

def liftedCoin (c : Cell) (u v : C) (L : Packet) : Packet :=
    liftedTurn (port c false true) (port c true true) u
      (liftedTurn (port c false false) (port c true false) u
        (liftedTurn (port c true false) (port c true true) v
          (liftedTurn (port c false false) (port c false true) v L)))

private theorem nf : false≠true := fun e => Bool.noConfusion e

theorem coin_exact (c : Cell) (u v : C) (hu : G u) (hv : G v) (L : Packet) :
        emit p site (liftedCoin c u v L)=coin p site c u v (emit p site L) := by
    unfold liftedCoin coin rowTurn colTurn
    rw [lifted_exact p site (first_ne c _ _ _ _ nf) u hu,
        lifted_exact p site (first_ne c _ _ _ _ nf) u hu,
        lifted_exact p site (second_ne c _ _ _ _ nf) v hv,
        lifted_exact p site (second_ne c _ _ _ _ nf) v hv]

def layer (u v : C) : List Cell → Packet → Packet
    | [], L => L
    | c::cs,L => liftedCoin c u v (layer u v cs L)

def carrierLayer (u v : C) : List Cell → H p → H p
    | [], x => x
    | c::cs,x => coin p site c u v (carrierLayer u v cs x)

theorem layer_exact (u v : C) (hu : G u) (hv : G v) (cells : List Cell) (L : Packet) :
        emit p site (layer u v cells L)=carrierLayer p site u v cells (emit p site L) := by
    induction cells with
    | nil => rfl
    | cons c cs ih => rw [layer,carrierLayer,coin_exact p site c u v hu hv,ih]

theorem carrier_layer_pair (u v : C) (hu : G u) (hv : G v) (cells : List Cell) (x y : H p) :
        B p (carrierLayer p site u v cells x) (carrierLayer p site u v cells y)=B p x y := by
    induction cells with
    | nil => rfl
    | cons c cs ih => rw [carrierLayer,carrierLayer,coin_pair p site c u v hu hv,ih]

theorem layer_off (u v : C) (hu : G u) (hv : G v) (cells : List Cell) (x : H p) (k : Port)
        (h : k.cell ∉ cells) :
        readPort p site (carrierLayer p site u v cells x) k=readPort p site x k := by
    induction cells with
    | nil => rfl
    | cons c cs ih =>
      rw [carrierLayer,coin_off p site c k (fun e => h (List.mem_cons.mpr (.inl e))) u v hu hv]
      exact ih (fun e => h (List.mem_cons.mpr (.inr e)))

theorem layer_on (u v : C) (hu : G u) (hv : G v) (cells : List Cell) (hd : cells.Nodup)
        (x : H p) (c : Cell) (hc : c ∈ cells) :
        readMat p site c (carrierLayer p site u v cells x)=columns u (rows v (readMat p site c x)) := by
    induction cells with
    | nil => exact False.elim (List.not_mem_nil hc)
    | cons k ks ih =>
      have ⟨hk,hn⟩ := List.nodup_cons.mp hd
      by_cases e : c=k
      · subst k
        rw [carrierLayer,coin_read p site c u v hu hv]
        have hh (a b : Bool) : readPort p site (carrierLayer p site u v ks x) (port c a b)=readPort p site x (port c a b) :=
          layer_off p site u v hu hv ks x (port c a b) hk
        unfold readMat
        rw [hh,hh,hh,hh]
      · rw [carrierLayer]
        have hh (a b : Bool) :
            readPort p site (coin p site k u v (carrierLayer p site u v ks x)) (port c a b)=readPort p site (carrierLayer p site u v ks x) (port c a b) :=
          coin_off p site k (port c a b) e u v hu hv _
        have he : readMat p site c (coin p site k u v (carrierLayer p site u v ks x))=readMat p site c (carrierLayer p site u v ks x) := by
          unfold readMat
          rw [hh,hh,hh,hh]
        rw [he]
        exact ih hn ((List.mem_cons.mp hc).resolve_left e)

def step (negative : Bool) (u v : C) (cells : List Cell) (L : Packet) : Packet :=
    pushed negative (layer u v cells L)

theorem step_pair (negative : Bool) (u v : C) (hu : G u) (hv : G v) (cells : List Cell) (L K : Packet) :
        B p (emit p site (step negative u v cells L)) (emit p site (step negative u v cells K))=
        B p (emit p site L) (emit p site K) := by
    rw [step,step,pushed_pair,layer_exact p site u v hu hv,layer_exact p site u v hu hv,
        carrier_layer_pair p site u v hu hv]

theorem step_route_read (negative : Bool) (u v : C) (hu : G u) (hv : G v) (cells : List Cell)
        (L : Packet) (a : Port) :
        readPort p site (emit p site (step negative u v cells L)) (route a)=
        signed negative a (readPort p site (carrierLayer p site u v cells (emit p site L)) a) := by
    rw [step,exact_carrier_routing,layer_exact p site u v hu hv]

end CNNA.ProductStep
