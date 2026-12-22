import ProductPacket

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ProductPorts CNNA.ProductPacket
namespace CNNA.ProductCoin

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "A" => r174AmbientRotation
local notation "G" => r173RotationUnit
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "C" => r173RotationCoord
abbrev Mat := C × C
variable (p : N) (site : CNNA.SixArm.Site)

def turn (a b : Port) (q : C) (x : H p) : H p :=
    A p (basis p site a) (basis p site b) q x

theorem turn_pair {a b : Port} (h : a≠b) (q : C) (hq : G q) (x y : H p) :
        B p (turn p site a b q x) (turn p site a b q y)=B p x y :=
    r174AmbientRotation_pair p _ _ _ _ (frame p site h) q hq

theorem turn_inverse {a b : Port} (h : a≠b) (q : C) (hq : G q) (x : H p) :
        turn p site a b (I q) (turn p site a b q x)=x :=
    r174AmbientRotation_inverse p _ _ _ (frame p site h) q hq

theorem turn_read {a b : Port} (h : a≠b) (q : C) (x : H p) :
        (readPort p site (turn p site a b q x) a,readPort p site (turn p site a b q x) b)=
          M q (readPort p site x a,readPort p site x b) :=
    r174AmbientRotation_coord p _ _ _ (frame p site h) q

theorem turn_fst {a b : Port} (h : a≠b) (q : C) (x : H p) :
        readPort p site (turn p site a b q x) a =
          (M q (readPort p site x a,readPort p site x b)).1 :=
    congrArg Prod.fst (turn_read p site h q x)

theorem turn_snd {a b : Port} (h : a≠b) (q : C) (x : H p) :
        readPort p site (turn p site a b q x) b =
          (M q (readPort p site x a,readPort p site x b)).2 :=
    congrArg Prod.snd (turn_read p site h q x)

theorem turn_off {a b k : Port} (h : a≠b) (ha : k≠a) (hb : k≠b)
        (q : C) (hq : G q) (x : H p) :
        readPort p site (turn p site a b q x) k=readPort p site x k := by
    have e := turn_pair p site h q hq x (basis p site k)
    have f : turn p site a b q (basis p site k)=basis p site k :=
      r174AmbientRotation_fixed_of_orthogonal p _ _ _ q (basis_off p site ha) (basis_off p site hb)
    rw [f] at e
    exact e

def port (c : Cell) (a b : Bool) : Port := ⟨c,a,b⟩

theorem first_ne (c : Cell) (a b u v : Bool) (h : a≠u) :
        port c a b ≠ port c u v :=
    fun e => h (congrArg Port.first e)

theorem second_ne (c : Cell) (a b u v : Bool) (h : b≠v) :
        port c a b ≠ port c u v :=
    fun e => h (congrArg Port.second e)

private theorem nf : false≠true := fun e => Bool.noConfusion e
private theorem nt : true≠false := fun e => Bool.noConfusion e

def readMat (c : Cell) (x : H p) : Mat :=
    ((readPort p site x (port c false false),readPort p site x (port c false true)),
     (readPort p site x (port c true false),readPort p site x (port c true true)))

def rows (q : C) (X : Mat) : Mat := (M q X.1,M q X.2)

def transpose (X : Mat) : Mat := ((X.1.1,X.2.1),(X.1.2,X.2.2))

def columns (q : C) (X : Mat) : Mat := transpose (rows q (transpose X))

def rowTurn (c : Cell) (q : C) (x : H p) : H p :=
    turn p site (port c true false) (port c true true) q
      (turn p site (port c false false) (port c false true) q x)

def colTurn (c : Cell) (q : C) (x : H p) : H p :=
    turn p site (port c false true) (port c true true) q
      (turn p site (port c false false) (port c true false) q x)

theorem row_read (c : Cell) (q : C) (hq : G q) (x : H p) :
        readMat p site c (rowTurn p site c q x)=rows q (readMat p site c x) := by
    let a := port c false false
    let b := port c false true
    let d := port c true false
    let e := port c true true
    have hab : a≠b := second_ne c _ _ _ _ nf
    have hde : d≠e := second_ne c _ _ _ _ nf
    have had : a≠d := first_ne c _ _ _ _ nf
    have hae : a≠e := first_ne c _ _ _ _ nf
    have hbd : b≠d := first_ne c _ _ _ _ nf
    have hbe : b≠e := first_ne c _ _ _ _ nf
    change ((readPort p site (rowTurn p site c q x) a,readPort p site (rowTurn p site c q x) b),
        (readPort p site (rowTurn p site c q x) d,readPort p site (rowTurn p site c q x) e))=_
    unfold rowTurn
    change ((readPort p site (turn p site d e q (turn p site a b q x)) a,readPort p site (turn p site d e q (turn p site a b q x)) b),
        (readPort p site (turn p site d e q (turn p site a b q x)) d,readPort p site (turn p site d e q (turn p site a b q x)) e))=_
    rw [turn_off p site hde had hae q hq,turn_off p site hde hbd hbe q hq,turn_read p site hab q x,
        turn_read p site hde q (turn p site a b q x),
        turn_off p site hab had.symm hbd.symm q hq,turn_off p site hab hae.symm hbe.symm q hq]
    rfl

theorem col_read (c : Cell) (q : C) (hq : G q) (x : H p) :
        readMat p site c (colTurn p site c q x)=columns q (readMat p site c x) := by
    let a := port c false false
    let b := port c false true
    let d := port c true false
    let e := port c true true
    have had : a≠d := first_ne c _ _ _ _ nf
    have hbe : b≠e := first_ne c _ _ _ _ nf
    have hab : a≠b := second_ne c _ _ _ _ nf
    have hae : a≠e := second_ne c _ _ _ _ nf
    have hdb : d≠b := second_ne c _ _ _ _ nf
    have hde : d≠e := second_ne c _ _ _ _ nf
    change ((readPort p site (colTurn p site c q x) a,readPort p site (colTurn p site c q x) b),
        (readPort p site (colTurn p site c q x) d,readPort p site (colTurn p site c q x) e))=_
    unfold colTurn
    change ((readPort p site (turn p site b e q (turn p site a d q x)) a,readPort p site (turn p site b e q (turn p site a d q x)) b),
        (readPort p site (turn p site b e q (turn p site a d q x)) d,readPort p site (turn p site b e q (turn p site a d q x)) e))=_
    rw [turn_off p site hbe hab hae q hq,turn_off p site hbe hdb hde q hq,
        turn_fst p site had,turn_snd p site had,turn_fst p site hbe,turn_snd p site hbe,
        turn_off p site had hab.symm hdb.symm q hq,turn_off p site had hae.symm hde.symm q hq]
    rfl

def coin (c : Cell) (u v : C) (x : H p) : H p := colTurn p site c u (rowTurn p site c v x)

theorem coin_read (c : Cell) (u v : C) (hu : G u) (hv : G v) (x : H p) :
        readMat p site c (coin p site c u v x)=columns u (rows v (readMat p site c x)) := by
    rw [coin,col_read p site c u hu,row_read p site c v hv]

theorem coin_pair (c : Cell) (u v : C) (hu : G u) (hv : G v) (x y : H p) :
        B p (coin p site c u v x) (coin p site c u v y)=B p x y := by
    unfold coin colTurn rowTurn
    rw [turn_pair p site (first_ne c _ _ _ _ nf) u hu,turn_pair p site (first_ne c _ _ _ _ nf) u hu,
        turn_pair p site (second_ne c _ _ _ _ nf) v hv,turn_pair p site (second_ne c _ _ _ _ nf) v hv]

theorem coin_off (c : Cell) (k : Port) (h : k.cell≠c) (u v : C) (hu : G u) (hv : G v) (x : H p) :
        readPort p site (coin p site c u v x) k=readPort p site x k := by
    have hk (a b : Bool) : k≠port c a b := fun e => h (congrArg Port.cell e)
    unfold coin colTurn rowTurn
    rw [turn_off p site (first_ne c _ _ _ _ nf) (hk false true) (hk true true) u hu,
        turn_off p site (first_ne c _ _ _ _ nf) (hk false false) (hk true false) u hu,
        turn_off p site (second_ne c _ _ _ _ nf) (hk true false) (hk true true) v hv,
        turn_off p site (second_ne c _ _ _ _ nf) (hk false false) (hk false true) v hv]

def uncoin (c : Cell) (u v : C) (x : H p) : H p :=
    turn p site (port c false false) (port c false true) (I v)
      (turn p site (port c true false) (port c true true) (I v)
        (turn p site (port c false false) (port c true false) (I u)
          (turn p site (port c false true) (port c true true) (I u) x)))

theorem undo_coin (c : Cell) (u v : C) (hu : G u) (hv : G v) (x : H p) :
        uncoin p site c u v (coin p site c u v x)=x := by
    unfold uncoin coin rowTurn colTurn
    rw [turn_inverse p site (first_ne c _ _ _ _ nf) u hu,
        turn_inverse p site (first_ne c _ _ _ _ nf) u hu,
        turn_inverse p site (second_ne c _ _ _ _ nf) v hv,
        turn_inverse p site (second_ne c _ _ _ _ nf) v hv]

end CNNA.ProductCoin
