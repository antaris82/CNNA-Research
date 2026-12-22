import OmegaCellTreeN
import Rootless_Global.G752DecidableWitnessSelection

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.TreeCellCoordinates
namespace CNNA.ProductPorts

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair

structure Cell where
    parity : Bool
    center : TreeZ
    depth : TreeN
    deriving DecidableEq

structure Port where
    cell : Cell
    first : Bool
    second : Bool
    deriving DecidableEq

def bit (n : TreeN) (b : Bool) : TreeN :=
    if b then s (p3gTwice n) else p3gTwice n

theorem unbit (n : TreeN) (b : Bool) : p3gPairAddress (bit n b)=(n,b) := by
    cases b
    · exact p3g_address_even n
    · exact p3g_address_odd n

def code (a : Port) : TreeN :=
    bit (bit (bit (r31PairIndex (address a.cell.center) a.cell.depth) a.cell.parity) a.first) a.second

def uncode (i : TreeN) : Port :=
    let q := p3gPairAddress i
    let r := p3gPairAddress q.1
    let t := p3gPairAddress r.1
    let k := Scalar.pairDec t.1
    ⟨⟨t.2,decode k.1,k.2⟩,r.2,q.2⟩

theorem uncode_code (a : Port) : uncode (code a)=a := by
    cases a with
    | mk c u v =>
      cases c with
      | mk b j n =>
        unfold uncode code
        simp only [unbit,r31PairDecode_index,decode_address]

theorem code_injective {a b : Port} (h : code a=code b) : a=b := by
    have e := congrArg uncode h
    rwa [uncode_code,uncode_code] at e

def slot (a : Port) : TreeZ := decode (code a)

theorem slot_injective {a b : Port} (h : slot a=slot b) : a=b := by
    have e := congrArg address h
    change address (decode (code a)) = address (decode (code b)) at e
    rw [address_decode,address_decode] at e
    exact code_injective e

variable (p : N) (site : CNNA.SixArm.Site)

def basis (a : Port) : H p := CNNA.OmegaCellTreeN.right p site (slot a)

theorem basis_self (a : Port) : B p (basis p site a) (basis p site a)=𝟙 :=
    CNNA.OmegaCellTreeN.right_self p site _

theorem basis_off {a b : Port} (h : a≠b) : B p (basis p site a) (basis p site b)=𝟘 :=
    CNNA.OmegaCellTreeN.right_off p site (fun e => h (slot_injective e))

theorem frame {a b : Port} (h : a≠b) :
        r170OrthonormalFrame p (basis p site a) (basis p site b) :=
    ⟨basis_self p site a,basis_self p site b,basis_off p site (Ne.symm h)⟩

theorem parity_orthogonal (a b : Port) (h : a.cell.parity≠b.cell.parity) :
        B p (basis p site a) (basis p site b)=𝟘 :=
    basis_off p site (fun e => h (congrArg (fun x : Port => x.cell.parity) e))

end CNNA.ProductPorts
