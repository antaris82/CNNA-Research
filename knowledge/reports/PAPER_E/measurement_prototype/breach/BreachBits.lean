import BinaryGain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype CNNA.PaperEActivation
namespace CNNA.PaperEExact.Four
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "k" => (s TreeN.two)
def m := machine k
def raw : TreeN → Pair
  | [] => (nil,nil)
  | _::n => scale sixteen (sjoin (raw n) (input (machine n).z false))

def timesP (a b : Pair) : Pair :=
  (inc (prod a.1 b.1) (prod (prod a.2 b.2) seven), inc (prod a.1 b.2) (prod a.2 b.1))
def less (d : Signed) (a : Pair) := check (inc (opp d) unit) (scale (opp unit) a)
def more (d : Signed) (a : Pair) := check (inc d unit) a
def r := raw k
def cl := den m.z
def pl := sjoin r (input m.z false)
def ce := prod H337 cl
def pe := sjoin (scale H337 r) (scale L81 (input m.z false))
def ue := scale two (sub ce pe)
def ye := timesP ue (scale (opp unit) (sub (prod two ce) ue))
def dy := prod ce ce
def ul := scale two (sjoin (scale dy (sub cl pl)) (scale (opp cl) ye))
def dl := prod cl dy
theorem prior : less cl r = true := by decide +kernel
theorem early_upper : less ce ue = true := by decide +kernel
theorem early_lower : more nil ue = true := by decide +kernel
theorem early_lamp_hi : less dy (scale two ye) = true := by decide +kernel
theorem early_lamp_lo : more dy (scale four ye) = true := by decide +kernel
theorem late_upper : less dl ul = true := by decide +kernel
theorem late_lower : more dl (scale two ul) = true := by decide +kernel
theorem late_floor : less (prod two cl) pl = true := by decide +kernel
end CNNA.PaperEExact.Four
