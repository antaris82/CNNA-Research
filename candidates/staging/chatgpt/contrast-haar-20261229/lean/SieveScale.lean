import HaarBracket

open CSR CRing TField TOField LocalStar

namespace LocalStar.Rootless.HaarSieve.SignTest

open TreeN (succ PathLE PathLT)
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "ε" => (eps : TreeN → QStar)
local notation "two" => TreeN.two
local notation "three" => (succ two)
local notation "four" => (two + two)
local notation "five" => (succ four)
local notation "eight" => (four + four)
local notation "nine" => (succ eight)
local notation "eleven" => (nine + two)
local notation "twelve" => (four * three)
local notation "fifteen" => (three * five)
local notation "small" => (three * nine)
local notation "big" => (succ ((two * five) * (two * five)))
local notation "scaleN" => (small * fifteen)

set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem floor_cast (k : TreeN) : floorQ (C k) = k := by
    have hf := floorQ_spec (C k) (natCast_nonneg k)
    cases TreeN.compare (floorQ (C k)) k with
    | eq e => exact e
    | lt h => exact False.elim (hf.2 (natCast_le (TreeN.succ_le_of_lt h)))
    | gt h => exact False.elim ((natCast_lt h) hf.1)

theorem density : primeSieveProduct five * C fifteen = C four := by
    apply le_antisymm <;> decide +kernel

theorem scale : C scaleN = 𝟙 + C big * C four := by
    rw [← natCast_mul]
    exact congrArg (natCast (K := QStar)) (show scaleN = succ (big * four) by decide +kernel)

end LocalStar.Rootless.HaarSieve.SignTest
