import Sieve101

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

theorem upper_aux (a b c d s i j : TreeN) (hs : a*c=s+d)
        (hp : PathLT (d*b) s) (hi : twoPow i = s) (hj : twoPow j = succ b) :
        PathLT ((a*b)*c) (twoPow (i+j)) := by
    rw [TreeN.mul_assoc, TreeN.mul_comm b c, ← TreeN.mul_assoc, hs,
        TreeN.right_distrib, twoPow_add, hi, hj, TreeN.mul_succ, TreeN.add_comm s (s*b)]
    exact TreeN.add_lt_add_left _ hp

theorem lower_aux (a b k i : TreeN) (hi : twoPow i = succ b)
        (ha : a = twoPow i + k) (hk : PathLT (twoPow i) (k*b)) :
        PathLT (twoPow (i+i)) (a*b) := by
    have hh : twoPow i * twoPow i = twoPow i * b + twoPow i := by
        exact (congrArg (fun t => twoPow i * t) hi).trans
            ((TreeN.mul_succ (twoPow i) b).trans (TreeN.add_comm _ _))
    rw [twoPow_add, hh, ha, TreeN.right_distrib]
    exact TreeN.add_lt_add_left _ hk

theorem lower_scale : PathLT (twoPow eight) scaleN :=
    lower_aux small fifteen eleven four rfl rfl (by decide +kernel)

theorem upper_scale : PathLT (scaleN * five) (twoPow eleven) := by
    let seven := three + four
    exact upper_aux small fifteen five seven (twoPow seven) seven four rfl
        (by decide +kernel) rfl rfl

end LocalStar.Rootless.HaarSieve.SignTest
