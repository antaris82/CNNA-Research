import FundedWindow
import Phase3_0267.RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn CNNA.SixArm
open CNNA.Radiative.DonorReload

namespace CNNA.FundedRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "H" => Radiative.DonorReload.next p c b
local notation "U" => Radiative.DonorReload.run p c b
local notation "G" => Radiative.step p c b
local notation "C" => Radiative.contact p c
local notation "I" => slot p c.toPorts
local notation "K" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "W" => ffLateralIn p c.g.second
local notation "Z" => tap p c
local notation "f" => signal p c b

def incoming (x : V p) : TreeN → F
    | [] => I x
    | _ :: j => B p (W j) x

local notation "L" => incoming p c

theorem read_uncut (x : V p) (j : TreeN) : Z x j = B p (R (s j)) x := by
    rw [tap,← omegaHaarCompletion_reminimize_selfAdjoint,Radiative.SiblingCapture.regional_mode]

theorem propagate (x : V p) (j : TreeN) :
    Z (H x) o = f x ∧ Z (H x) (s j) = Z x j ∧ L (H x) j = L x (s j) := by
    rw [read_uncut,read_uncut,read_uncut,next_fresh_record,next_protected]
    refine ⟨rfl,rfl,?_⟩
    cases j with
    | nil => exact next_slot p c b x
    | cons _ j => exact next_inlet p c b x j

def channels (x : V p) (j : TreeN) : r173RotationCoord := (Z x j,L x j)
def electric (x : V p) (j : TreeN) : F := Z x j + L x j
def magnetic (x : V p) (j : TreeN) : F := Z x j + -L x j

local notation "D" => channels p c
local notation "E" => electric p c
local notation "M" => magnetic p c

theorem oriented_flux (x : V p) (j : TreeN) :
    E x j*M x j = ModeClock.current (D x j) ∧
    RelativeClock.ahead (D x j)*RelativeClock.behind (D x j) =
        square (ModeClock.compareRate (D x j)) := by
    refine ⟨?_, RelativeClock.null_clock_product _⟩
    change (Z x j+L x j)*(Z x j+ -L x j) = Z x j*Z x j+ -(L x j*L x j)
    rw [right_distrib,left_distrib,left_distrib,mul_neg,mul_neg,mul_comm (L x j) (Z x j),
        add_assoc,← add_assoc (-(Z x j*L x j)),neg_add_cancel,zero_add]

theorem wave (x : V p) (j : TreeN) :
    E (H (H x)) (s j) + E x (s j) = E (H x) j + E (H x) (s (s j)) ∧
    M (H (H x)) (s j) + M x (s j) = M (H x) j + M (H x) (s (s j)) := by
    have hr := (propagate p c b (H x) j).2.1
    have hi := (propagate p c b (H x) (s j)).2.2
    have hs := (propagate p c b x (s j)).2.1
    have ht := (propagate p c b x j).2.2
    unfold electric magnetic
    rw [hr,hi,hs,ht]
    constructor
    · rw [add_add_add_comm,add_comm (L (H x) (s (s j))),add_add_add_comm]
    · rw [add_add_add_comm,add_comm (-L (H x) (s (s j))),add_add_add_comm]

def budget (x : V p) : TreeN → F
    | [] => 𝟘
    | _ :: j => budget x j + (square (Z x j) + square (L x j))

local notation "S" => budget p c

theorem balance (x : V p) (j : TreeN) :
    S (H x) (s j) + (square (I x)+square (Z x j)) =
        S x (s j) + (square (f x)+square (L x (s j))) := by
    induction j with
    | nil =>
        obtain ⟨h,_,i⟩ := propagate p c b x o
        change S (H x) (s o) + (square (I x)+square (Z x o)) = _
        change (𝟘 + (square (Z (H x) o)+square (L (H x) o))) + (square (I x)+square (Z x o)) =
            (𝟘 + (square (Z x o)+square (I x))) + (square (f x)+square (L x (s o)))
        rw [h,i,zero_add,zero_add,add_comm (square (I x)),add_comm]
    | cons v j ih =>
        cases v
        have h := (propagate p c b x j).2.1
        have i := (propagate p c b x (s j)).2.2
        change (S (H x) (s j) + (square (Z (H x) (s j))+square (L (H x) (s j)))) +
            (square (I x)+square (Z x (s j))) = (S x (s j) + (square (Z x (s j)) + square (L x (s j)))) +
            (square (f x)+square (L x (s (s j))))
        rw [h,i,add_assoc,add_add_add_comm (square (Z x j)),add_comm (square (Z x j)) (square (I x)),
            ← add_assoc,ih]
        rw [add_assoc (S x (s j)),add_assoc (S x (s j))]
        apply congrArg (fun y => S x (s j) + y)
        rw [add_comm (square (L x (s (s j)))),add_add_add_comm,add_comm (square (f x)) (square (Z x (s j))),add_add_add_comm (square (Z x (s j))) (square (f x))]
end CNNA.FundedRead
