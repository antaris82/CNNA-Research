import ContactMerge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
open CNNA.PaperEContact
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord

def doubled (q : C) : C := (q.1+q.1,q.2+q.2)

def boost (q : C) : TreeN → C
  | [] => q
  | _::n => doubled (boost q n)

def quadN (n : TreeN) := (n+n)+(n+n)
def quadR (x : F) := (x+x)+(x+x)

theorem cast_quad (k : TreeN) : num (quadN k) = quadR (num k) := by
  rw [quadN,TreeR.natR_add,TreeR.natR_add,quadR]

def portScale (r : F) (q : C) : C := (r*q.1,r*q.2)

private theorem turn_scale (r : F) (q : C) (k : TreeN) :
    turn (portScale r q) k = portScale r (turn q k) := by
  dsimp only [turn,portScale,r173RotationMul]
  rw [left_distrib r,left_distrib r,mul_neg,mul_left_comm (z k).1 r,
    mul_left_comm (z k).2 r,mul_left_comm (z k).2 r,mul_left_comm (z k).1 r]

private theorem sample_scale (r : F) (q : C) (i : Bool) :
    sample i (portScale r q) = r*sample i q := by
  cases i <;> rfl

theorem deposit_scale (r : F) (q : C) (i : Bool) (k : TreeN) :
    deposit i (turn (portScale r q) k) = r*r*deposit i (turn q k) := by
  rw [turn_scale,deposit,deposit,sample_scale,mul_mul_mul_comm r,mul_left_comm H]

theorem acc_scale (r : F) (q : C) (i : Bool) (k : TreeN) :
    acc i (portScale r q) k = r*r*acc i q k := by
  induction k with
  | nil => exact (mul_zero _).symm
  | cons h n ih =>
    cases h
    change acc i (portScale r q) n + deposit i (turn (portScale r q) n) =
      r*r*(acc i q n + deposit i (turn q n))
    rw [ih,deposit_scale,left_distrib]

theorem crossing_scale (r : F) (q : C) (i e : Bool) (k : TreeN) :
    crossing (portScale r q) i e k = r*r*crossing q i e k := by
  cases e
  · exact acc_scale r q i (s k)
  · change earlyInput _ i k = r*r*earlyInput q i k
    rw [earlyInput,earlyInput,acc_scale,deposit_scale,mul_left_comm (ofQ earlyQ),left_distrib]

theorem cash_scale (r : F) (p : N) (q : C) (i e : Bool) (k : TreeN) :
    cash p (portScale r q) i e k = r*r*cash p q i e k := by
  rw [cash_eq,cash_eq,crossing_scale,mul_left_comm _ (r*r)]

theorem capacity_scale (r : F) (q : C) : capacity (portScale r q) = r*r*capacity q := by
  dsimp only [capacity,portScale,r173RotationNorm]
  rw [mul_mul_mul_comm r,mul_mul_mul_comm r q.2,← left_distrib,mul_left_comm H]

private theorem double_eq (q : C) : doubled q = portScale (𝟙+𝟙) q := by
  rw [doubled,portScale,right_distrib,right_distrib (𝟙:F) 𝟙 q.2,one_mul,one_mul]

private theorem square_eq (x : F) : (𝟙+𝟙)*(𝟙+𝟙)*x = quadR x := by
  rw [mul_assoc,right_distrib 𝟙 𝟙 x,one_mul,right_distrib,one_mul,quadR]

theorem cash_gain (p : N) (q : C) (i e : Bool) (k : TreeN) :
    cash p (doubled q) i e k = quadR (cash p q i e k) := by
  rw [double_eq,cash_scale,square_eq]

theorem capacity_gain (q : C) : capacity (doubled q) = quadR (capacity q) := by
  rw [double_eq,capacity_scale,square_eq]

end CNNA.PaperECalibration
