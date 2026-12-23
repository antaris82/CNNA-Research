import GridJoint
import LagOrient

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag
namespace CNNA.PaperEGrid

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
set_option maxHeartbeats 600000

open CNNA.PaperEPrototype.ReturnStep
local notation "H" => c109Half
local notation "four" => s (s TreeN.two)
local notation "a" => (Prod.fst (z four))
local notation "b" => (Prod.snd (z four))

def stride (k : TreeN) := (k+k)+(k+k)
def harmonic (k : TreeN) := (z (stride k)).1
def eighth : F := H*(H*H)

theorem eighth_value : eighth = ofQ (eps (K := QStar) (s TreeN.two)) := by
  rw [eighth,← halfR_agree,← ofQ_mul,← ofQ_mul]
  change ofQ ((eps u : QStar)*(eps u*eps u)) = _
  rw [← eps_add,← eps_add]
  rfl

theorem stride_next (k : TreeN) : stride (s k) = four + stride k := by
  rw [stride,stride,TreeN.succ_add,TreeN.add_succ,TreeN.succ_add,TreeN.succ_add,
    TreeN.add_succ,TreeN.add_succ]
  rfl

theorem product_law (k : TreeN) : powerProduct k = eighth + eighth*harmonic k := by
  have sq : (𝟙 : F) + harmonic k = (z (k+k)).1*(z (k+k)).1+
      (z (k+k)).1*(z (k+k)).1 := by
    have hu : (z (k+k)).1*(z (k+k)).1+(z (k+k)).2*(z (k+k)).2=𝟙 :=
      phase_unit apparatus.out _
    rw [harmonic,stride,orbit_add (k+k),← hu]
    change _ + ((z (k+k)).1*(z (k+k)).1 + -((z (k+k)).2*(z (k+k)).2)) = _
    rw [add_add_add_comm,add_neg_cancel,add_zero]
  have lobes : lobe k * otherLobe k = (z (k+k)).1 := by
    rw [lobe,otherLobe,orbit_add]
    change _ = (z k).1*(z k).1+ -((z k).2*(z k).2)
    rw [right_distrib,left_distrib,left_distrib,mul_neg,mul_neg,mul_comm (z k).2 (z k).1,
      add_assoc,← add_assoc (-((z k).1*(z k).2)),neg_add_cancel,zero_add]
  rw [powerProduct,ideal_read]
  change H*(lobe k*lobe k)*(H*(-otherLobe k * -otherLobe k)) = _
  rw [neg_mul_neg,mul_mul_mul_comm,mul_mul_mul_comm (lobe k),lobes]
  have h := congrArg (fun x : F => eighth*x) sq
  change eighth * (𝟙+harmonic k) = eighth * _ at h
  rw [left_distrib,mul_one,eighth,mul_comm H (H*H),mul_assoc (H*H) H (_+_),half_cancel] at h
  rw [eighth,mul_comm H (H*H)]
  exact h.symm

def scale : F := ofQ (halfQ * inv (𝟙+ -(phaseOrbit four).1))

theorem scale_law : 𝟘 < scale ∧ scale*(𝟙+ -a) = H := by
  have t : 𝟘 < 𝟙+ -(phaseOrbit four).1  := by
    have g := cos_interior (s TreeN.two)
    rw [square_cos] at g
    have h : ofQ (phaseOrbit four).1 < 𝟙 := inside g
    rw [← ofQ_one] at h
    have e := TreeR.lt_of_ofQ_lt h
    have f := TOField.add_lt_add_right (-(phaseOrbit four).1) e
    rwa [add_neg_cancel] at f
  constructor
  · rw [scale,← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos (eps_pos _) (TOField.inv_pos t))
  · change ofQ _ * (𝟙+ -ofQ (phaseOrbit four).1) = _
    rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,mul_assoc,
        TField.inv_mul_cancel' (TOField.ne_of_lt t).symm,mul_one,halfR_agree]

private theorem coefficients :
    H + -(H*a) + scale*(b*b) = 𝟙 ∧ H*b + -(scale*b) + scale*b*a = 𝟘 := by
  have hu : a*a+b*b=𝟙 := phase_unit apparatus.out _
  have hs := scale_law.2
  have sq : b*b = (𝟙+ -a)*(𝟙+a) := by
    rw [right_distrib,one_mul,left_distrib,neg_mul,mul_one,neg_mul,← add_assoc,
      add_assoc 𝟙 a,add_neg_cancel,add_zero,← hu,add_right_comm,add_neg_cancel,zero_add]
  constructor
  · rw [sq,← mul_assoc,hs,left_distrib,mul_one,add_add_add_comm,neg_add_cancel,add_zero,
      c109_half_double]
  · have g := congrArg (fun x : F => x*b) hs
    change scale*(𝟙+ -a)*b = H*b at g
    rw [left_distrib,mul_one,mul_neg,right_distrib,neg_mul,mul_right_comm scale a b] at g
    rw [← g,add_right_comm,add_assoc (scale*b) (-_),neg_add_cancel,add_zero,add_neg_cancel]

def primitive (k : TreeN) : F :=
   H*(z (stride k)).1 + -(scale*b*(z (stride k)).2)

private theorem update (x y : F) :
    H*x + -(scale*b*y) + -(H*(a*x + -(b*y)) + -(scale*b*(b*x+a*y))) = x := by
  have e : H*x + -(scale*b*y) + -(H*(a*x + -(b*y)) + -(scale*b*(b*x+a*y))) =
      (H + -(H*a) + scale*(b*b))*x + (H*b + -(scale*b) + scale*b*a)*y := by
    let A := PE.var o
    let B := PE.var (s o)
    let X := PE.var (s (s o))
    let Y := PE.var (s (s (s o)))
    let R := PE.var (s (s (s (s o))))
    let T := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [a,b,x,y,H,scale]) (show polyCheck
      (R*X + -(T*B*Y) + -(R*(A*X + -(B*Y)) + -(T*B*(B*X+A*Y))))
      ((R + -(R*A) + T*(B*B))*X + (R*B + -(T*B) + T*B*A)*Y) = true from by decide +kernel)
  rw [e,coefficients.1,coefficients.2,one_mul,zero_mul,add_zero]

theorem harmonic_drop (k : TreeN) : harmonic k = primitive k + -primitive (s k) := by
  rw [primitive,primitive,stride_next,orbit_add four]
  exact (update _ _).symm

end CNNA.PaperEGrid
