import Phase3_0212.CL104Outlet
import ArmVacuumDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.O6TemperatureDraft
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "x0" => PE.var (o)
local notation "x1" => PE.var (s (o))
local notation "x2" => PE.var (s (s (o)))
local notation "x3" => PE.var (s (s (s (o))))
local notation "x4" => PE.var (s (s (s (s (o)))))

theorem bank_amplitude (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx) (b : TreeN) (x y : F) :
    B p (cl104U p g k) (ewBridgeOutletStep p g k b
      (A p (S p x (cl104U p g k)) (S p y (X p g o)))) =
      x*cl104A b + -(y*cl104Beta b) := by
    rw [cl104_step_add,cl104_step_scale,cl104_step_scale,
        cl104_step_u p g k hko hki,cl104_step_v0 p g k hko hki]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        cl104_gUU,cl104_gUV p g k hko,mul_zero,mul_one,add_zero,mul_neg]

def bankSquare (a v x y : F) : F := (a*x + -(v*y))*(a*x + -(v*y))

theorem signed_sum (a v x y : F) :
    bankSquare a v x y + bankSquare a v x (-y) =
      (𝟙+𝟙)*(a*a*(x*x)+v*v*(y*y)) := by
    unfold bankSquare
    have h : polyCheck
      ((x0*x2 + -(x1*x3))*(x0*x2 + -(x1*x3)) +
       (x0*x2 + -(x1*(-x3)))*(x0*x2 + -(x1*(-x3))))
      ((PE.one+PE.one)*(x0*x0*(x2*x2)+x1*x1*(x3*x3))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,v,x,y]) h

theorem signed_difference (a v x y : F) :
    bankSquare a v x (-y) + -(bankSquare a v x y) =
      ((𝟙+𝟙)*(𝟙+𝟙))*(a*v*x*y) := by
    unfold bankSquare
    have h : polyCheck
      ((x0*x2 + -(x1*(-x3)))*(x0*x2 + -(x1*(-x3))) +
        -((x0*x2 + -(x1*x3))*(x0*x2 + -(x1*x3))))
      (((PE.one+PE.one)*(PE.one+PE.one))*(x0*x1*x2*x3)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,v,x,y]) h

def weightsUpdate (b : TreeN) (p bath : F) : F :=
    cl104A b * cl104A b * p + cl104Beta b * cl104Beta b * bath

theorem weights_contrast (b : TreeN) (p q bath : F) :
    weightsUpdate b p bath + -(weightsUpdate b q bath) =
      cl104A b * cl104A b * (p + -q) := by
    unfold weightsUpdate
    have h : polyCheck ((x0*x0*x2+x1*x1*x4)+-(x0*x0*x3+x1*x1*x4))
      (x0*x0*(x2+-x3)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [cl104A b,cl104Beta b,p,q,bath]) h

theorem weights_fixed (b : TreeN) (bath : F) : weightsUpdate b bath bath = bath := by
    unfold weightsUpdate
    rw [← right_distrib, add_comm, cl104_beta_sq, one_mul]

theorem weights_fixed_iff (b : TreeN) (p bath : F) :
    weightsUpdate b p bath = p ↔ p = bath := by
    constructor
    · intro h
      have hd : cl104Beta b*cl104Beta b*(bath+-p) = 𝟘 := by
        calc
          _ = weightsUpdate b p bath + -((cl104Beta b*cl104Beta b+cl104A b*cl104A b)*p) := by
            unfold weightsUpdate
            have he : polyCheck (x1*x1*(x3+-x2))
              ((x0*x0*x2+x1*x1*x3)+-((x1*x1+x0*x0)*x2)) = true := by decide +kernel
            exact polyCheck_sound (ρ := lookup [cl104A b,cl104Beta b,p,bath]) he
          _ = 𝟘 := by rw [cl104_beta_sq,one_mul,h,add_neg_cancel]
      have he : bath+-p = 𝟘 := TreeR.eq_of_not_not_eq
        (fun hn => (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (cl104_beta_ne_zero b)
          (cl104_beta_ne_zero b)) hn) hd)
      have hh := congrArg (fun z : F => z+p) he
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
      exact hh.symm
    · intro h
      rw [h,weights_fixed]

theorem adjacent_balance_ratio (up down q p n : F) (hd : down ≠ 𝟘) (hq : up = down*q) :
    up*p = down*n ↔ n = q*p := by
    rw [hq,mul_assoc]
    constructor
    · intro h
      have hz : down*(q*p + -n) = 𝟘 := by
        rw [left_distrib,mul_neg,h,add_neg_cancel]
      have he : q*p + -n = 𝟘 := TreeR.eq_of_not_not_eq
        (fun hn => (TreeR.mul_ne_zero' hd hn) hz)
      have hh := congrArg (fun z : F => z+n) he
      rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
      exact hh.symm
    · intro h
      rw [h]

theorem adjacent_balance_geometric (up down q : F) (p : TreeN → F)
    (hd : down ≠ 𝟘) (hq : up = down*q)
    (h : ∀ j, up*p j = down*p (s j)) (j : TreeN) :
    p j = cl104Pow q j * p o := by
    induction j with
    | nil =>
        change p o = 𝟙 * p o
        rw [one_mul]
    | cons t j ih =>
        cases t
        change p (s j) = cl104Pow q (s j)*p o
        rw [(adjacent_balance_ratio up down q (p j) (p (s j)) hd hq).mp (h j),
            cl104_pow_succ, ih, mul_assoc]

theorem thermometer_gap (r : F) (j : TreeN) :
    ffO6ArmLevel r (s j) = ffO6ArmLevel r j + (r+r) :=
    ff_o6_vac_arm_step r j

end LocalStar.Rootless.O6TemperatureDraft
