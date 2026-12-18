import Phase3_0214.CL111Pulled
-- CL-111 (claim 52100372bbb649c6bccd4c4cf930be5e): accepted candidate file candidates/CL-111/52100372bbb649c6bccd4c4cf930be5e/Comparison.lean, body verbatim; integrated as native module Phase3_0214.CL111Comparison; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "F" => TreeR QStar
local notation "two" => (𝟙+𝟙)
local notation "p0" => PE.var TreeN.zero
local notation "p1" => PE.var TreeN.one
local notation "p2" => PE.var TreeN.two
local notation "p3" => PE.var (TreeN.succ TreeN.two)
local notation "p4" => PE.var (TreeN.succ (TreeN.succ TreeN.two))

def c111Cayley (a b k z : F) : F × F :=
  (((𝟙+ -(k*k))*z)*a+((k+k)*z)*b,
   ((𝟙+ -(k*k))*z)*b+-(((k+k)*z)*a))

theorem c111_cayley_changes (a b k z : F) (hz : z*(𝟙+k*k) = 𝟙) :
    (c111Cayley a b k z).1 + -a = z*(k+k)*(b+ -(k*a)) ∧
    b + -(c111Cayley a b k z).2 = z*((k+k)*a+k*k*b+k*k*b) ∧
    (c111Cayley a b k z).2 = z*(b+ -((k+k)*a+k*k*b)) := by
  unfold c111Cayley
  constructor
  · have hc : polyCheck
      (((PE.one+ -(p2*p2))*p3)*p0+((p2+p2)*p3)*p1 + -((p3*(PE.one+p2*p2))*p0))
      (p3*(p2+p2)*(p1+ -(p2*p0))) = true := by decide +kernel
    have hh := polyCheck_sound (ρ := lookup [a,b,k,z]) hc
    change ((𝟙+ -(k*k))*z)*a+((k+k)*z)*b + -((z*(𝟙+k*k))*a) = _ at hh
    rwa [hz,one_mul] at hh
  · constructor
    · have hc : polyCheck
        ((p3*(PE.one+p2*p2))*p1 + -(((PE.one+ -(p2*p2))*p3)*p1+-(((p2+p2)*p3)*p0)))
        (p3*((p2+p2)*p0+p2*p2*p1+p2*p2*p1)) = true := by decide +kernel
      have hh := polyCheck_sound (ρ := lookup [a,b,k,z]) hc
      change (z*(𝟙+k*k))*b + -(((𝟙+ -(k*k))*z)*b+-(((k+k)*z)*a)) = _ at hh
      rwa [hz,one_mul] at hh
    · have hc : polyCheck
        (((PE.one+ -(p2*p2))*p3)*p1+-(((p2+p2)*p3)*p0))
        (p3*(p1+-((p2+p2)*p0+p2*p2*p1))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a,b,k,z]) hc

theorem c111_cayley_monotone (a b k z : F) (hz : z*(𝟙+k*k) = 𝟙)
    (hp : 𝟘 < z) (hk : 𝟘 < k) (ha : 𝟘 < a) (hb : 𝟘 < b)
    (ha' : k*a < b) (hb' : (k+k)*a+k*k*b < b) :
    a < (c111Cayley a b k z).1 ∧ 𝟘 < (c111Cayley a b k z).2 ∧
      (c111Cayley a b k z).2 < b := by
  obtain ⟨hl,hh,hr⟩ := c111_cayley_changes a b k z hz
  have hsum : (𝟘 : F) < k+k := by
    have h := TreeR.add_lt_add_right k hk
    rw [zero_add] at h
    exact TreeR.lt_trans hk h
  have hm : (𝟘 : F) < (k+k)*a := TreeR.mul_pos hsum ha
  have hn : (𝟘 : F) < k*k*b := TreeR.mul_pos (TreeR.mul_pos hk hk) hb
  have plus (u v : F) (hu : 𝟘 < u) (hv : 𝟘 < v) : 𝟘 < u+v := by
    have h := TreeR.add_lt_add_right v hu
    rw [zero_add] at h
    exact TreeR.lt_trans hv h
  refine ⟨?_,?_,?_⟩
  · change TreeR.RPos ((c111Cayley a b k z).1 + -a)
    rw [hl]
    exact (TreeR.pos_iff _).1 (TreeR.mul_pos (TreeR.mul_pos hp hsum) ((TreeR.pos_iff _).2 ha'))
  · rw [hr]
    exact TreeR.mul_pos hp ((TreeR.pos_iff _).2 hb')
  · change TreeR.RPos (b + -(c111Cayley a b k z).2)
    rw [hh]
    exact (TreeR.pos_iff _).1 (TreeR.mul_pos hp (plus _ _ (plus _ _ hm hn) hn))

def c111Slope (D Δ w : F) : F := Δ + D*(𝟙 + -(w+w))
def c111Weight (D Δ w : F) : F := -(two*w*(𝟙 + -w)*c111Slope D Δ w)

theorem c111_weight_center (D : F) (w : F) (h : w+w = 𝟙) : c111Weight D 𝟘 w = 𝟘 := by
  rw [c111Weight,c111Slope,h,add_neg_cancel,mul_zero,add_zero,mul_zero,neg_zero]

theorem c111_weight_rate (D Δ a b : F) (hu : a*a+b*b = 𝟙) :
    two*a*(-(c111Slope D Δ (a*a)*b*b*a)) = c111Weight D Δ (a*a) := by
  let v := c111Slope D Δ (a*a)
  have hc : polyCheck ((PE.one+PE.one)*p0*(-(p2*p1*p1*p0)))
    (-((PE.one+PE.one)*(p0*p0)*(PE.one+ -(p0*p0))*p2) +
      (PE.one+PE.one)*(p0*p0)*(PE.one+ -(p0*p0+p1*p1))*p2) = true := by decide +kernel
  have h := polyCheck_sound (ρ := lookup [a,b,v]) hc
  change _ = c111Weight D Δ (a*a)+two*(a*a)*(𝟙+ -(a*a+b*b))*v at h
  rwa [hu,add_neg_cancel,mul_zero,zero_mul,add_zero] at h

theorem c111_energy_dissipation (D Δ w : F) :
    c111Slope D Δ w * c111Weight D Δ w =
      -(two*w*(𝟙+ -w)*(c111Slope D Δ w*c111Slope D Δ w)) := by
  let v := c111Slope D Δ w
  have hc : polyCheck (p1*(-((PE.one+PE.one)*p0*(PE.one+ -p0)*p1)))
    (-((PE.one+PE.one)*p0*(PE.one+ -p0)*(p1*p1))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [w,v]) hc

theorem c111_diagonal_hamiltonian_no_weight_change (a b s t : F) :
    two*a*(s*b)+two*b*(-(s*a)) = 𝟘 ∧
    two*a*(t*b)+two*b*(-(t*a)) = 𝟘 := by
  have hc : polyCheck ((PE.one+PE.one)*p0*(p2*p1)+(PE.one+PE.one)*p1*(-(p2*p0))) PE.zero = true := by
    decide +kernel
  exact ⟨polyCheck_sound (ρ := lookup [a,b,s]) hc,polyCheck_sound (ρ := lookup [a,b,t]) hc⟩

theorem c111_EliminateField (qg qη ηKη : F) :
    (qg+qη+qη+ηKη) + -(two*(qg+qη)) = ηKη + -qg := by
  have hc : polyCheck ((p0+p1+p1+p2) + -((PE.one+PE.one)*(p0+p1)))
    (p2 + -p0) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [qg,qη,ηKη]) hc

theorem c111_GreenVariance (w L R C : F) :
    (w*L+(𝟙+ -w)*R) +
      -(w*w*L+(𝟙+ -w)*(𝟙+ -w)*R+two*w*(𝟙+ -w)*C) =
    w*(𝟙+ -w)*(L+R+ -(two*C)) := by
  have hc : polyCheck
    ((p0*p1+(PE.one+ -p0)*p2) +
      -(p0*p0*p1+(PE.one+ -p0)*(PE.one+ -p0)*p2+(PE.one+PE.one)*p0*(PE.one+ -p0)*p3))
    (p0*(PE.one+ -p0)*(p1+p2+ -((PE.one+PE.one)*p3))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [w,L,R,C]) hc

theorem c111_external_bias (w L R : F) :
    -(w*L+(𝟙+ -w)*R) = -R+w*(R+ -L) := by
  have hc : polyCheck (-(p0*p1+(PE.one+ -p0)*p2)) (-p2+p0*(p2+ -p1)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [w,L,R]) hc

local notation "twoQ" => ((𝟙 : QStar) + 𝟙)
local notation "threeQ" => (twoQ + 𝟙)
local notation "fourQ" => (twoQ + twoQ)
local notation "sixQ" => (fourQ + twoQ)
local notation "eightQ" => (fourQ + fourQ)

local instance : DecidableEq QStar := decEqK

def c111DriftNumerator (n d : QStar) : QStar :=
  twoQ*n*(d + -n)*(twoQ*n + -d)

theorem c111_ensemble_mismatch :
    ((𝟙 : QStar) + 𝟙 + fourQ = sixQ) ∧ (threeQ + threeQ = sixQ) ∧
      (c111DriftNumerator 𝟙 𝟙 + c111DriftNumerator 𝟘 𝟙 = 𝟘) ∧
      ((c111DriftNumerator 𝟙 fourQ + c111DriftNumerator 𝟙 fourQ)*eightQ =
        -(threeQ*fourQ*fourQ*fourQ)) := by
  decide +kernel

theorem c111_ensemble_offdiag_cancel (a s : F) : a*s+a*(-s) = 𝟘 := by
  rw [mul_neg,add_neg_cancel]

theorem c111_interior_equilibrium (D Δ w : F) (hw : (𝟘 : F) < w)
    (hu : (𝟘 : F) < 𝟙 + -w) :
    c111Weight D Δ w = 𝟘 ↔ c111Slope D Δ w = 𝟘 := by
  have ht : (𝟘 : F) < two := by
    have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at h
    exact TreeR.lt_trans TreeR.zero_lt_one h
  have hp := TreeR.mul_pos (TreeR.mul_pos ht hw) hu
  constructor
  · intro h
    have h' := congrArg Neg.neg h
    change -(-(two*w*(𝟙+ -w)*c111Slope D Δ w)) = -(𝟘 : F) at h'
    rw [neg_neg,neg_zero] at h'
    exact TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hp) h'
  · intro h
    rw [c111Weight,h,mul_zero,neg_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c111Cayley
#print axioms LocalStar.Rootless.c111_cayley_changes
#print axioms LocalStar.Rootless.c111_cayley_monotone
#print axioms LocalStar.Rootless.c111Slope
#print axioms LocalStar.Rootless.c111Weight
#print axioms LocalStar.Rootless.c111_weight_center
#print axioms LocalStar.Rootless.c111_weight_rate
#print axioms LocalStar.Rootless.c111_energy_dissipation
#print axioms LocalStar.Rootless.c111_diagonal_hamiltonian_no_weight_change
#print axioms LocalStar.Rootless.c111_EliminateField
#print axioms LocalStar.Rootless.c111_GreenVariance
#print axioms LocalStar.Rootless.c111_external_bias
#print axioms LocalStar.Rootless.c111DriftNumerator
#print axioms LocalStar.Rootless.c111_ensemble_mismatch
#print axioms LocalStar.Rootless.c111_interior_equilibrium
#print axioms LocalStar.Rootless.c111_ensemble_offdiag_cancel
