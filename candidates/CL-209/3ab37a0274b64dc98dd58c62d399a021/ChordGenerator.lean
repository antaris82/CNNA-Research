import Phase3_0200.FoilNativeFlow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordGenerator
open PolyId
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffFoilAdjacentChart
local notation "a" => PE.var o
local notation "b" => PE.var (s o)
local notation "x" => PE.var (s (s o))
local notation "y" => PE.var (s (s (s o)))
local notation "two" => (PE.one+PE.one)
local notation "twoF" => ((𝟙 : F)+𝟙)

def tick (k : TreeN) : F := (ffFoilAdjacentCoord k).2 + (ffFoilAdjacentCoord k).2
def step (k : TreeN) : r173RotationCoord :=
  r173RotationMul (ffFoilAdjacentCoord k) (ffFoilAdjacentCoord k)

theorem actual_step (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v : F) :
    omegaHaarCompletion_responseIterate p (r249Base p k) (r249Deep p k (s k) [c])
      (s TreeN.one) (X p k c u v) =
    X p k c (r173RotationMul (step k) (u,v)).1 (r173RotationMul (step k) (u,v)).2 := by
  have h := ff_foil_adjacent_actual_iterate p k c (s TreeN.one) u v
  have hp : r240Powers (ffFoilAdjacentCoord k) (s TreeN.one) = step k := by
    rw [r240_power_succ,r240_power_one]
    rfl
  dsimp only at h
  rwa [hp] at h

private theorem real_defect (u v : F) (h : u*u+v*v=𝟙) :
    (u*u + -(v*v)) + -𝟙 = -(v*v+v*v) := by
  rw [← h]
  exact polyCheck_sound (ρ := lookup [u,v]) (show
    polyCheck ((a*a + -(b*b)) + -(a*a+b*b)) (-(b*b+b*b)) = true by decide +kernel)

private theorem square_factor (u v : F) (h : u*u+v*v=𝟙) :
    v*v + (u+𝟙)*(u+𝟙) = twoF*(u+𝟙) := by
  have hc : polyCheck (b*b+(a+PE.one)*(a+PE.one))
      ((a*a+b*b)+(a+a)+PE.one) = true := by decide +kernel
  have he : v*v+(u+𝟙)*(u+𝟙) = (u*u+v*v)+(u+u)+𝟙 := polyCheck_sound (ρ := lookup [u,v]) hc
  rw [he,h]
  exact polyCheck_sound (ρ := lookup [u]) (show
    polyCheck (PE.one+(a+a)+PE.one) (two*(a+PE.one)) = true by decide +kernel)

theorem chart_distance (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v r t : F) :
    E p (D p (X p k c u v) (X p k c r t)) =
      (u + -r)*(u + -r)+(v + -t)*(v + -t) := by
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    ff_foil_adjacent_chart_pair,ff_foil_adjacent_chart_pair,ff_foil_adjacent_chart_pair,
    ff_foil_adjacent_chart_pair]
  exact polyCheck_sound (ρ := lookup [u,v,r,t]) (show
    polyCheck ((a*a+b*b + -(a*x+b*y)) + -(x*a+y*b + -(x*x+y*y)))
      ((a + -x)*(a + -x)+(b + -y)*(b + -y)) = true by decide +kernel)

private theorem defect_coords (u v r t : F) (h : u*u+v*v=𝟙) :
    let A := (u*u + -(v*v))
    let C := v*u+u*v
    let d := v+v
    ((A*r + -(C*t)) + -(r+d*t))*((A*r + -(C*t)) + -(r+d*t)) +
    ((C*r + A*t) + -(t + -(d*r)))*((C*r + A*t) + -(t + -(d*r))) =
      (d*d)*(twoF*(u+𝟙))*(r*r+t*t) := by
  dsimp only
  have hx : (u*u + -(v*v))*r + -((v*u+u*v)*t) + -(r+(v+v)*t) =
      (u*u + -(v*v) + -𝟙)*r + -((v+v)*(u+𝟙)*t) :=
    polyCheck_sound (ρ := lookup [u,v,r,t]) (show
      polyCheck ((a*a + -(b*b))*x + -((b*a+a*b)*y) + -(x+(b+b)*y))
        ((a*a + -(b*b) + -PE.one)*x + -((b+b)*(a+PE.one)*y)) = true by decide +kernel)
  have hy : (v*u+u*v)*r + (u*u + -(v*v))*t + -(t + -((v+v)*r)) =
      (v+v)*(u+𝟙)*r + (u*u + -(v*v) + -𝟙)*t :=
    polyCheck_sound (ρ := lookup [u,v,r,t]) (show
      polyCheck ((b*a+a*b)*x + (a*a + -(b*b))*y + -(y + -((b+b)*x)))
        ((b+b)*(a+PE.one)*x + (a*a + -(b*b) + -PE.one)*y) = true by decide +kernel)
  rw [hx,hy,real_defect u v h]
  have hf : (-(v*v+v*v)*r + -((v+v)*(u+𝟙)*t))*(-(v*v+v*v)*r + -((v+v)*(u+𝟙)*t)) +
      ((v+v)*(u+𝟙)*r + -(v*v+v*v)*t)*((v+v)*(u+𝟙)*r + -(v*v+v*v)*t) =
      ((v+v)*(v+v))*(v*v+(u+𝟙)*(u+𝟙))*(r*r+t*t) :=
    polyCheck_sound (ρ := lookup [u,v,r,t]) (show
      polyCheck ((-(b*b+b*b)*x + -((b+b)*(a+PE.one)*y))*(-(b*b+b*b)*x + -((b+b)*(a+PE.one)*y)) +
      ((b+b)*(a+PE.one)*x + -(b*b+b*b)*y)*((b+b)*(a+PE.one)*x + -(b*b+b*b)*y))
      (((b+b)*(b+b))*(b*b+(a+PE.one)*(a+PE.one))*(x*x+y*y)) = true by decide +kernel)
  rw [hf,square_factor u v h]

theorem actual_tangent_defect (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v : F) :
    let h := tick k
    E p (D p (omegaHaarCompletion_responseIterate p (r249Base p k) (r249Deep p k (s k) [c])
      (s TreeN.one) (X p k c u v)) (X p k c (u+h*v) (v + -(h*u)))) =
      (h*h)*(twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v) := by
  dsimp only
  rw [actual_step,chart_distance]
  let q := ffFoilAdjacentCoord k
  have hu : q.1*q.1+q.2*q.2=𝟙 :=
    r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes k c)
  change _ = _
  have hd := defect_coords q.1 q.2 u v hu
  have ha : twoF*(q.1+𝟙) = twoF*twoF*ofQ (ffGapAdjacent k) := by
    change twoF*((twoF*ofQ (ffGapAdjacent k)+ -𝟙)+𝟙) = _
    exact polyCheck_sound (ρ := lookup [ofQ (ffGapAdjacent k)]) (show
      polyCheck (two*((two*a+ -PE.one)+PE.one)) (two*two*a) = true by decide +kernel)
  rw [ha] at hd
  exact hd

theorem scaled_tangent_defect (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v r : F)
    (hr : r*tick k = 𝟙) :
    let h := tick k
    E p (S p r (D p (omegaHaarCompletion_responseIterate p (r249Base p k)
      (r249Deep p k (s k) [c]) (s TreeN.one) (X p k c u v))
      (X p k c (u+h*v) (v + -(h*u))))) =
      (twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v) := by
  dsimp only
  rw [omegaHaarCompletion_energy_scale,actual_tangent_defect]
  have hf : (r*r)*((tick k*tick k)*(twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v)) =
      ((r*tick k)*(r*tick k))*((twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v)) :=
    polyCheck_sound (ρ := lookup [r,tick k,twoF*twoF*ofQ (ffGapAdjacent k),u*u+v*v]) (show
      polyCheck ((a*a)*((b*b)*x*y)) (((a*b)*(a*b))*(x*y)) = true by decide +kernel)
  rw [hf,hr,mul_one,one_mul]

def fourQ : QStar := (𝟙+𝟙)*(𝟙+𝟙)
def reciprocalTick (k : TreeN) : F := ofQ (inv fourQ)*ffFoilAdjacentNormalizer k

theorem reciprocal_tick (k : TreeN) (c : Child (r248Arity k)) :
    reciprocalTick k * tick k = 𝟙 := by
  let n := ffFoilAdjacentNormalizer k
  let g := (𝟙 + -ofQ (ffGapAdjacent k))*ofQ (ffGapAdjacent k)
  let r := ofQ (inv fourQ)
  have h : (n*n)*g = 𝟙 := ff_foil_adjacent_normalizes k c
  have hf : r*(twoF*twoF) = 𝟙 := by
    change ofQ (inv fourQ)*(twoF*twoF) = _
    have he : twoF*twoF = ofQ fourQ := by
      unfold fourQ
      rw [ofQ_mul,ofQ_add,ofQ_one]
    have ht : (𝟘 : QStar) < 𝟙+𝟙 := TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right TOField.zero_le_one)
    have hn : fourQ ≠ 𝟘 := LocalStar.ne_zero_of_pos (TOField.mul_pos ht ht)
    rw [he,← ofQ_mul,inv_mul_cancel' hn,ofQ_one]
  change (r*n)*(twoF*(n*g)+twoF*(n*g)) = _
  have hp : (r*n)*(twoF*(n*g)+twoF*(n*g)) =
      (r*(twoF*twoF))*((n*n)*g) :=
    polyCheck_sound (ρ := lookup [r,n,g]) (show
      polyCheck ((a*b)*(two*(b*x)+two*(b*x))) ((a*(two*two))*((b*b)*x)) = true by decide +kernel)
  rw [hp,hf,h,one_mul]

theorem generator_error (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v : F) :
    let h := tick k
    E p (S p (reciprocalTick k) (D p (omegaHaarCompletion_responseIterate p (r249Base p k)
      (r249Deep p k (s k) [c]) (s TreeN.one) (X p k c u v))
      (X p k c (u+h*v) (v + -(h*u))))) =
      (twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v) :=
  scaled_tangent_defect p k c u v _ (reciprocal_tick k c)

theorem generator_error_bound (p : N) (k : TreeN) (c : Child (r248Arity k))
    (u v : F) :
    let h := tick k
    E p (S p (reciprocalTick k) (D p (omegaHaarCompletion_responseIterate p (r249Base p k)
      (r249Deep p k (s k) [c]) (s TreeN.one) (X p k c u v))
      (X p k c (u+h*v) (v + -(h*u))))) ≤
      (twoF*twoF*ofQ (inv (r249P k)*inv (r249P k)))*(u*u+v*v) := by
  dsimp only
  rw [generator_error]
  have hu : (𝟘 : F) ≤ u*u+v*v := by
    rw [← ff_foil_adjacent_chart_pair p k c u v u v,omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg p _
  have hf : (𝟘 : F) ≤ twoF*twoF := r84C_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  rw [mul_comm _ (u*u+v*v),mul_comm _ (u*u+v*v)]
  exact TreeR.mul_le_mul_of_nonneg_left hu
    (TreeR.mul_le_mul_of_nonneg_left hf (ofQ_le_ofQ (ff_gap_adjacent_le_inv_square k)))

def doubleResponse (p : N) (k : TreeN) (c : Child (r248Arity k)) (v : H p) : H p :=
  omegaHaarCompletion_responseIterate p (r249Base p k) (r249Deep p k (s k) [c])
    (s TreeN.one) v

theorem quotient_difference (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v r : F) :
    D p (S p r (D p (doubleResponse p k c (X p k c u v)) (X p k c u v)))
      (S p (-(r*tick k)) (ffFoilAdjacentJ p k c (X p k c u v))) =
    S p r (D p (doubleResponse p k c (X p k c u v))
      (X p k c (u+tick k*v) (v + -(tick k*u)))) := by
  rw [ff_foil_adjacent_chart_complex]
  apply omegaHaarCompletion_pair_ext
  intro z
  rw [omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right]
  let w := r249Eta p k [c]
  let j := ffFoilAdjacentJ p k c w
  let h := tick k
  let m := B p z (doubleResponse p k c (X p k c u v))
  change r*(m + -B p z (omegaHaarCompletion_add p (S p u w) (S p v j))) +
    -((-(r*h))*B p z (omegaHaarCompletion_add p (S p (-v) w) (S p u j))) =
      r*(m + -B p z (omegaHaarCompletion_add p (S p (u+h*v) w) (S p (v + -(h*u)) j)))
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
  let p0 := PE.var (s (s (s (s o))))
  let p1 := PE.var (s (s (s (s (s o)))))
  let p2 := PE.var (s (s (s (s (s (s o))))))
  have hc : polyCheck
    (a*(b + -(x*p1 + y*p2)) + -((-(a*p0))*((-y)*p1+x*p2)))
    (a*(b + -((x+p0*y)*p1+(y + -(p0*x))*p2))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [r,m,u,v,h,B p z w,B p z j]) hc

theorem reference_generator_exact (p : N) (k : TreeN) (c : Child (r248Arity k))
    (u v r : F) :
    E p (D p (S p r (D p (doubleResponse p k c (X p k c u v)) (X p k c u v)))
      (S p (-(r*tick k)) (ffFoilAdjacentJ p k c (X p k c u v)))) =
      ((r*tick k)*(r*tick k))*(twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v) := by
  rw [quotient_difference,omegaHaarCompletion_energy_scale]
  unfold doubleResponse
  rw [actual_tangent_defect]
  exact polyCheck_sound (ρ := lookup [r,tick k,twoF*twoF*ofQ (ffGapAdjacent k),u*u+v*v]) (show
      polyCheck ((a*a)*((b*b)*x*y)) ((a*b)*(a*b)*x*y) = true by decide +kernel)

theorem intrinsic_generator_exact (p : N) (k : TreeN) (c : Child (r248Arity k)) (u v : F) :
    E p (D p (S p (reciprocalTick k) (D p (doubleResponse p k c (X p k c u v)) (X p k c u v)))
      (S p (-𝟙) (ffFoilAdjacentJ p k c (X p k c u v)))) =
      (twoF*twoF*ofQ (ffGapAdjacent k))*(u*u+v*v) := by
  have h := reference_generator_exact p k c u v (reciprocalTick k)
  rw [reciprocal_tick k c,mul_one,one_mul] at h
  exact h

theorem tick_square (k : TreeN) (c : Child (r248Arity k)) :
    tick k*tick k = (twoF*twoF)*(twoF*twoF)*ofQ (ffAngleEnergyQ (ffGapAdjacent k)) := by
  let q := ffFoilAdjacentCoord k
  let l := ofQ (ffGapAdjacent k)
  have hq : q.1*q.1+q.2*q.2=𝟙 :=
    r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes k c)
  have hq2 : q.2*q.2=𝟙 + -(q.1*q.1) := by
    rw [← hq]
    exact polyCheck_sound (ρ := lookup [q.1,q.2]) (show
      polyCheck (b*b) ((a*a+b*b)+ -(a*a)) = true by decide +kernel)
  have h : (q.2+q.2)*(q.2+q.2) = twoF*twoF*(q.2*q.2) :=
    polyCheck_sound (ρ := lookup [q.2]) (show
      polyCheck ((a+a)*(a+a)) (two*two*(a*a)) = true by decide +kernel)
  change (q.2+q.2)*(q.2+q.2) = _
  rw [h,hq2]
  have hg : ofQ (ffAngleEnergyQ (ffGapAdjacent k)) = (𝟙 + -l)*l := by
    unfold ffAngleEnergyQ
    rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
  rw [hg]
  change twoF*twoF*(𝟙 + -((twoF*l + -𝟙)*(twoF*l + -𝟙))) =
     (twoF*twoF)*(twoF*twoF)*((𝟙 + -l)*l)
  exact polyCheck_sound (ρ := lookup [l]) (show
    polyCheck (two*two*(PE.one + -((two*a+ -PE.one)*(two*a+ -PE.one))))
      ((two*two)*(two*two)*((PE.one + -a)*a)) = true by decide +kernel)

theorem tick_nonneg (k : TreeN) (c : Child (r248Arity k)) : (𝟘 : F) ≤ tick k := by
  have h := p3cy_adjacent_angle_strict k c
  change (𝟘 : QStar) < ffGapAdjacent k ∧ ffGapAdjacent k < 𝟙 at h
  have h₁ : (𝟘 : F) ≤ ofQ (ffGapAdjacent k) := ofQ_le_ofQ (TOField.le_of_lt h.1)
  have h₂ : (𝟘 : F) ≤ 𝟙 + -ofQ (ffGapAdjacent k) := by
    rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_zero]
    exact ofQ_le_ofQ (TOField.sub_nonneg_of_le (TOField.le_of_lt h.2))
  let z := twoF*(ffFoilAdjacentNormalizer k*((𝟙 + -ofQ (ffGapAdjacent k))*ofQ (ffGapAdjacent k)))
  have hz : (𝟘 : F) ≤ z := r84C_mul_nonneg omegaRealTwo_nonneg
    (r84C_mul_nonneg (r84C_sqrtR_nonneg _) (r84C_mul_nonneg h₂ h₁))
  change (𝟘 : F) ≤ z+z
  have hh := TreeR.add_le_add hz hz
  rwa [zero_add] at hh

theorem tick_pos (k : TreeN) (c : Child (r248Arity k)) : (𝟘 : F) < tick k := by
  have h := reciprocal_tick k c
  have hp : (𝟘 : F) < reciprocalTick k * tick k := by rw [h]; exact TreeR.zero_lt_one
  have ha : RApart (tick k) 𝟘 := TreeR.apart_of_apart_mul_right (Or.inr hp)
  cases ha with
  | inl hn => exact False.elim (TreeR.not_lt_of_le (tick_nonneg k c) hn)
  | inr hpos => exact hpos

end LocalStar.Rootless.ChordGenerator
