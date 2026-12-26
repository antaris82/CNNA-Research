import Phase3_0263.NativePhaseCayley

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley
namespace CNNA.NativePhaseCompare

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "P" => r240Powers
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))

def reference (x : F) (j : TreeN) : C := P (phase (x*E j)) (twoPow j)

theorem reference_unit (x : F) (j : TreeN) : r173RotationUnit (reference x j) := power_unit _ (phase_unit _) _

theorem eps_nonnegR (j : TreeN) : 𝟘 ≤ E j := by
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (eps_nonneg _)

theorem count_eps (j : TreeN) : count (twoPow j)*(E j) = 𝟙 := by
  unfold count
  rw [← ofQ_mul,natCast_twoPow_mul_eps,ofQ_one]

theorem count_scaled (x : F) (j : TreeN) : count (twoPow j)*(x*E j) = x := by
  rw [mul_left_comm,count_eps,mul_one]

theorem count_square_scaled (x : F) (j : TreeN) : count (twoPow j)*((x*E j)*(x*E j)) = x*x*E j := by
  rw [← mul_assoc,count_scaled,mul_assoc,← mul_assoc]

theorem count_abs_scaled (a b : F) (j : TreeN) :
    count (twoPow j)*absR (a*E j + -(b*E j)) = absR (a+ -b) := by
  rw [← neg_mul,← right_distrib,absR_mul_ofQ _ (eps_nonneg j),count_scaled]

theorem compare_reference (z : C) (hz : r173RotationUnit z) (n : TreeN) (a x : F)
    (ha : 𝟘 ≤ a) (hx : 𝟘 ≤ x) (j : TreeN) :
    dist (P z n) (reference x j) ≤ count n*dist z (tangent a) + t*(count n*(a*a)) +
      absR (count n*a + -x) + (x*x+t*((count n*a)*(count n*a)))*E j := by
  let c := a*E j
  let b := x*E j
  let m := twoPow j
  let u := phase c
  let v := phase b
  have hu : r173RotationUnit u := phase_unit c
  have hv : r173RotationUnit v := phase_unit b
  have hc : 𝟘 ≤ c := c109_mul_nonneg ha (eps_nonnegR j)
  have hb : 𝟘 ≤ b := c109_mul_nonneg hx (eps_nonnegR j)
  have h1 : dist z (P u m) ≤ dist z (tangent a)+t*(a*a) := by
    have he := power_phase_error c hc m
    have hmc : count m*c = a := count_scaled a j
    rw [hmc] at he
    apply TreeR.le_trans (dist_triangle z (tangent a) (P u m))
    rw [dist_symm (tangent a) (P u m)]
    exact TreeR.add_le_add_left _ he
  have h2 : dist (P u n) v ≤ t*((count n*c)*(count n*c))+absR (count n*c+ -b)+b*b := by
    have hlin := power_phase_error c hc n
    have hd := phase_defect b hb
    apply TreeR.le_trans (dist_triangle _ (tangent (count n*c)) _)
    have he := dist_triangle (tangent (count n*c)) (tangent b) v
    rw [tangent_dist,dist_symm (tangent b) v] at he
    rw [add_assoc]
    exact TreeR.add_le_add hlin (TreeR.le_trans he (TreeR.add_le_add_left _ hd))
  have hl := power_dist z (P u m) hz (power_unit u hu m) n
  have hr := power_dist (P u n) v (power_unit u hu n) hv m
  have he : P (P u m) n = P (P u n) m := by rw [← power_pow,← power_pow,TreeN.mul_comm]
  rw [he] at hl
  change dist (P z n) (P v m) ≤ _
  have hh := TreeR.le_trans (dist_triangle (P z n) (P (P u n) m) (P v m)) (TreeR.add_le_add hl hr)
  apply TreeR.le_trans hh
  have hleft := TreeR.mul_le_mul_of_nonneg_left (count_nonneg n) h1
  have hright := TreeR.mul_le_mul_of_nonneg_left (count_nonneg m) h2
  apply TreeR.le_trans (TreeR.add_le_add hleft hright)
  change count n*(dist z (tangent a)+t*(a*a)) + count (twoPow j)*(t*((count n*(a*E j))*(count n*(a*E j)))+absR (count n*(a*E j)+ -(x*E j))+(x*E j)*(x*E j)) ≤ _
  have hassoc : count n*(a*E j) = (count n*a)*E j := (mul_assoc _ _ _).symm
  rw [left_distrib,mul_left_comm (count n) t,left_distrib,left_distrib,mul_left_comm (count (twoPow j)) t,hassoc,count_square_scaled,count_abs_scaled,count_square_scaled]
  have he2 : count n*dist z (tangent a)+t*(count n*(a*a)) + (t*(((count n*a)*(count n*a))*E j)+absR (count n*a+ -x)+x*x*E j) =
      count n*dist z (tangent a)+t*(count n*(a*a))+absR (count n*a+ -x)+(x*x+t*((count n*a)*(count n*a)))*E j := by
    let p := PE.var o
    let q := PE.var (s o)
    let r := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let w := PE.var (s (s (s (s o))))
    let e := PE.var (s (s (s (s (s o)))))
    let k := PE.var (s (s (s (s (s (s o))))))
    exact polyCheck_sound (lookup [count n*dist z (tangent a),t*(count n*(a*a)),(count n*a)*(count n*a),absR (count n*a+ -x),x*x,E j,t]) (show polyCheck (p+q+(k*(r*e)+v+w*e)) (p+q+v+(w+k*r)*e) = true from by decide +kernel)
  rw [he2]
  exact TreeR.le_refl _

end CNNA.NativePhaseCompare
