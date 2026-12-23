import FrontDistance
import Phase3_0250.CL160NativeOutletLimit

/-!
The first nonzero cell need not trigger a device of fixed positive sensitivity.
Compute the joint weight of both leading cells for the two identical native coins.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.PaperEFront

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "W" => r173RotationNorm
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Zₙ" => TreeZ.ofN
local notation "ρ" => nativeOutletSurvival
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site) (T : H p → H p)

def edgeWeight (j : TreeZ) (n : TreeN) : F :=
    W (pulse p c T j U (s n) (Zₙ (s n))) + W (pulse p c T j U (s n) (-Zₙ (s n)))

private theorem gain_weight (r x y : F) (n : TreeN) :
    gain r x n*gain r x n + gain r y n*gain r y n =
        cl104Pow r (n+n)*(x*x+y*y) := by
    induction n with
    | nil =>
      change x*x+y*y = 𝟙*(x*x+y*y)
      rw [one_mul]
    | cons hd n ih =>
      cases hd
      change (r*gain r x n)*(r*gain r x n)+(r*gain r y n)*(r*gain r y n) =
        cl104Pow r (s n+s n)*(x*x+y*y)
      rw [mul_mul_mul_comm r (gain r x n) r,mul_mul_mul_comm r (gain r y n) r,
          ← left_distrib,ih,TreeN.succ_add,TreeN.add_succ,cl104_pow_succ,cl104_pow_succ]
      simp only [mul_assoc]

variable {p c T} {R : H p → H p} {b : TreeN} (hh : Native p c (coin b) (coin b) T R)
include hh

/-- At distance n+1 the two nonzero leading cells together have weight ρ^(2n+1).
This is a norm on the cell pair, not a click probability. -/
theorem attenuation (j : TreeZ) (n : TreeN) :
    edgeWeight p c T j n = cl104Pow (ρ b) (s (n+n)) := by
    rw [edgeWeight,(fronts hh j U n).1,(fronts hh j U n).2,r173Rotation_mul_one]
    simp only [r173RotationNorm,zero_mul,add_zero,zero_add]
    let r := (coin b).1
    let x := (coin b).2
    have hu : r*r+x*x = 𝟙 := coin_unit b
    have he : (r*r)*(r*r)+(r*x)*(r*x) = r*r := by
      rw [mul_mul_mul_comm r x r x,← left_distrib,hu,mul_one]
    rw [gain_weight,he,cl104_pow_succ,mul_comm]
    rfl

omit hh in
theorem binary_attenuation {T R : H p → H p} (h₀ : Native p c (coin o) (coin o) T R)
    (j : TreeZ) (n : TreeN) :
    edgeWeight p c T j n =
      cl104Pow (ofQ (eps (K := QStar) (s (s TreeN.one)+s (s TreeN.one)))) (s (n+n)) := by
    rw [attenuation h₀,smallest_survival]

theorem edge_limit (j : TreeZ) : ConvergesTo (edgeWeight p c T j) 𝟘 := by
    intro k
    obtain ⟨m,hm⟩ := fixed_tail_limit b k
    refine ⟨m,?_⟩
    intro n hn
    rw [attenuation hh]
    exact hm _ (TreeN.le_trans hn
      (TreeN.le_trans (TreeN.le_add n n) (TreeN.le_of_lt (TreeN.lt_succ_self _))))

theorem below_sensitivity (j : TreeZ) (t : F) (ht : 𝟘 < t) :
    ∃ m, ∀ n, m ≤ₚ n → edgeWeight p c T j n < t := by
    obtain ⟨w,hw,hw'⟩ := TreeR.exists_rat_between ht
    rw [← ofQ_zero] at hw
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hw)
    obtain ⟨m,hm⟩ := edge_limit hh j k
    refine ⟨m,?_⟩
    intro n hn
    have he := (hm n hn).1
    rw [zero_add] at he
    exact TreeR.lt_of_le_of_lt he (TreeR.lt_trans (ofQ_lt_ofQ hk) hw')

omit hh in
private theorem weight_nonneg (q : C) : 𝟘 ≤ W q := by
    have he := TreeR.add_le_add (c109_mul_self_nonneg q.1) (c109_mul_self_nonneg q.2)
    rw [add_zero] at he
    exact he

/-- Each outgoing cell at its exact first arrival is eventually below its own
strictly positive threshold. This concerns instantaneous weights only. -/
theorem both_below (j : TreeZ) (a d : F) (ha : 𝟘 < a) (hd : 𝟘 < d) :
    ∃ m, ∀ n, m ≤ₚ n →
      W (pulse p c T j U (s n) (Zₙ (s n))) < a ∧
      W (pulse p c T j U (s n) (-Zₙ (s n))) < d := by
    obtain ⟨m,hm⟩ := below_sensitivity hh j a ha
    obtain ⟨k,hk⟩ := below_sensitivity hh j d hd
    refine ⟨TreeN.maxN m k,?_⟩
    intro n hn
    let x := pulse p c T j U (s n) (Zₙ (s n))
    let y := pulse p c T j U (s n) (-Zₙ (s n))
    have ea := TreeR.add_le_add_left (W x) (weight_nonneg y)
    have ed := TreeR.add_le_add_right (W y) (weight_nonneg x)
    rw [add_zero] at ea
    rw [zero_add] at ed
    exact ⟨TreeR.lt_of_le_of_lt ea (hm n (TreeN.le_trans (TreeN.le_maxN_left _ _) hn)),
           TreeR.lt_of_le_of_lt ed (hk n (TreeN.le_trans (TreeN.le_maxN_right _ _) hn))⟩

end CNNA.PaperEFront
