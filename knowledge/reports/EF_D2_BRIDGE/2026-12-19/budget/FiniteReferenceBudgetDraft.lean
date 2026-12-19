import Phase3_0212.C109Main
import ReferenceIncrementDraft
import NativeClosedReturnDraft

open CSR CRing TField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ClosedReturn CNNA.PaperFNativeSampling
namespace CNNA.FiniteReferenceBudget

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def axis (b j : TreeN) := r240Powers (c109Q b) j
def value (b j : TreeN) : F := (axis b j).2 * (axis b j).2
def delta (b j : TreeN) : F := value b (s j) + -value b j
def rate (b : TreeN) : F :=
  (cl104A b * cl104A b) * ((cl104Beta b * cl104Beta b) * (cl104Beta b * cl104Beta b))

private theorem axis_unit (b j : TreeN) : r173RotationUnit (axis b j) :=
  c106_power_unit _ (r173Rotation_mul_unit _ _ (cl104_unit b) (cl104_unit b)) j

private theorem axis_step (b j : TreeN) :
    axis b (s j) = M (cl104A b, cl104Beta b) (axis b j) := rfl

theorem signed_increment (b j : TreeN) :
    let mid := M (ffFoilAdjacentCoord b) (axis b j)
    delta b j = -(cl104Beta b * -((𝟙+𝟙)*(mid.1*mid.2))) := by
  have he : axis b (s j) = M (ffFoilAdjacentCoord b)
      (M (ffFoilAdjacentCoord b) (axis b j)) := r173Rotation_mul_assoc _ _ _
  unfold delta value
  rw [he]
  exact PaperFReference.cl104_reference_midpoint_increment b _ _

def reference (b j : TreeN) :=
  M (r240Powers (ffFoilAdjacentCoord b) (c109Dbl j))
    (r84C_sqrtR c109Half, -(r84C_sqrtR c109Half))

theorem reference_left (g : FFLateralSite) (hg : g.arity = o)
    (b j f n : TreeN) (c : Child (r248Arity b)) :
    let p := ffFoilFeederAnchor g
    let u := reference b j
    omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false)
      (c109State g b f n c u.1 u.2)) = value b j := by
  dsimp only
  rw [(c109_feeder_register_energies g hg b f n c _ _).1]
  let r := r84C_sqrtR c109Half
  have hr : r*r = c109Half := r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos)
  unfold reference
  rw [c109_dbl_powers]
  let x := (axis b j).1
  let y := (axis b j).2
  change (x*r + -(y*(-r)) + (y*r + x*(-r))) * (x*r + -(y*(-r)) + (y*r + x*(-r))) * c109Half = y*y
  have es : x*r + -(y*(-r)) + (y*r + x*(-r)) = y*r+y*r := by
    rw [mul_neg,neg_neg,mul_neg,add_comm (y*r) (-(x*r)),add_add_add_comm,add_neg_cancel,zero_add]
  rw [es, mul_assoc _ _ c109Half, right_distrib _ _ c109Half, ← left_distrib (y*r) c109Half c109Half, c109_half_double, mul_one, right_distrib,
      mul_mul_mul_comm y r y r, hr, ← left_distrib,c109_half_double,mul_one]

def rationalRead (b j : TreeN) : QStar := 𝟙 + -(c109Rho b j * c109Rho b j)
theorem rational_value (b j : TreeN) : ofQ (rationalRead b j) = value b j := by
  have h := c109_power_first_rational b ⟨o, TreeN.zero_lt_succ _⟩ (c109Dbl j)
  rw [c109_dbl_powers] at h
  have hu : (axis b j).1 * (axis b j).1 + value b j = 𝟙 := axis_unit b j
  change (axis b j).1 = ofQ (c109Rho b j) at h
  rw [rationalRead,ofQ_add,ofQ_one,ofQ_neg,ofQ_mul,← h,← hu,c109_add_neg_cancel_left]

def positive (b j : TreeN) : F :=
  let d := rationalRead b (s j) + -(rationalRead b j)
  if d < 𝟘 then 𝟘 else ofQ d

theorem positive_spec (b j : TreeN) :
    (positive b j = 𝟘 ∧ delta b j ≤ 𝟘) ∨
    (positive b j = delta b j ∧ 𝟘 ≤ delta b j) := by
  have he : delta b j = ofQ (rationalRead b (s j) + -(rationalRead b j)) := by
    rw [ofQ_add,ofQ_neg,rational_value,rational_value,delta]
  rw [he]
  unfold positive
  dsimp only
  split
  · next h =>
      have hn := TreeR.ofQ_le_ofQ (TOField.le_of_lt h)
      rw [ofQ_zero] at hn
      exact Or.inl ⟨rfl,hn⟩
  · next h =>
      have hn := TreeR.ofQ_le_ofQ (TOField.le_of_not_lt h)
      rw [ofQ_zero] at hn
      exact Or.inr ⟨rfl,hn⟩

private theorem square_pair (a b x y : F) (hu : a*a + b*b = 𝟙) (hv : x*x+y*y = 𝟙) :
    let l := y*y + -((a*y + -(b*x))*(a*y + -(b*x)))
    let r := (b*x+a*y)*(b*x+a*y) + -(y*y)
    let k := (a*a)*((b*b)*(b*b))
    k+k ≤ l*l+r*r := by
  let X := x*x + -(y*y)
  let Y := x*y + x*y
  let A := PE.var o
  let B := PE.var (s o)
  let C := PE.var (s (s o))
  let D := PE.var (s (s (s o)))
  have ht : X*X + Y*Y = 𝟙 := by
    have e : X*X + Y*Y = (x*x+y*y)*(x*x+y*y) :=
      polyCheck_sound (lookup [x,y]) (show polyCheck
        ((A*A + -(B*B))*(A*A + -(B*B))+(A*B+A*B)*(A*B+A*B))
        ((A*A+B*B)*(A*A+B*B)) = true from by decide +kernel)
    rw [e,hv,one_mul]
  let q := (a*a)*(Y*Y)+(b*b)*(X*X)
  have he : q*(a*a+b*b) = ((a*a)*(b*b))*(X*X+Y*Y) +
      ((a*a*Y)*(a*a*Y)+(b*b*X)*(b*b*X)) :=
    polyCheck_sound (lookup [a,b,X,Y]) (show polyCheck
      ((A*A*(D*D)+B*B*(C*C))*(A*A+B*B))
      ((A*A*(B*B))*(C*C+D*D)+((A*A*D)*(A*A*D)+(B*B*C)*(B*B*C))) = true from by decide +kernel)
  rw [hu,ht,mul_one,mul_one] at he
  have hq : (a*a)*(b*b) ≤ q := by
    have hp := TreeR.add_le_add_left ((a*a)*(b*b))
      (c109_add_nonneg (c109_mul_self_nonneg (a*a*Y)) (c109_mul_self_nonneg (b*b*X)))
    rwa [add_zero,←he] at hp
  have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg b) hq
  rw [mul_comm (b*b) ((a*a)*(b*b)),mul_assoc (a*a)] at hh
  let u := (a*a+b*b)*(y*y)
  let L := D*D*(A*A+B*B) + -((A*D + -(B*C))*(A*D + -(B*C)))
  let R := (B*C+A*D)*(B*C+A*D) + -(D*D*(A*A+B*B))
  let W := (B*B)*(A*A*((C*D+C*D)*(C*D+C*D))+B*B*((C*C + -(D*D))*(C*C + -(D*D))))
  have e : (u + -((a*y + -(b*x))*(a*y + -(b*x))))*(u + -((a*y + -(b*x))*(a*y + -(b*x)))) +
      ((b*x+a*y)*(b*x+a*y) + -u)*((b*x+a*y)*(b*x+a*y) + -u) = (b*b)*q+(b*b)*q := by
    unfold u
    rw [mul_comm (a*a+b*b)]
    exact polyCheck_sound (lookup [a,b,x,y]) (show polyCheck (L*L+R*R) (W+W) = true from by decide +kernel)
  unfold u at e
  rw [hu,one_mul] at e
  dsimp only
  rw [e]
  exact TreeR.add_le_add hh hh

theorem pair_bound (b j : TreeN) :
    rate b + rate b ≤ delta b j * delta b j + delta b (s j) * delta b (s j) := by
  let a := cl104A b
  let q := cl104Beta b
  let x := (axis b (s j)).1
  let y := (axis b (s j)).2
  have hu : a*a+q*q = 𝟙 := (add_comm _ _).trans (cl104_beta_sq b)
  have hb : a*y + -(q*x) = (axis b j).2 := by
    let r := (axis b j).1
    let t := (axis b j).2
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let D := PE.var (s (s (s o)))
    have he : a*(q*r+a*t) + -(q*(a*r + -(q*t))) = (a*a+q*q)*t :=
      polyCheck_sound (lookup [a,q,r,t]) (show polyCheck
        (A*(B*C+A*D) + -(B*(A*C + -(B*D)))) ((A*A+B*B)*D) = true from by decide +kernel)
    rw [hu,one_mul] at he
    exact he
  have hi := square_pair a q x y hu (axis_unit b (s j))
  dsimp only at hi
  rw [hb] at hi
  exact hi

private theorem value_bounds (b j : TreeN) : 𝟘 ≤ value b j ∧ value b j ≤ 𝟙 := by
  have hh := TreeR.add_le_add_right (value b j) (c109_mul_self_nonneg (axis b j).1)
  rw [zero_add, show (axis b j).1*(axis b j).1 + value b j = 𝟙 from axis_unit b j] at hh
  exact ⟨c109_mul_self_nonneg _,hh⟩

private theorem payment_step (b j : TreeN) (p : F) (hp : 𝟘 ≤ p) (hd : delta b j ≤ p) :
    delta b j * delta b j + value b (s j) ≤ (p+p) + value b j := by
  have hl : 𝟘 ≤ 𝟙+delta b j := by
    have hh := c109_add_nonneg (value_bounds b (s j)).1
      (c109_sub_nonneg_of_le (value_bounds b j).2)
    rwa [← add_assoc,add_comm (value b (s j)),add_assoc] at hh
  have hr : delta b j ≤ 𝟙 := by
    have hh := TreeR.add_le_add (value_bounds b (s j)).2
      (TreeR.neg_le_neg (value_bounds b j).1)
    rwa [neg_zero,add_zero] at hh
  have h₁ := TreeR.mul_le_mul_of_nonneg_left hl hd
  have h₂ := TreeR.mul_le_mul_of_nonneg_left hp (TreeR.add_le_add_left 𝟙 hr)
  rw [mul_comm p (𝟙+delta b j),left_distrib p 𝟙 𝟙,mul_one] at h₂
  have hx := TreeR.add_le_add_right (value b j) (TreeR.le_trans h₁ h₂)
  rw [right_distrib,one_mul,add_comm (delta b j),add_assoc] at hx
  have hh : delta b j + value b j = value b (s j) := by
    rw [delta,add_assoc,neg_add_cancel,add_zero]
  rwa [hh] at hx

def running (m : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _ :: j => running m j + m j

private theorem extend (b j : TreeN) (m : TreeN → F)
    (hp : ∀ i, 𝟘 ≤ m i) (hd : ∀ i, delta b i ≤ m i)
    (u : F) (ih : u + value b j ≤ running m j + running m j) :
    (u + delta b j*delta b j) + value b (s j) ≤ running m (s j) + running m (s j) := by
  have hh := TreeR.add_le_add_left u (payment_step b j (m j) (hp j) (hd j))
  rw [add_comm (m j+m j),← add_assoc u (value b j)] at hh
  have he := TreeR.le_trans hh (TreeR.add_le_add_right (m j+m j) ih)
  rw [← add_assoc,add_add_add_comm] at he
  exact he

theorem majorant_bound (b : TreeN) (m : TreeN → F)
    (hp : ∀ i, 𝟘 ≤ m i) (hd : ∀ i, delta b i ≤ m i) (n : TreeN) :
    rate b * natR n ≤ running m (c109Dbl n) := by
  have aux (k : TreeN) :
      (rate b * natR k + rate b * natR k) + value b (c109Dbl k) ≤
        running m (c109Dbl k) + running m (c109Dbl k) := by
    induction k with
    | nil =>
      change (rate b * natR o + rate b * natR o) + (𝟘:F)*𝟘 ≤ (𝟘:F)+𝟘
      rw [natR_zero,mul_zero,mul_zero,add_zero]
      exact TreeR.le_refl _
    | cons t k ih =>
      cases t
      let j := c109Dbl k
      let a := rate b * natR k
      have hh := extend b (s j) m hp hd _ (extend b j m hp hd _ ih)
      rw [add_assoc (a+a)] at hh
      have hx := TreeR.add_le_add_right (value b (s (s j)))
        (TreeR.add_le_add_left (a+a) (pair_bound b j))
      have he := TreeR.le_trans hx hh
      rw [add_add_add_comm a a] at he
      change (rate b * natR (s k) + rate b * natR (s k)) + _ ≤ _
      rw [← TreeN.add_one k,natR_add,natR_one,left_distrib,mul_one]
      exact he
  have hx := TreeR.add_le_add_left (rate b*natR n+rate b*natR n) (value_bounds b (c109Dbl n)).1
  rw [add_zero] at hx
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
    (TreeR.le_trans hx (aux n))
  rw [left_distrib,left_distrib,← right_distrib,← right_distrib,c109_half_double,one_mul,one_mul] at hh
  exact hh

theorem positive_bound (b n : TreeN) :
    rate b * natR n ≤ running (positive b) (c109Dbl n) := by
  apply majorant_bound
  · intro j
    rcases positive_spec b j with ⟨he,_⟩|⟨he,hp⟩
    · rw [he]; exact TreeR.le_refl _
    · rwa [he]
  · intro j
    rcases positive_spec b j with ⟨he,hd⟩|⟨he,_⟩
    · rwa [he]
    · rw [he]; exact TreeR.le_refl _

theorem rate_pos (b : TreeN) : 𝟘 < rate b := by
  have ha := native_outlet_amplitude_pos b
  have hq : (𝟘:F) < cl104Beta b * cl104Beta b := by
    rw [cl104_beta_sq_rational,← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
  exact TreeR.mul_pos (TreeR.mul_pos ha ha) (TreeR.mul_pos hq hq)

/-- The prefix depends on the arity, gain and budget, independently of any output schedule. -/
theorem finite_excess (b : TreeN) (gain budget : F) (hg : 𝟘 < gain) :
    ∃ n : TreeN, budget < gain * running (positive b) (c109Dbl n) := by
  have hc := TreeR.mul_pos hg (rate_pos b)
  obtain ⟨r,hr⟩ := TreeR.exists_inv_of_apart (Or.inr hc)
  obtain ⟨n,hn⟩ := TreeR.archimedean (r*budget)
  have he := TreeR.mul_lt_mul_of_pos_left hc hn
  rw [← mul_assoc,hr,one_mul,mul_assoc] at he
  exact ⟨n, TreeR.lt_of_lt_of_le he
    (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hg) (positive_bound b n))⟩

/-- A prefix ledger forbids supplying the requested amount on every tick. -/
theorem no_budget (b : TreeN) (gain budget : F) (hg : 𝟘 < gain)
    (paid : TreeN → F) (bounded : ∀ n, running paid n ≤ budget) :
    ∃ n, running paid (c109Dbl n) < gain * running (positive b) (c109Dbl n) := by
  obtain ⟨n,h⟩ := finite_excess b gain budget hg
  exact ⟨n, TreeR.lt_of_le_of_lt (bounded _) h⟩

theorem closed_return_excess (b : TreeN) (gain : F) (hg : 𝟘 < gain)
    (p : OmegaNode o) (c : CNNA.PaperFO6Concurrent.Ports) (d : TreeN)
    (z : OmegaHaarNamedEnergyCompletion p) (hz : clean p c z) :
    ∃ n, emitted p c d z (c109Dbl n) < gain * running (positive b) (c109Dbl n) := by
  obtain ⟨n,hn⟩ := finite_excess b gain (activeEnergy p c z) hg
  let k := c109Dbl n
  let w := UnaryPath.iterate (round p c d) k z
  have hnz : 𝟘 ≤ activeEnergy p c w := c109_add_nonneg
    (c109_mul_self_nonneg (bank p c w)) (c109_mul_self_nonneg (record p c w))
  have hh := TreeR.add_le_add_right (emitted p c d z k) hnz
  rw [zero_add,show activeEnergy p c w + emitted p c d z k = activeEnergy p c z from
    orbit_ledger p c d z hz k] at hh
  exact ⟨n,TreeR.lt_of_le_of_lt hh hn⟩

theorem closed_return_no_payment (b : TreeN) (gain : F) (hg : 𝟘 < gain)
    (p : OmegaNode o) (c : CNNA.PaperFO6Concurrent.Ports) (d : TreeN)
    (z : OmegaHaarNamedEnergyCompletion p) (hz : clean p c z) :
    ¬ ∀ j, gain * positive b j ≤
      fresh p c (UnaryPath.iterate (round p c d) (s j) z) *
      fresh p c (UnaryPath.iterate (round p c d) (s j) z) := by
  intro pay
  have h (k : TreeN) : gain * running (positive b) k ≤ emitted p c d z k := by
    induction k with
    | nil =>
      change gain * 𝟘 ≤ 𝟘
      rw [mul_zero]
      exact TreeR.le_refl _
    | cons t j ih =>
      cases t
      change gain * (running (positive b) j + positive b j) ≤ _
      rw [left_distrib]
      exact TreeR.add_le_add ih (pay j)
  obtain ⟨n,hn⟩ := closed_return_excess b gain hg p c d z hz
  exact TreeR.not_lt_of_le (h _) hn

end CNNA.FiniteReferenceBudget
