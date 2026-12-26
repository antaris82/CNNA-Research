import Phase3_0263.NativeChord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric CNNA.NativePhaseLinear CNNA.NativePhaseCayley CNNA.NativePhaseCompare CNNA.NativePhaseLimit CNNA.NativePhaseTransfer
namespace LocalStar.Rootless.FixedChordLimit
open FixedPhaseRotor NativeChord StarCompression EdgeReturn FixedEdgeEntryLimit FixedEdgePhaseLimit
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "L" => TreeN.PathLE
local notation "t" => omegaRealTwo
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))
local notation "Conv" => TreeR.ConvergesTo

def mu (k m : TreeN) : F := ofQ (gain k m)
def turn (k m : TreeN) : C := rotor (mu k m)
def d (k m : TreeN) : F := chord (turn k m)
def weight (k m : TreeN) : F := r84C_sqrtR (rho k*rho m)
def delta (p : N) (k m : TreeN) (i : J k) : F :=
    r86C_haarDist p (block p k m (root p k i)) (root p k i)

theorem mu_bounds (k m : TreeN) (h : TreeN.PathLT k m) : 𝟘 ≤ mu k m ∧ mu k m ≤ 𝟙 := by
  obtain ⟨hp,hq⟩ := strict_gain k m h
  exact ⟨by rw [← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt hp),
    by rw [← ofQ_one]; exact ofQ_le_ofQ (TOField.le_of_lt hq)⟩

theorem turn_unit (k m : TreeN) (h : TreeN.PathLT k m) : r173RotationUnit (turn k m) :=
  rotor_unit _ (mu_bounds k m h).1 (mu_bounds k m h).2

theorem turn_im (k m : TreeN) (h : TreeN.PathLT k m) : 𝟘 ≤ (turn k m).2 := by
  have hb : 𝟘 ≤ 𝟙 + -(t*mu k m) := by
    apply c109_sub_nonneg_of_le
    change (𝟙+𝟙)*ofQ (gain k m) ≤ 𝟙
    rw [← ofQ_one,← ofQ_add,← ofQ_mul]
    exact ofQ_le_ofQ (TOField.le_of_lt (twice_lt_one k m h))
  have hi := c109_mul_nonneg omegaRealTwo_nonneg (r84C_sqrtR_nonneg (mu k m*(𝟙 + -mu k m)))
  change 𝟘 ≤ _ * _ + _ * _
  exact c109_add_nonneg (c109_mul_nonneg hi hb) (c109_mul_nonneg hb hi)

theorem d_square (k m : TreeN) (h : TreeN.PathLT k m) :
    d k m*d k m = (t*t)*(t*t)*(mu k m*(𝟙 + -mu k m)) := by
  unfold d
  rw [chord_square _ (turn_unit k m h)]
  unfold turn
  rw [rotor_real _ (mu_bounds k m h).1 (mu_bounds k m h).2,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  let a := PE.var o
  let b := PE.var (s o)
  exact polyCheck_sound (lookup [t,mu k m]) (show polyCheck (a*(a*a*a*(b*(PE.one + -b)))) ((a*a)*(a*a)*(b*(PE.one + -b))) = true from by decide +kernel)

theorem rho_nonneg (k : TreeN) : 𝟘 ≤ rho k := by
  unfold FixedEdgePhaseLimit.rho
  apply c109_sub_nonneg_of_le
  rw [← ofQ_one]
  apply ofQ_le_ofQ
  rw [← TOField.inv_one]
  apply TOField.inv_le_inv TOField.zero_lt_one
  rw [← TOField.natCast_one]
  exact TOField.natCast_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _))

theorem delta_factor (p : N) (k m : TreeN) (i : J k) (h : TreeN.PathLT k m) :
    delta p k m i = weight k m*d k m := by
  apply r83C_nonneg_square_root_unique
  · exact r86C_haarDist_nonneg _ _ _
  · exact c109_mul_nonneg (r84C_sqrtR_nonneg _) (chord_nonneg _)
  unfold delta weight
  rw [r86C_haarDist_square,FixedCarrierChordScale.chord_squared p k m i (TreeN.le_of_lt h)]
  rw [← r84C_idP (r84C_sqrtR (rho k*rho m)) (d k m),r84C_sqrtR_square _ (c109_mul_nonneg (rho_nonneg k) (rho_nonneg m)),d_square k m h]
  change (t*t)*(t*t)*((rho k*rho m)*(mu k m*(𝟙 + -mu k m))) =
    (rho k*rho m)*((t*t)*(t*t)*(mu k m*(𝟙 + -mu k m)))
  exact (mul_left_comm _ _ _)

theorem mu_limit (q w : TreeN → TreeN) (hq : Growing q) (hw : ∀ i, TreeN.PathLT (q i) (w i)) :
    Conv (fun i => mu (q i) (w i)) 𝟘 := by
  intro k
  obtain ⟨j,hj⟩ := inverse_width q hq k
  refine ⟨j,fun i hi => ?_⟩
  have h := (hj i hi).1
  rw [zero_add] at h
  rw [zero_add]
  have hb := gain_bound (q i) (w i) (hw i)
  have hc := ofQ_le_ofQ (TOField.le_of_lt hb.2)
  exact ⟨TreeR.le_trans hc h,c109_add_nonneg (mu_bounds _ _ (hw i)).1 (eps_nonnegR _)⟩

theorem d_limit (q w : TreeN → TreeN) (hq : Growing q) (hw : ∀ i, TreeN.PathLT (q i) (w i)) :
    Conv (fun i => d (q i) (w i)) 𝟘 := by
  have h := mu_limit q w hq hw
  have hn := TreeR.converges_neg h
  rw [neg_zero] at hn
  have hh := TreeR.converges_mul h (TreeR.converges_add (const 𝟙) hn)
  rw [add_zero,zero_mul] at hh
  have hs := TreeR.converges_mul (const ((t*t)*(t*t))) hh
  rw [mul_zero] at hs
  intro k
  obtain ⟨j,hj⟩ := hs (k+k)
  refine ⟨j,fun i hi => ?_⟩
  have h1 := (hj i hi).1
  change (t*t)*(t*t)*(mu (q i) (w i)*(𝟙 + -mu (q i) (w i))) ≤ 𝟘+ofQ (eps (K := QStar) (k+k)) at h1
  rw [zero_add,eps_add,ofQ_mul,← d_square _ _ (hw i)] at h1
  rw [zero_add]
  exact ⟨r67C_le_of_sq_le _ _ (eps_nonnegR k) h1,
    c109_add_nonneg (chord_nonneg _) (eps_nonnegR _)⟩

theorem rho_limit (q : TreeN → TreeN) (hq : Growing q) : Conv (fun i => rho (q i)) 𝟙 := by
  have hh := TreeR.converges_neg (inverse_width q hq)
  rw [neg_zero] at hh
  have h := TreeR.converges_add (const 𝟙) hh
  rw [add_zero] at h
  exact h

end LocalStar.Rootless.FixedChordLimit
