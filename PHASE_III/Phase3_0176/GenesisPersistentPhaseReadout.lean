import Phase3_0172.GenesisLateralCapture
import Phase3_0173.GenesisLateralCaptureLaws

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "En" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "U" => ffLateralLimit
local notation "I" => cnnaMemory_iter
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

abbrev ffPhaseOutput (g : FFLateralSite) := ffBufferRead g.node g.arity g.out
abbrev ffPhaseInlet (g : FFLateralSite) := ffBufferRead g.node g.arity g.inlet
local notation "C" => ffPhaseOutput
local notation "F" => ffPhaseInlet

def ffPersistentPhaseInput (p : N) (g : FFLateralSite) (t : TreeR QStar) : H p :=
  A p (Y p g TreeN.one) (S p t (Y p g o))

def ffPersistentPhasePacket (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) : H p :=
  A p (X p g n) (S p t (X p g (s n)))

private theorem scale_zero_vec (p : N) (t : TreeR QStar) : S p t (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

private theorem out_gram (p : N) (g : FFLateralSite) : ffCycleGram p (X p g) :=
  ff_buffer_arm_gram p g.node g.arity g.out

private theorem in_gram (p : N) (g : FFLateralSite) : ffCycleGram p (Y p g) :=
  ff_buffer_arm_gram p g.node g.arity g.inlet

private theorem out_fixed (p : N) (g : FFLateralSite) (n : TreeN) : P p (C g) (X p g n) = X p g n :=
  ff_buffer_read_same p g.node g.arity g.out n

private theorem in_dark (p : N) (g : FFLateralSite) (n : TreeN) : P p (C g) (Y p g n) = Z p :=
  ff_buffer_read_cross p g.node g.arity g.out g.inlet g.separate n

private theorem out_inlet_dark (p : N) (g : FFLateralSite) (n : TreeN) : P p (F g) (X p g n) = Z p :=
  ff_buffer_read_cross p g.node g.arity g.inlet g.out (Ne.symm g.separate) n

theorem ff_phase_input_dark (p : N) (g : FFLateralSite) (t : TreeR QStar) :
    P p (C g) (ffPersistentPhaseInput p g t) = Z p := by
  unfold ffPersistentPhaseInput
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,in_dark,in_dark,
    scale_zero_vec,omegaHaarCompletion_add_zero]

theorem ff_phase_capture_packet (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g t) = ffPersistentPhasePacket p g n t := by
  induction n with
  | nil =>
    change U p g false (U p g false (A p (Y p g (s o)) (S p t (Y p g o)))) =
      A p (X p g o) (S p t (X p g (s o)))
    rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g o).1,
      (ff_lateral_limit_arrows p g o).2.2.1,ff_lateral_limit_add,ff_lateral_limit_scale,
      (ff_lateral_limit_arrows p g o).1,(ff_lateral_limit_arrows p g o).2.1]
  | cons u n ih =>
    cases u
    change U p g false (I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g t)) =
      ffPersistentPhasePacket p g (s n) t
    rw [ih]
    unfold ffPersistentPhasePacket
    rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g n).2.1,
      (ff_lateral_limit_arrows p g (s n)).2.1]

theorem ff_phase_full_and_no_return (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    let x := I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g t)
    P p (C g) x = x ∧ P p (F g) x = Z p := by
  dsimp only
  rw [ff_phase_capture_packet]
  unfold ffPersistentPhasePacket
  constructor
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,out_fixed,out_fixed]
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,out_inlet_dark,out_inlet_dark,
      scale_zero_vec,omegaHaarCompletion_add_zero]

private theorem gram_energy (p : N) (v w : H p) (hvv : B p v v = 𝟙) (hww : B p w w = 𝟙)
    (hvw : B p v w = 𝟘) (t : TreeR QStar) : En p (A p v (S p t w)) = 𝟙 + t*t := by
  have hwv : B p w v = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans hvw
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,hvv,hww,hvw,hwv,
    mul_one,mul_zero,add_zero,zero_add]

theorem ff_phase_input_energy (p : N) (g : FFLateralSite) (t : TreeR QStar) :
    En p (ffPersistentPhaseInput p g t) = 𝟙 + t*t :=
  gram_energy p _ _ ((in_gram p g).1 _) ((in_gram p g).1 _)
    ((in_gram p g).2 _ _ (by intro h; cases h)) t

def ffPersistentPhaseLag (p : N) (g : FFLateralSite) (x : H p) : TreeR QStar :=
  B p (P p (C g) x) (U p g false (P p (C g) x))

private theorem two_step_ne (n : TreeN) : n ≠ s (s n) :=
  fun h => (TreeN.lt_irrefl n) (by
    have hh := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) (TreeN.le_of_lt (TreeN.lt_succ_self (s n)))
    rw [← h] at hh
    exact hh)

theorem ff_phase_lag_after_capture (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    ffPersistentPhaseLag p g (I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g t)) = t := by
  have hp := (ff_phase_full_and_no_return p g n t).1
  unfold ffPersistentPhaseLag
  rw [hp,ff_phase_capture_packet]
  unfold ffPersistentPhasePacket
  rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g n).2.1,
    (ff_lateral_limit_arrows p g (s n)).2.1]
  have h01 := (out_gram p g).2 n (s n) (fun h => TreeN.lt_irrefl (s n) (h ▸ TreeN.lt_succ_self n))
  have h12 := (out_gram p g).2 (s n) (s (s n)) (fun h => TreeN.lt_irrefl (s (s n)) (h ▸ TreeN.lt_succ_self (s n)))
  have h02 := (out_gram p g).2 n (s (s n)) (two_step_ne n)
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    (out_gram p g).1,h01,h12,h02,mul_one,mul_zero,mul_zero,zero_add,add_zero,zero_add]

theorem ff_phase_all_output_diagonal_blind (p : N) (g : FFLateralSite) (n k : TreeN) :
    let a := B p (X p g k) (ffPersistentPhasePacket p g n 𝟙)
    let b := B p (X p g k) (ffPersistentPhasePacket p g n (-𝟙))
    a*a = b*b := by
  dsimp only
  unfold ffPersistentPhasePacket
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    one_mul,neg_mul]
  by_cases h : k = n
  · subst k
    have hz := (out_gram p g).2 n (s n) (fun h => TreeN.lt_irrefl (s n) (h ▸ TreeN.lt_succ_self n))
    rw [hz,neg_zero]
  · rw [(out_gram p g).2 k n h,zero_add,zero_add,neg_mul,mul_neg,neg_neg]

def ffPersistentPhaseEffect (p : N) (g : FFLateralSite) (r : Bool) (x : H p) : TreeR QStar :=
  let v := P p (C g) x
  let w := U p g false v
  En p (S p (ofQ (eps (K := QStar) TreeN.one)) (if r then D p v w else A p v w))

theorem ff_phase_effect_nonnegative (p : N) (g : FFLateralSite) (r : Bool) (x : H p) :
    𝟘 ≤ ffPersistentPhaseEffect p g r x := omegaHaarCompletion_energy_nonneg p _

private theorem amp_num (a b : TreeR QStar) :
    (ofQ (eps (K := QStar) TreeN.one) * ofQ (eps (K := QStar) TreeN.one)) *
      ((a+a)+(b+b)) = ofQ (eps (K := QStar) TreeN.one)*(a+b) := by
  let c := ofQ (eps (K := QStar) TreeN.one)
  have hc : c*omegaRealTwo = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  change c*c*((a+a)+(b+b)) = c*(a+b)
  rw [← omegaRealTwo_mul_eq_add,← omegaRealTwo_mul_eq_add,← left_distrib,
    ← mul_assoc,mul_assoc c c omegaRealTwo,hc,mul_one]

private theorem half_add_self (a : TreeR QStar) :
    ofQ (eps (K := QStar) TreeN.one)*(a+a) = a := by
  rw [← omegaRealTwo_mul_eq_add,← mul_assoc]
  have hc : ofQ (eps (K := QStar) TreeN.one)*omegaRealTwo = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  rw [hc,one_mul]

theorem ff_phase_effect_complete (p : N) (g : FFLateralSite) (x : H p) :
    ffPersistentPhaseEffect p g true x + ffPersistentPhaseEffect p g false x = En p (P p (C g) x) := by
  let v := P p (C g) x
  let w := U p g false v
  let h := ofQ (eps (K := QStar) TreeN.one)
  change En p (S p h (D p v w)) + En p (S p h (A p v w)) = En p v
  rw [omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,← left_distrib,
    omegaHaarCompletion_parallelogram,amp_num]
  change ofQ (eps (K := QStar) TreeN.one) * (En p v + En p (U p g false v)) = _
  rw [ff_lateral_limit_energy,half_add_self]

theorem ff_phase_effect_bounded (p : N) (g : FFLateralSite) (r : Bool) (x : H p) :
    ffPersistentPhaseEffect p g r x ≤ En p x := by
  have hh := ff_phase_effect_complete p g x
  have hf := ff_phase_effect_nonnegative p g false x
  have ht := ff_phase_effect_nonnegative p g true x
  apply TreeR.le_trans _ (omegaHaarCompletion_reminimize_energy_le p (C g) x)
  rw [← hh]
  cases r
  · have hb := TreeR.add_le_add_right (ffPersistentPhaseEffect p g false x) ht
    rw [zero_add] at hb
    exact hb
  · have hb := TreeR.add_le_add_left (ffPersistentPhaseEffect p g true x) hf
    rw [add_zero] at hb
    exact hb

theorem ff_phase_effect_initial_dark (p : N) (g : FFLateralSite) (r : Bool) (t : TreeR QStar) :
    ffPersistentPhaseEffect p g r (ffPersistentPhaseInput p g t) = 𝟘 := by
  have hz : U p g false (Z p) = Z p := by
    calc
      _ = U p g false (S p 𝟘 (Z p)) := congrArg (U p g false) (scale_zero_vec p 𝟘).symm
      _ = _ := by rw [ff_lateral_limit_scale,omegaHaarCompletion_scale_zero]
  unfold ffPersistentPhaseEffect
  rw [ff_phase_input_dark]
  dsimp only
  rw [hz]
  cases r
  · change En p (S p _ (A p (Z p) (Z p))) = _
    rw [omegaHaarCompletion_add_zero,scale_zero_vec,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  · change En p (S p _ (D p (Z p) (Z p))) = _
    rw [(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,scale_zero_vec,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

theorem ff_phase_effect_formula (p : N) (g : FFLateralSite) (x : H p) :
    ffPersistentPhaseEffect p g false x =
      ofQ (eps (K := QStar) TreeN.one) * (En p (P p (C g) x) + ffPersistentPhaseLag p g x) := by
  let v := P p (C g) x
  let w := U p g false v
  let g₂ := ofQ (eps (K := QStar) TreeN.one)
  change En p (S p g₂ (A p v w)) = g₂ * (En p v + B p v w)
  rw [omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (A p v w),
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p w v,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
  change g₂*g₂*((En p v + B p v w) + (B p v w + En p (U p g false v))) = _
  rw [ff_lateral_limit_energy,add_comm (B p v w) (En p v),
    add_add_add_comm,amp_num]

private theorem ff_phase_iter_energy (p : N) (g : FFLateralSite) (n : TreeN) (x : H p) :
    En p (I p (U p g false) n x) = En p x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change En p (U p g false (I p (U p g false) n x)) = _
    rw [ff_lateral_limit_energy,ih]

theorem ff_phase_effect_persistent (p : N) (g : FFLateralSite) (n : TreeN) (t : TreeR QStar) :
    ffPersistentPhaseEffect p g false (I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g t)) =
      ofQ (eps (K := QStar) TreeN.one) * ((𝟙 + t*t)+t) := by
  have hp := (ff_phase_full_and_no_return p g n t).1
  rw [ff_phase_effect_formula,ff_phase_lag_after_capture,hp,ff_phase_iter_energy,ff_phase_input_energy]

theorem ff_phase_effect_exact_contrast (p : N) (g : FFLateralSite) (n : TreeN) :
    ffPersistentPhaseEffect p g false (I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g 𝟙)) =
      ofQ ((𝟙+𝟙+𝟙 : QStar) * eps TreeN.one) ∧
    ffPersistentPhaseEffect p g false (I p (U p g false) (s (s n)) (ffPersistentPhaseInput p g (-𝟙))) =
      ofQ (eps (K := QStar) TreeN.one) := by
  constructor
  · rw [ff_phase_effect_persistent,one_mul,← ofQ_one,← ofQ_add,← ofQ_add,← ofQ_mul,mul_comm]
  · rw [ff_phase_effect_persistent,neg_mul,mul_neg,one_mul,neg_neg,add_assoc,add_neg_cancel,add_zero,mul_one]

theorem ff_phase_effect_invariant_in_full_output (p : N) (g : FFLateralSite) (x : H p)
    (hx : P p (C g) x = x) :
    ffPersistentPhaseEffect p g false (U p g false x) = ffPersistentPhaseEffect p g false x ∧
    ffPersistentPhaseEffect p g true (U p g false x) = ffPersistentPhaseEffect p g true x := by
  have hu : P p (C g) (U p g false x) = U p g false x := ff_lateral_limit_outgoing p g x hx
  have hc : ffPersistentPhaseEffect p g false (U p g false x) = ffPersistentPhaseEffect p g false x := by
    rw [ff_phase_effect_formula p g (U p g false x),ff_phase_effect_formula p g x]
    unfold ffPersistentPhaseLag
    rw [hu,hx,ff_lateral_limit_energy,ff_lateral_limit_pair]
  have hl := ff_phase_effect_complete p g (U p g false x)
  have hr := ff_phase_effect_complete p g x
  rw [hu,ff_lateral_limit_energy,hc] at hl
  rw [hx] at hr
  exact ⟨hc,add_right_cancel (hl.trans hr.symm)⟩

def ffPersistentOutputFlat (p : N) (g : FFLateralSite) : TreeN → H p
  | .zero => Z p
  | .succ n => A p (ffPersistentOutputFlat p g n) (X p g n)

private theorem flat_orth (p : N) (g : FFLateralSite) (n k : TreeN) (hk : TreeN.PathLE n k) :
    B p (ffPersistentOutputFlat p g n) (X p g k) = 𝟘 := by
  induction n with
  | nil => exact omegaHaarCompletion_pair_zero_left p _
  | cons u n ih =>
    cases u
    change B p (A p (ffPersistentOutputFlat p g n) (X p g n)) (X p g k) = 𝟘
    have hh := TreeN.lt_of_succ_le hk
    have hn : n ≠ k := fun he => (TreeN.lt_irrefl k) (he ▸ hh)
    rw [omegaHaarCompletion_pair_add_left,ih (TreeN.le_of_lt hh),(out_gram p g).2 n k hn,zero_add]

theorem ff_phase_flat_energy (p : N) (g : FFLateralSite) (n : TreeN) :
    En p (ffPersistentOutputFlat p g n) = ofQ (natCast n : QStar) := by
  induction n with
  | nil =>
    change En p (Z p) = ofQ (𝟘 : QStar)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right, ofQ_zero]
  | cons u n ih =>
    cases u
    have hh := flat_orth p g n n (TreeN.le_refl n)
    change En p (A p (ffPersistentOutputFlat p g n) (X p g n)) =
      ofQ (𝟙+(natCast n : QStar))
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hh,
      omegaHaarCompletion_pair_comm p (X p g n) (ffPersistentOutputFlat p g n),hh,
      add_zero,zero_add,omegaHaarCompletion_pair_self,ih,(out_gram p g).1,add_comm (ofQ (natCast n : QStar)) _,← ofQ_one,← ofQ_add]

theorem ff_phase_flat_boundary (p : N) (g : FFLateralSite) (n : TreeN) :
    D p (U p g false (ffPersistentOutputFlat p g n)) (ffPersistentOutputFlat p g n) = D p (X p g n) (X p g o) := by
  induction n with
  | nil =>
    have hz : U p g false (Z p) = Z p := by
      calc
        _ = U p g false (S p 𝟘 (Z p)) := congrArg (U p g false) (scale_zero_vec p 𝟘).symm
        _ = _ := by rw [ff_lateral_limit_scale,omegaHaarCompletion_scale_zero]
    change D p (U p g false (Z p)) (Z p) = D p (X p g o) (X p g o)
    rw [hz,(omegaHaarCompletion_difference_zero_iff p (Z p) (Z p)).mpr rfl,
      (omegaHaarCompletion_difference_zero_iff p (X p g o) (X p g o)).mpr rfl]
  | cons u n ih =>
    cases u
    let x := ffPersistentOutputFlat p g n
    change D p (U p g false (A p x (X p g n))) (A p x (X p g n)) = _
    rw [ff_lateral_limit_add,(ff_lateral_limit_arrows p g n).2.1]
    apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := congrArg (B p z) ih
    change B p z (D p (U p g false x) x) = B p z (D p (X p g n) (X p g o)) at hh
    simp only [omegaHaarCompletion_pair_difference_right] at hh
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
    rw [neg_add,add_add_add_comm,hh,add_add_add_comm]
    let ha := B p z (X p g n)
    let hb := B p z (X p g (s n))
    let hc := -(B p z (X p g o))
    change (ha + hb) + (hc + -ha) = hb + hc
    rw [add_comm ha hb,add_comm hc (-ha),add_add_add_comm,add_assoc hb (-ha),← add_assoc (-ha),neg_add_cancel,zero_add]

theorem ff_phase_flat_defect_energy (p : N) (g : FFLateralSite) (n : TreeN) :
    En p (D p (U p g false (ffPersistentOutputFlat p g (s n))) (ffPersistentOutputFlat p g (s n))) =
      (𝟙 + 𝟙 : TreeR QStar) := by
  have hno : s n ≠ o := by intro hh; cases hh
  have hon : o ≠ s n := Ne.symm hno
  have h1 := (out_gram p g).2 (s n) o hno
  have h2 := (out_gram p g).2 o (s n) hon
  rw [ff_phase_flat_boundary,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    h1,h2,(out_gram p g).1,(out_gram p g).1,neg_zero,add_zero,zero_add,neg_neg]

theorem ff_phase_single_step_soft_packets (p : N) (g : FFLateralSite) (n : TreeN) :
    let x := ffPersistentOutputFlat p g (s n)
    En p (D p (U p g false x) x) =
      ofQ ((𝟙+𝟙 : QStar)*inv (natCast (s n))) * En p x := by
  dsimp only
  rw [ff_phase_flat_defect_energy,ff_phase_flat_energy,← ofQ_mul,mul_assoc,
    inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) n),mul_one,ofQ_add,ofQ_one]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_phase_input_dark
#print axioms LocalStar.Rootless.ff_phase_capture_packet
#print axioms LocalStar.Rootless.ff_phase_full_and_no_return
#print axioms LocalStar.Rootless.ff_phase_input_energy
#print axioms LocalStar.Rootless.ff_phase_lag_after_capture
#print axioms LocalStar.Rootless.ff_phase_all_output_diagonal_blind
#print axioms LocalStar.Rootless.ff_phase_effect_nonnegative

#print axioms LocalStar.Rootless.ff_phase_effect_complete
#print axioms LocalStar.Rootless.ff_phase_effect_bounded
#print axioms LocalStar.Rootless.ff_phase_effect_initial_dark
#print axioms LocalStar.Rootless.ff_phase_effect_formula
#print axioms LocalStar.Rootless.ff_phase_effect_persistent
#print axioms LocalStar.Rootless.ff_phase_effect_exact_contrast

#print axioms LocalStar.Rootless.ff_phase_effect_invariant_in_full_output
#print axioms LocalStar.Rootless.ff_phase_flat_energy
#print axioms LocalStar.Rootless.ff_phase_flat_boundary
#print axioms LocalStar.Rootless.ff_phase_flat_defect_energy

#print axioms LocalStar.Rootless.ff_phase_single_step_soft_packets
