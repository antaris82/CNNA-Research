import Phase3_0270.ParityHit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype.SyncOmega

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "g" => apparatus
local notation "mouth" => (ffBufferRead apparatus.node apparatus.arity apparatus.out)
local notation "other" => (ffRecordForeign g u)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "R" => omegaHaarCompletion_rebase
local notation "U" => omegaHaarCompletion_responseStep
local notation "I" => omegaHaarCompletion_responseIterate
local notation "neg" => omegaHaarCompletion_neg

def marker (p : N) : H p :=
  ffBufferMode p (mouth).root o (ffBufferWord o apparatus.inlet o)

theorem marker_unit (p : N) : B p (marker p) (marker p) = 𝟙 :=
  (ff_buffer_arm_gram p (mouth).root o apparatus.inlet).1 o

theorem marker_fixed (p : N) : P p mouth (marker p) = marker p := by
  change P p mouth (R (mouth).root p (r249Eval (mouth).root o [apparatus.inlet] apparatus.out)) = _
  rw [← omegaHaarCompletion_reminimize_rebase]
  exact congrArg (R (mouth).root p) (r249_eval_fixed (mouth).root o [apparatus.inlet] apparatus.out)

theorem marker_dark (p : N) : P p other (marker p) = Z p := by
  have hm : P p (ffBufferRead (mouth).root o apparatus.inlet) (marker p) = marker p :=
    ff_buffer_read_same p (mouth).root o apparatus.inlet o
  rw [← hm]
  apply omegaHaarCompletion_reminimize_disjoint_zero
  apply r188SeparatedCones_disjoint
  exact omega_distinct_child_cones o (mouth).root o u apparatus.separate

theorem eigen (p : N) : U p mouth other (marker p) = neg p (marker p) := by
  unfold omegaHaarCompletion_responseStep
  rw [r234_reflection_zero_mode p other _ (marker_dark p)]
  apply r234_reflection_fixed
  rw [omegaHaarCompletion_reminimize_neg,marker_fixed]

theorem signed_step (p : N) (x : H p) :
    B p (marker p) (U p mouth other x) = -B p (marker p) x := by
  have h := omegaHaarCompletion_responseStep_pair p mouth other (marker p) x
  rw [eigen,omegaHaarCompletion_pair_neg_left] at h
  rw [← h,neg_neg]

private theorem axial (p : N) : B p (marker p) (ffLateralOut p g o) = 𝟘 := by
  rw [← port_mouth_rebase p g]
  change B p (R (mouth).root p (r249Eval (mouth).root o [apparatus.inlet] apparatus.out))
    (R (mouth).root p (r249Eta (mouth).root o [apparatus.out])) = _
  erw [r252_rebase_pair,r249_eta_cons]
  change B (mouth).root _ (A (mouth).root (S (mouth).root _ (Z (mouth).root))
    (r249Eval (mouth).root o [] apparatus.out)) = _
  rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
  exact r249_block_pair_distinct (mouth).root o [apparatus.inlet] [] _ _
    (r249_amp_balanced _ apparatus.out) (r249_amp_balanced _ apparatus.out) (by intro h; cases h)

private theorem transverse (p : N) : B p (marker p) (ffRecordTransverse p g u) = 𝟘 := by
  rw [← marker_fixed p,omegaHaarCompletion_reminimize_selfAdjoint,
    ff_record_foreign_transverse_dark p g u (TreeN.zero_le u),omegaHaarCompletion_pair_zero_right]

theorem orthogonal (p : N) (a b : F) : B p (marker p) (port p a b) = 𝟘 := by
  unfold port omegaHaarSpectralPlane
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,axial]
  erw [port_native_transverse p g]
  erw [omegaHaarCompletion_pair_scale_right,transverse]
  rw [
    mul_zero,mul_zero,mul_zero,add_zero]

def pure (p : N) (a b : F) (n : TreeN) :=
  I p mouth other n (port p a b)

def runPort (p : N) (a b : F) (n : TreeN) :=
  I p mouth other n (A p (port p a b) (marker p))

def orbit (p : N) (n : TreeN) := runPort p 𝟙 𝟘 n

def sign : TreeN → F
  | [] => 𝟙
  | _::n => -sign n

def strip (p : N) (x : H p) := D p x (S p (B p (marker p) x) (marker p))

def read (p : N) (x : H p) := E p (P p mouth (strip p x))

def timing (p : N) (x y : H p) :=
  ofQ quarterQ * (𝟙 + -(B p (marker p) x * B p (marker p) y))

theorem decomposition_step (p : N) (x : H p) (e : F) :
    U p mouth other (A p x (S p e (marker p))) =
      A p (U p mouth other x) (S p (-e) (marker p)) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_responseStep_reverseAdjoint,
    omegaHaarCompletion_responseStep_reverseAdjoint,eigen,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul]

theorem split_run (p : N) (a b : F) (n : TreeN) :
    runPort p a b n = A p (pure p a b n) (S p (sign n) (marker p)) := by
  induction n with
  | nil =>
    change A p (port p a b) (marker p) = A p (port p a b) (S p 𝟙 (marker p))
    rw [omegaHaarCompletion_scale_one]
  | cons d n ih =>
    cases d
    change U p mouth other (runPort p a b n) =
      A p (U p mouth other (pure p a b n)) (S p (-sign n) (marker p))
    rw [ih,decomposition_step]

theorem signed_run (p : N) (a b : F) (n : TreeN) :
    B p (marker p) (runPort p a b n) = sign n := by
  induction n with
  | nil =>
    change B p (marker p) (A p (port p a b) (marker p)) = 𝟙
    rw [omegaHaarCompletion_pair_add_right,orthogonal,marker_unit,zero_add]
  | cons d n ih =>
    cases d
    change B p (marker p) (U p mouth other (runPort p a b n)) = -sign n
    rw [signed_step,ih]

theorem strip_eq (p : N) (a b : F) (n : TreeN) :
    strip p (runPort p a b n) = pure p a b n := by
  unfold strip
  rw [signed_run,split_run]
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    add_assoc,add_neg_cancel,add_zero]

theorem read_eq (p : N) (n : TreeN) : read p (orbit p n) = ElasticPort.portRead p n := by
  rw [orbit,read,strip_eq]
  rfl

theorem sign_product (m n : TreeN) : sign m * sign (m+n) = sign n := by
  induction m with
  | nil => exact one_mul _
  | cons d m ih =>
    cases d
    change (-sign m)*(-sign (m+n)) = _
    rw [neg_mul,mul_neg,neg_neg,ih]

theorem sign_phase (n : TreeN) : ofQ quarterQ*(𝟙 + -sign n) = ParityHit.phase n := by
  have pair (k : TreeN) :
      (ParityHit.sequence k = ParityHit.anchor ∧ sign k = 𝟙) ∨
      (ParityHit.sequence k = ParityHit.flip ParityHit.anchor ∧ sign k = -𝟙) := by
    induction k with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons d k ih =>
      cases d
      change (ParityHit.flip (ParityHit.sequence k) = _ ∧ -sign k = 𝟙) ∨
        (ParityHit.flip (ParityHit.sequence k) = _ ∧ -sign k = -𝟙)
      rcases ih with hl|hr
      · rw [hl.1,hl.2]
        exact Or.inr ⟨rfl,rfl⟩
      · rw [hr.1,hr.2,neg_neg]
        exact Or.inl ⟨rfl,rfl⟩
  have ha : ParityHit.prepared ParityHit.anchor := Or.inl rfl
  unfold ParityHit.phase
  rcases pair n with hl|hr
  · rw [hl.1,hl.2,ParityHit.same ha,add_neg_cancel,mul_zero]
  · rw [hr.1,hr.2,ParityHit.different ha,neg_neg,left_distrib,mul_one,← ofQ_add,
      quarter_double,halfR_agree]

theorem timing_run (p : N) (a b : F) (m n : TreeN) :
    timing p (runPort p a b m) (runPort p a b (m+n)) = ParityHit.phase n := by
  rw [timing,signed_run,signed_run,sign_product,sign_phase]

theorem timing_eq (p : N) (m n : TreeN) :
    timing p (orbit p m) (orbit p (m+n)) = ParityHit.phase n :=
  timing_run p 𝟙 𝟘 m n

theorem marker_J_zero (p : N) :
    omegaHaarSpectralComplex p mouth other (ffFoilAdjacentNormalizer o) (marker p) = Z p := by
  unfold omegaHaarSpectralComplex omegaHaarCompletion_commutator
  rw [marker_fixed,marker_dark,omegaHaarCompletion_reminimize_zero,
    (omegaHaarCompletion_difference_zero_iff p (Z p) (Z p)).2 rfl,
    omegaHaarCompletion_scale_zeroVector]

theorem signed_iterate (p : N) (x : H p) (n : TreeN) :
    B p (marker p) (I p mouth other n x) = sign n * B p (marker p) x := by
  induction n with
  | nil => exact (one_mul _).symm
  | cons d n ih =>
    cases d
    change B p (marker p) (U p mouth other (I p mouth other n x)) = -sign n * _
    rw [signed_step,ih,neg_mul]

theorem empty_stays_empty (p : N) (x : H p) (h : B p (marker p) x = 𝟘) (n : TreeN) :
    B p (marker p) (I p mouth other n x) = 𝟘 := by
  rw [signed_iterate,h,mul_zero]

theorem pure_empty (p : N) (a b : F) (n : TreeN) : B p (marker p) (pure p a b n) = 𝟘 :=
  empty_stays_empty p _ (orthogonal p a b) n

theorem strip_pair (p : N) (t x : H p) :
    B p t (strip p x) = B p t x + -(B p (marker p) x * B p t (marker p)) := by
  rw [strip,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem strip_add (p : N) (x y : H p) :
    strip p (A p x y) = A p (strip p x) (strip p y) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [strip_pair,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    right_distrib,neg_add,add_add_add_comm,omegaHaarCompletion_pair_add_right,strip_pair,strip_pair]

theorem strip_scale (p : N) (x : H p) (d : F) :
    strip p (S p d x) = S p d (strip p x) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [strip_pair,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,strip_pair,left_distrib,mul_assoc,mul_neg]

theorem strip_step (p : N) (x : H p) :
    strip p (U p mouth other x) = U p mouth other (strip p x) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [strip_pair,signed_step,← omegaHaarCompletion_responseStep_reverseAdjoint,
    ← omegaHaarCompletion_responseStep_reverseAdjoint,strip_pair,
    omegaHaarCompletion_responseStep_reverseAdjoint,omegaHaarCompletion_responseStep_reverseAdjoint,
    eigen,omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul]

theorem strip_iterate (p : N) (x : H p) (n : TreeN) :
    strip p (I p mouth other n x) = I p mouth other n (strip p x) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change strip p (U p mouth other (I p mouth other n x)) = I p mouth other (s n) (strip p x)
    rw [
      strip_step,ih,omegaHaarCompletion_responseIterate_succ]

def scaledRun (p : N) (a b d : F) (n : TreeN) :=
  I p mouth other n (A p (port p a b) (S p d (marker p)))

theorem strip_scaled (p : N) (a b d : F) (n : TreeN) :
    strip p (scaledRun p a b d n) = pure p a b n := by
  unfold scaledRun pure
  rw [strip_iterate]
  apply congrArg (I p mouth other n)
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [strip_pair,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    orthogonal,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    marker_unit,mul_one,zero_add,add_assoc,add_neg_cancel,add_zero]

theorem signed_scaled (p : N) (a b d : F) (n : TreeN) :
    B p (marker p) (scaledRun p a b d n) = sign n * d := by
  rw [scaledRun,signed_iterate,omegaHaarCompletion_pair_add_right,orthogonal,
    omegaHaarCompletion_pair_scale_right,marker_unit,mul_one,zero_add]

theorem scaled_energy (p : N) (a b d : F) (n : TreeN) :
    E p (scaledRun p a b d n) = a*a + b*b + d*d := by
  have hc : B p (port p a b) (port p a b) = a*a + b*b := by
    have hh : R (mouth).root p (ffFoilAdjacentChart (mouth).root o apparatus.out a b) =
      port p a b := port_native_chart_rebase p g a b
    rw [← hh]
    erw [r252_rebase_pair,ff_foil_adjacent_chart_pair]
  rw [scaledRun,omegaHaarCompletion_responseIterate_energy,← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_left,hc,omegaHaarCompletion_pair_scale_left,
    orthogonal,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p _ (marker p),
    orthogonal,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
    marker_unit,mul_one,mul_zero,add_zero,zero_add]

def timingNumerator (p : N) (x y : H p) : F :=
  ofQ quarterQ * (B p (marker p) x * B p (marker p) x + -(B p (marker p) x * B p (marker p) y))

theorem timing_general (p : N) (x : H p) (m n : TreeN) :
    timingNumerator p (I p mouth other m x) (I p mouth other (m+n) x) =
      (B p (marker p) x * B p (marker p) x) * ParityHit.phase n := by
  have hs := sign_product m o
  rw [TreeN.add_zero] at hs
  change sign m * sign m = 𝟙 at hs
  rw [timingNumerator,signed_iterate,signed_iterate,mul_mul_mul_comm,hs,one_mul,
    mul_mul_mul_comm (sign m),sign_product,← sign_phase,mul_left_comm _ (ofQ quarterQ),
    left_distrib (B p (marker p) x * _),mul_one,mul_neg,mul_comm (sign n)]

theorem timing_scaled_iff (p : N) (a b d e : F) (hd : d ≠ 𝟘) (m n : TreeN) :
    timingNumerator p (scaledRun p a b d m) (scaledRun p a b d (m+n)) = (d*d)*e ↔
      e = ParityHit.phase n := by
  have hh : d*d ≠ 𝟘 := by
    intro h
    exact hd (TreeR.mul_left_cancel_of_ne hd (h.trans (mul_zero d).symm))
  rw [scaledRun,scaledRun,timing_general,omegaHaarCompletion_pair_add_right,orthogonal,
    omegaHaarCompletion_pair_scale_right,marker_unit,mul_one,zero_add]
  exact ⟨fun h => (TreeR.mul_left_cancel_of_ne hh h).symm,fun h => by rw [h]⟩

end CNNA.PaperEPrototype.SyncOmega
