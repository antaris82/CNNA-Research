import Contact
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.TransferCheck
open CNNA.AutoPhase CNNA.Lab CNNA.Contact
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "T" => ffDRPTrain
local notation "R" => TreeR QStar
variable (p : N)

def state (a b : R) : H p := A p (S p a (Contact.U p)) (S p b (V p))
/-- Outgoing visible and internal amplitude of the contact. -/
def outU (a b : R) : R := coeff*a + coupling*b
def outV (a b : R) : R := coeff*b + -(omegaRealTwo*a)

theorem reflAdd (q : OmegaHaarAnchorIndex) (x y : H p) :
    omegaHaarCompletion_reflection p q (A p x y) =
    A p (omegaHaarCompletion_reflection p q x) (omegaHaarCompletion_reflection p q y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold omegaHaarCompletion_reflection
  simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,left_distrib,neg_add]
  rw [add_add_add_comm]

theorem reflScale (q : OmegaHaarAnchorIndex) (t : R) (x : H p) :
    omegaHaarCompletion_reflection p q (S p t x) =
    S p t (omegaHaarCompletion_reflection p q x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  unfold omegaHaarCompletion_reflection
  simp only [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg]
  rw [mul_left_comm]

theorem scatter (a b : R) : forward p (state p a b) = state p (outU a b) (outV a b) := by
  have fa (x y : H p) : forward p (A p x y) = A p (forward p x) (forward p y) := by
    unfold forward omegaHaarCompletion_responseStep
    rw [reflAdd,reflAdd]
  have fs (t : R) (x : H p) : forward p (S p t x) = S p t (forward p x) := by
    unfold forward omegaHaarCompletion_responseStep
    rw [reflScale,reflScale]
  unfold state
  rw [fa,fs,fs,hit,across]
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,outU,outV,
    right_distrib,left_distrib,neg_mul,mul_neg]
  rw [mul_comm coeff a,mul_comm coupling b,mul_comm omegaRealTwo a,mul_comm coeff b]
  simp only [mul_assoc]
  rw [add_add_add_comm,add_comm (-(a*(omegaRealTwo*B p z (V p))))]

theorem stateEnergy (a b : R) : E p (state p a b) = a*a + b*b*E p (V p) := by
  have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (Contact.U p)
  rw [incident] at w
  have e := transverseOrth p (Contact.U p) (w.trans (incident p).symm)
  have u : E p (Contact.U p) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p site.node site.arity site.out).1 o
  unfold state
  rw [sumEnergy,omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,u,mul_one]
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,e,mul_zero,mul_zero]

/-- The energy balance in scattering form: incoming energy equals outgoing energy. -/
theorem balance (a b : R) :
    a*a + b*b*E p (V p) = outU a b*outU a b + outV a b*outV a b*E p (V p) := by
  have h : B p (forward p (state p a b)) (forward p (state p a b)) =
      B p (state p a b) (state p a b) := omegaHaarCompletion_responseStep_pair p vis Contact.Q _ _
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,scatter,stateEnergy,stateEnergy] at h
  exact h.symm

/-- The same balance in transfer form: the indefinite quadratic form is carried across the contact. -/
theorem transferForm (a b : R) :
    a*a + -(outU a b*outU a b) =
      (outV a b*outV a b)*E p (V p) + -(b*b*E p (V p)) := by
  have h := balance p a b
  have g := congrArg (fun q : R => q + -(b*b*E p (V p)) + -(outU a b*outU a b)) h
  change (a*a + b*b*E p (V p)) + -(b*b*E p (V p)) + -(outU a b*outU a b) =
    (outU a b*outU a b + outV a b*outV a b*E p (V p)) + -(b*b*E p (V p)) + -(outU a b*outU a b) at g
  rw [add_assoc (a*a),add_neg_cancel,add_zero] at g
  rw [g,add_assoc,add_assoc,add_comm (outU a b*outU a b),add_assoc,add_assoc,neg_add_cancel,add_zero]

theorem dne : d ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
theorem unitary : c*c + (d+d) = 𝟙 := by
  have q : (TreeR.ofQ (K := QStar) c)*ofQ c + (ofQ d+ofQ d) = 𝟙 := by
    have h := ff_drp_phase_prep_coeff_sum site.node site TreeN.one (by decide)
    change coeff*coeff + _ = 𝟙 at h
    rw [constants.1] at h
    have e : omegaRealTwo*ffDRPPortTransfer site TreeN.one = ofQ d+ofQ d := by
      have k := constants.2
      change ffDRPPortTransfer site TreeN.one = ofQ d at k
      rw [k,omegaRealTwo,right_distrib,one_mul]
    rw [e] at h
    exact h
  rw [← ofQ_mul,← ofQ_add,← ofQ_add,← ofQ_one] at q
  exact TreeR.ofQ_injective q

/-- The internal pair is a fixed linear function of the visible pair. -/
theorem transferMatrix (a b : R) :
    ofQ d*b = outU a b + -(ofQ c*a) ∧
    ofQ d*outV a b = ofQ c*outU a b + -a := by
  unfold outU outV
  rw [constants.1,constants.2]
  have hu : (𝟙 : R) = ofQ c*ofQ c + (ofQ d+ofQ d) := by
    rw [← ofQ_mul,← ofQ_add,← ofQ_add,unitary,ofQ_one]
  constructor
  · rw [add_comm (ofQ c*a),add_assoc,add_neg_cancel,add_zero]
  · have q : LocalStar.PolyId.polyCheck
        (.var (s o)*(.var o*.var (s (s (s o))) + -((LocalStar.PolyId.PE.one+LocalStar.PolyId.PE.one)*.var (s (s o)))))
        (.var o*(.var o*.var (s (s o))+.var (s o)*.var (s (s (s o)))) +
          -((.var o*.var o+(.var (s o)+.var (s o)))*.var (s (s o)))) = true := by decide +kernel
    have e := LocalStar.PolyId.polyCheck_sound (ρ := LocalStar.PolyId.lookup [ofQ c,ofQ d,a,b]) q
    change ofQ d*(ofQ c*b + -((𝟙+𝟙)*a)) =
      ofQ c*(ofQ c*a+ofQ d*b) + -((ofQ c*ofQ c+(ofQ d+ofQ d))*a) at e
    rw [← hu,one_mul] at e
    exact e

/-- Sign rules on the incoming modes: one step shifts and then applies a fixed factor per position. -/
def act (w f : TreeN → R) : TreeN → R := fun j => w j * f (s j)
def steps (w : TreeN → R) : TreeN → (TreeN → R) → (TreeN → R)
  | .nil, f => f
  | .cons _ n, f => act w (steps w n f)
def shift (w : TreeN → R) : TreeN → R := fun j => w (s j)
def gainOf (w : TreeN → R) : TreeN → R
  | .nil => 𝟙
  | .cons _ n => w o * gainOf (shift w) n
def finiteRange : TreeN → (TreeN → R) → Prop
  | .nil, w => ∀ j, w j = 𝟙
  | .cons _ n, w => finiteRange n (shift w)

theorem shiftSteps (w f : TreeN → R) (n : TreeN) :
    shift (steps w n f) = steps (shift w) n (shift f) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    change shift (act w (steps w n f)) = act (shift w) (steps (shift w) n (shift f))
    rw [← ih]
    rfl

theorem arrives (w f : TreeN → R) (t : R) (hf : ∀ j, f j = t) (n : TreeN) :
    steps w n f o = gainOf w n * t := by
  induction n generalizing w f with
  | nil => exact (hf o).trans (one_mul t).symm
  | cons a n ih =>
    change w o * shift (steps w n f) o = (w o * gainOf (shift w) n)*t
    rw [shiftSteps,ih (shift w) (shift f) (fun j => hf (s j)),mul_assoc]

/-- A factor rule of finite range gives a constant arriving amplitude after that range. -/
theorem eventuallyConstant (m : TreeN) (w f : TreeN → R) (t : R) (hf : ∀ j, f j = t)
    (h : finiteRange m w) (n : TreeN) : steps w (m+n) f o = steps w m f o := by
  rw [arrives w f t hf,arrives w f t hf]
  apply congrArg (fun q => q*t)
  clear hf
  induction m generalizing w with
  | nil =>
    change gainOf w n = 𝟙
    have g (n : TreeN) : ∀ w : TreeN → R, (∀ j, w j = 𝟙) → gainOf w n = 𝟙 := by
      induction n with
      | nil => exact fun _ _ => rfl
      | cons a n ih =>
        intro w h
        change w o * gainOf (shift w) n = 𝟙
        rw [h,ih (shift w) (fun j => h (s j)),one_mul]
    exact g n w h
  | cons a m ih => exact congrArg (fun q => w o*q) (ih (shift w) h)

end CNNA.TransferCheck
