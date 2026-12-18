import NativeSamplingMomentDraft
import Phase3_0212.C109Trace

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling
namespace CNNA.PaperFRotatingOutlet

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "M" => r173RotationMul
local notation "J" => r173RotationInv
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffLateralOut

abbrev Quadratures (p : N) := H p × H p

variable (p : N)

def coeff (u : H p) (x : Quadratures p) : C := (B p u x.1,B p u x.2)
def embed (u : H p) (a : C) : Quadratures p := (S p a.1 u,S p a.2 u)
def jointPair (x y : Quadratures p) : F := B p x.1 y.1 + B p x.2 y.2
def jointAdd (x y : Quadratures p) : Quadratures p := (A p x.1 y.1,A p x.2 y.2)
def jointScale (t : F) (x : Quadratures p) : Quadratures p := (S p t x.1,S p t x.2)
def changeSlot (u x : H p) (a : F) : H p := A p x (S p (a + -B p u x) u)
def rotate (u : H p) (z : C) (x : Quadratures p) : Quadratures p :=
  let v := M z (coeff p u x)
  (changeSlot p u x.1 v.1,changeSlot p u x.2 v.2)

private theorem add_diff_self (x y : F) : x+(y + -x) = y := by
  rw [add_left_comm,add_neg_cancel,add_zero]

theorem slot_read (u x : H p) (a : F) (hu : B p u u = 𝟙) :
    B p u (changeSlot p u x a) = a := by
  unfold changeSlot
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hu,mul_one,add_diff_self]

theorem slot_spectator (u v x : H p) (a : F) (hv : B p v u = 𝟘) :
    B p v (changeSlot p u x a) = B p v x := by
  unfold changeSlot
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hv,mul_zero,add_zero]

theorem slot_undo (u x : H p) (a : F) (hu : B p u u = 𝟙) :
    changeSlot p u (changeSlot p u x a) (B p u x) = x := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  unfold changeSlot
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    hu,mul_one,add_diff_self]
  rw [add_assoc,← right_distrib,add_assoc a,← add_assoc (-B p u x),neg_add_cancel,zero_add,add_neg_cancel,zero_mul,add_zero]

theorem slot_pair (u x y : H p) (a b : F) (hu : B p u u = 𝟙) :
    B p (changeSlot p u x a) (changeSlot p u y b) =
      B p x y + (a*b + -(B p u x*B p u y)) := by
  unfold changeSlot
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    hu,mul_one,omegaHaarCompletion_pair_comm p x u]
  let X := PE.var o
  let Y := PE.var (s o)
  let a' := PE.var (s (s o))
  let b' := PE.var (s (s (s o)))
  let T := PE.var (s (s (s (s o))))
  exact polyCheck_sound (lookup [B p u x,B p u y,a,b,B p x y])
    (show polyCheck ((T+(a' + -X)*Y)+(b' + -Y)*(X+(a' + -X)))
      (T+(a'*b' + -(X*Y))) = true from by decide +kernel)

theorem rotate_read (u : H p) (z : C) (x : Quadratures p) (hu : B p u u = 𝟙) :
    coeff p u (rotate p u z x) = M z (coeff p u x) :=
  Prod.ext (slot_read p u x.1 _ hu) (slot_read p u x.2 _ hu)

theorem rotate_spectator (u v : H p) (z : C) (x : Quadratures p) (hv : B p v u = 𝟘) :
    coeff p v (rotate p u z x) = coeff p v x :=
  Prod.ext (slot_spectator p u v x.1 _ hv) (slot_spectator p u v x.2 _ hv)

theorem rotate_undo (u : H p) (z w : C) (x : Quadratures p) (hu : B p u u = 𝟙)
    (hw : M w z = U) : rotate p u w (rotate p u z x) = x := by
  have he : M w (coeff p u (rotate p u z x)) = coeff p u x := by
    rw [rotate_read p u z x hu,← r173Rotation_mul_assoc,hw,r173Rotation_mul_comm U,r173Rotation_mul_one]
  change (changeSlot p u (rotate p u z x).1 (M w (coeff p u (rotate p u z x))).1,
    changeSlot p u (rotate p u z x).2 (M w (coeff p u (rotate p u z x))).2) = x
  rw [he]
  exact Prod.ext (slot_undo p u x.1 _ hu) (slot_undo p u x.2 _ hu)

theorem rotate_pair (u : H p) (z : C) (x y : Quadratures p) (hu : B p u u = 𝟙)
    (hz : r173RotationUnit z) :
    jointPair p (rotate p u z x) (rotate p u z y) = jointPair p x y := by
  have hd : (M z (coeff p u x)).1*(M z (coeff p u y)).1+
      (M z (coeff p u x)).2*(M z (coeff p u y)).2 =
      B p u x.1*B p u y.1+B p u x.2*B p u y.2 := by
    have hh := r173Rotation_dot_identity z.1 z.2 (B p u x.1) (B p u x.2) (B p u y.1) (B p u y.2)
    change z.1*z.1+z.2*z.2 = 𝟙 at hz
    rw [hz,one_mul] at hh
    exact hh
  unfold jointPair rotate
  dsimp only
  rw [slot_pair p u _ _ _ _ hu,slot_pair p u _ _ _ _ hu,add_add_add_comm,
    add_add_add_comm _ (-(B p u x.1 * B p u y.1)),hd,← neg_add,add_neg_cancel,add_zero]

theorem joint_pair_ext (x y : Quadratures p) (h : ∀ t, jointPair p t x = jointPair p t y) : x = y := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro t
    have hh := h (t,omegaHaarCompletion_zero p)
    simp only [jointPair,omegaHaarCompletion_pair_zero_left,add_zero] at hh
    exact hh
  · apply omegaHaarCompletion_pair_ext p
    intro t
    have hh := h (omegaHaarCompletion_zero p,t)
    simp only [jointPair,omegaHaarCompletion_pair_zero_left,zero_add] at hh
    exact hh

theorem joint_pair_add (x y t : Quadratures p) :
    jointPair p t (jointAdd p x y) = jointPair p t x + jointPair p t y := by
  simp only [jointPair,jointAdd,omegaHaarCompletion_pair_add_right]
  exact add_add_add_comm _ _ _ _

theorem joint_pair_scale (x t : Quadratures p) (a : F) :
    jointPair p t (jointScale p a x) = a*jointPair p t x := by
  simp only [jointPair,jointScale,omegaHaarCompletion_pair_scale_right,left_distrib]

variable (g : FFLateralSite) (k : Child (r248Arity g.arity))
  (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)

def transport (b : TreeN) (x : Quadratures p) : Quadratures p :=
  (ewBridgeOutletStep p g k b x.1,ewBridgeOutletStep p g k b x.2)
def jointStep (b : TreeN) (z : C) (x : Quadratures p) : Quadratures p :=
  rotate p (cl104U p g k) z (transport p g k b x)
def jointInverse (b : TreeN) (z : C) (x : Quadratures p) : Quadratures p :=
  let v := rotate p (cl104U p g k) (J z) x
  (ewBridgeOutletInv p g k b v.1,ewBridgeOutletInv p g k b v.2)

include ho in
theorem joint_step_inverse (b : TreeN) (z : C) (hz : r173RotationUnit z) (x : Quadratures p) :
    jointStep p g k b z (jointInverse p g k b z x) = x := by
  unfold jointStep jointInverse transport
  dsimp only
  rw [cl104_step_inv p g k ho,cl104_step_inv p g k ho]
  exact rotate_undo p (cl104U p g k) (J z) z x (cl104_gUU p g k) (r173Rotation_mul_inv z hz)

include ho in
theorem joint_inverse_step (b : TreeN) (z : C) (hz : r173RotationUnit z) (x : Quadratures p) :
    jointInverse p g k b z (jointStep p g k b z x) = x := by
  have he : M (J z) z = U := (r173Rotation_mul_comm _ _).trans (r173Rotation_mul_inv z hz)
  unfold jointInverse jointStep
  rw [rotate_undo p (cl104U p g k) z (J z) _ (cl104_gUU p g k) he]
  exact Prod.ext (cl104_inv_step p g k ho b x.1) (cl104_inv_step p g k ho b x.2)

include ho in
theorem joint_step_pair (b : TreeN) (z : C) (hz : r173RotationUnit z) (x y : Quadratures p) :
    jointPair p (jointStep p g k b z x) (jointStep p g k b z y) = jointPair p x y := by
  unfold jointStep
  rw [rotate_pair p _ _ _ _ (cl104_gUU p g k) hz]
  simp only [jointPair,transport,cl104_step_pair p g k ho]

include ho in
theorem joint_step_add (b : TreeN) (z : C) (hz : r173RotationUnit z) (x y : Quadratures p) :
    jointStep p g k b z (jointAdd p x y) =
      jointAdd p (jointStep p g k b z x) (jointStep p g k b z y) := by
  apply joint_pair_ext p
  intro t
  rw [← joint_step_inverse p g k ho b z hz t,joint_pair_add,joint_step_pair p g k ho b z hz,
    joint_step_pair p g k ho b z hz,joint_step_pair p g k ho b z hz,joint_pair_add]

include ho in
theorem joint_step_scale (b : TreeN) (z : C) (hz : r173RotationUnit z) (a : F) (x : Quadratures p) :
    jointStep p g k b z (jointScale p a x) = jointScale p a (jointStep p g k b z x) := by
  apply joint_pair_ext p
  intro t
  rw [← joint_step_inverse p g k ho b z hz t,joint_pair_scale,joint_step_pair p g k ho b z hz,
    joint_step_pair p g k ho b z hz,joint_pair_scale]

private theorem split_solve (a d x y t : F) (hn : d*d+a*a = 𝟙)
    (hu : a*x+d*y=t) (hv : -d*x+a*y=𝟘) : x = a*t ∧ y = d*t := by
  let R := PE.var o
  let D := PE.var (s o)
  let X := PE.var (s (s o))
  let Y := PE.var (s (s (s o)))
  have he : a*(a*x+d*y)+(-d)*(-d*x+a*y) = (d*d+a*a)*x :=
    polyCheck_sound (lookup [a,d,x,y]) (show polyCheck
      (R*(R*X+D*Y)+(-D)*(-D*X+R*Y)) ((D*D+R*R)*X) = true from by decide +kernel)
  have hf : d*(a*x+d*y)+a*(-d*x+a*y) = (d*d+a*a)*y :=
    polyCheck_sound (lookup [a,d,x,y]) (show polyCheck
      (D*(R*X+D*Y)+R*(-D*X+R*Y)) ((D*D+R*R)*Y) = true from by decide +kernel)
  rw [hu,hv,hn,mul_zero,add_zero,one_mul] at he hf
  exact ⟨he.symm,hf.symm⟩

include ho hi in
theorem bare_split (b : TreeN) (x : H p) (h : B p (V p g o) x = 𝟘) :
    B p (cl104U p g k) (ewBridgeOutletStep p g k b x) =
      cl104A b * B p (cl104U p g k) x ∧
    B p (V p g (s o)) (ewBridgeOutletStep p g k b x) =
      cl104Beta b * B p (cl104U p g k) x := by
  have hu := cl104_step_pair p g k ho b (cl104U p g k) x
  have hv := cl104_step_pair p g k ho b (V p g o) x
  rw [cl104_step_u p g k ho hi,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left] at hu
  rw [cl104_step_v0 p g k ho hi,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,h] at hv
  exact split_solve _ _ _ _ _ (cl104_beta_sq b) hu hv

include ho in
theorem transport_arrow (b : TreeN) (x : Quadratures p) (u v : H p)
    (h : ewBridgeOutletStep p g k b u = v) :
    coeff p v (transport p g k b x) = coeff p u x := by
  rw [← h]
  exact Prod.ext (cl104_step_pair p g k ho b u x.1) (cl104_step_pair p g k ho b u x.2)

include ho in
theorem old_bin_shifts (b : TreeN) (z : C) (x : Quadratures p) (j : TreeN) :
    coeff p (V p g (s (s j))) (jointStep p g k b z x) = coeff p (V p g (s j)) x := by
  unfold jointStep
  rw [rotate_spectator p _ _ _ _ (cl104_gVU p g k ho _)]
  exact transport_arrow p g k ho b x _ _ (cl104_step_vs p g k ho b j)

def EmptyInput (x : Quadratures p) : Prop :=
  coeff p (V p g o) x = czero ∧ ∀ j, coeff p (ffLateralIn p g j) x = czero

include ho hi in
theorem no_reinjection (b : TreeN) (z : C) (x : Quadratures p) (h : EmptyInput p g x) :
    EmptyInput p g (jointStep p g k b z x) := by
  unfold jointStep
  constructor
  · rw [rotate_spectator p _ _ _ _ (cl104_gVU p g k ho _),
      transport_arrow p g k ho b x _ _ (cl104_step_w0 p g k hi b)]
    exact h.2 o
  · intro j
    rw [rotate_spectator p _ _ _ _ (cl104_gWU p g k hi _),
      transport_arrow p g k ho b x _ _ (cl104_step_ws p g k hi b j)]
    exact h.2 (s j)

include ho hi in
theorem joint_split (b : TreeN) (z : C) (x : Quadratures p) (h : EmptyInput p g x) :
    coeff p (cl104U p g k) (jointStep p g k b z x) =
      M z (M (creal (cl104A b)) (coeff p (cl104U p g k) x)) ∧
    coeff p (V p g (s o)) (jointStep p g k b z x) =
      M (creal (cl104Beta b)) (coeff p (cl104U p g k) x) := by
  have hr := bare_split p g k ho hi b x.1 (congrArg Prod.fst h.1)
  have ht := bare_split p g k ho hi b x.2 (congrArg Prod.snd h.1)
  unfold jointStep
  rw [rotate_read p _ _ _ (cl104_gUU p g k),rotate_spectator p _ _ _ _ (cl104_gVU p g k ho _),
    creal_scale,creal_scale]
  exact ⟨congrArg (M z) (Prod.ext hr.1 ht.1),Prod.ext hr.2 ht.2⟩

def orbit (b : TreeN) (initial z : C) (n : TreeN) : Quadratures p :=
  UnaryPath.iterate (jointStep p g k b z) n (embed p (cl104U p g k) initial)

theorem orbit_succ (b : TreeN) (initial z : C) (n : TreeN) :
    orbit p g k b initial z (s n) = jointStep p g k b z (orbit p g k b initial z n) := rfl

include ho hi in
theorem orbit_empty (b : TreeN) (initial z : C) (n : TreeN) :
    EmptyInput p g (orbit p g k b initial z n) := by
  induction n with
  | nil =>
    change EmptyInput p g (embed p (cl104U p g k) initial)
    unfold EmptyInput embed coeff
    simp only [omegaHaarCompletion_pair_scale_right,cl104_gVU p g k ho,cl104_gWU p g k hi,mul_zero]
    exact ⟨rfl,fun _ => rfl⟩
  | cons d n ih =>
    cases d
    exact no_reinjection p g k ho hi b z _ ih

private theorem cmul_swap (x y t : C) : M x (M y t) = M y (M x t) := by
  rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm x y,r173Rotation_mul_assoc]

include ho hi in
theorem orbit_source (b : TreeN) (initial z : C) (n : TreeN) :
    coeff p (cl104U p g k) (orbit p g k b initial z n) =
      M (creal (cl104Pow (cl104A b) n)) (outletPhase initial z n) := by
  induction n with
  | nil =>
    change coeff p (cl104U p g k) (embed p (cl104U p g k) initial) = M U (M initial U)
    rw [r173Rotation_mul_one,r173Rotation_mul_comm U,r173Rotation_mul_one]
    simp only [coeff,embed,omegaHaarCompletion_pair_scale_right,cl104_gUU,mul_one]
  | cons d n ih =>
    cases d
    change coeff p (cl104U p g k) (orbit p g k b initial z (s n)) =
      M (creal (cl104Pow (cl104A b) (s n))) (outletPhase initial z (s n))
    rw [orbit_succ,(joint_split p g k ho hi b z _ (orbit_empty p g k ho hi b initial z n)).1,ih,
      cl104_pow_succ,← r173Rotation_mul_assoc (creal (cl104A b)),← creal_mul,cmul_swap z]
    unfold outletPhase
    rw [r240_power_succ,cmul_swap initial z]

def pulse (b n : TreeN) : F := cl104Beta b * cl104Pow (cl104A b) n

def fresh (b : TreeN) (initial z : C) (n : TreeN) : C :=
  coeff p (V p g (s o)) (orbit p g k b initial z (s n))

include ho hi in
theorem orbit_fresh (b : TreeN) (initial z : C) (n : TreeN) :
    fresh p g k b initial z n = M (creal (pulse b n)) (outletPhase initial z n) := by
  unfold fresh pulse
  rw [orbit_succ,(joint_split p g k ho hi b z _ (orbit_empty p g k ho hi b initial z n)).2,
    orbit_source p g k ho hi,← r173Rotation_mul_assoc,← creal_mul]

include ho in
theorem history_stable (b : TreeN) (initial z : C) (n j : TreeN) :
    coeff p (V p g (s j)) (UnaryPath.iterate (jointStep p g k b z) j
      (orbit p g k b initial z (s n))) = fresh p g k b initial z n := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    change coeff p (V p g (s (s j))) (jointStep p g k b z
      (UnaryPath.iterate (jointStep p g k b z) j (orbit p g k b initial z (s n)))) = _
    rw [old_bin_shifts p g k ho,ih]

include p g in
theorem pulse_square (b n : TreeN) :
    pulse b n*pulse b n = outletMass (nativeOutletSurvival b) n := by
  have hh := native_outlet_emission_weight p g b n
  rw [omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (V p g TreeN.one),
    cl104_gVV,mul_one] at hh
  exact hh

include ho hi in
theorem fresh_mass (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    r173RotationNorm (fresh p g k b initial z n) = outletMass (nativeOutletSurvival b) n := by
  rw [orbit_fresh p g k ho hi,r173Rotation_norm_mul,outlet_phase_unit initial z h0 hz,mul_one]
  change pulse b n*pulse b n+𝟘*𝟘 = _
  rw [zero_mul,add_zero,pulse_square p g]

include ho hi in
theorem every_bin_positive (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    𝟘 < r173RotationNorm (fresh p g k b initial z n) := by
  rw [fresh_mass p g k ho hi b initial z h0 hz]
  exact native_outlet_emission_positive b n

theorem source_power_square (a : F) (n : TreeN) :
    cl104Pow (a*a) n = cl104Pow a n * cl104Pow a n := by
  induction n with
  | nil => exact (mul_one (𝟙 : F)).symm
  | cons d n ih =>
    cases d
    change cl104Pow (a*a) (s n) = cl104Pow a (s n)*cl104Pow a (s n)
    rw [cl104_pow_succ,cl104_pow_succ,ih,mul_mul_mul_comm a a (cl104Pow a n)]

include ho hi in
theorem source_energy (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    r173RotationNorm (coeff p (cl104U p g k) (orbit p g k b initial z n)) =
      cl104Pow (nativeOutletSurvival b) n := by
  rw [orbit_source p g k ho hi,r173Rotation_norm_mul,outlet_phase_unit initial z h0 hz,mul_one]
  change cl104Pow (cl104A b) n*cl104Pow (cl104A b) n + 𝟘*𝟘 = _
  rw [zero_mul,add_zero,← source_power_square]
  rfl

variable (d : FFLateralSite) (hd : d.arity = o)
    (f a : TreeN) (c : Child (r248Arity a))

def feederEnergy (side : Bool) (x : C) : F :=
  E (ffFoilFeederAnchor d) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor d)
    (ffDRPRegisterCut d side) (c109State d a f o c x.1 x.2))

private theorem square_factor (r x y : F) :
    (r*x+r*y)*(r*x+r*y)*c109Half = (r*r)*((x+y)*(x+y)*c109Half) := by
  rw [← left_distrib,mul_mul_mul_comm r (x+y) r,mul_assoc (r*r)]

include hd in
theorem feeder_split (x : C) (hx : r173RotationUnit x) (t : F) :
    feederEnergy d f a c false (M (creal t) x) = (t*t)*responseWeight x ∧
    feederEnergy d f a c true (M (creal t) x) = (t*t)*complementaryWeight x := by
  rw [creal_scale,rotating_register_weight x hx,rotating_complementary_weight x hx]
  have hh := c109_feeder_register_energies d hd a f o c (t*x.1) (t*x.2)
  refine ⟨hh.1.trans (square_factor t x.1 x.2),hh.2.trans ?_⟩
  rw [← mul_neg,square_factor]

def recorded (b : TreeN) (initial z : C) (side : Bool) (n : TreeN) : F :=
  feederEnergy d f a c side (fresh p g k b initial z n)

include ho hi hd in
theorem recorded_energy (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    recorded p g k d f a c b initial z false n =
      outletMass (nativeOutletSurvival b) n*responseWeight (outletPhase initial z n) ∧
    recorded p g k d f a c b initial z true n =
      outletMass (nativeOutletSurvival b) n*complementaryWeight (outletPhase initial z n) := by
  unfold recorded
  rw [orbit_fresh p g k ho hi,← pulse_square p g]
  exact feeder_split d hd f a c _ (outlet_phase_unit initial z h0 hz n) _

def prefixRead (b : TreeN) (initial z : C) (side : Bool) (n : TreeN) : F :=
  sumRL (omegaChildPrefix n) (recorded p g k d f a c b initial z side)

include ho hi hd in
theorem recorded_prefix (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    let l := prefixRead p g k d f a c b initial z false n
    let r := prefixRead p g k d f a c b initial z true n
    let m := (M (csq initial) (outletFiniteMoment (nativeOutletSurvival b) z n)).2
    let remaining := r173RotationNorm (coeff p (cl104U p g k) (orbit p g k b initial z n))
    l = (𝟙+ -remaining+m)*c109Half ∧ r = (𝟙+ -remaining+ -m)*c109Half ∧
    l+r+remaining = 𝟙 := by
  have hl : recorded p g k d f a c b initial z false =
      fun j => outletMass (nativeOutletSurvival b) j*responseWeight (outletPhase initial z j) :=
    funext (fun j => (recorded_energy p g k ho hi d hd f a c b initial z h0 hz j).1)
  have hr : recorded p g k d f a c b initial z true =
      fun j => outletMass (nativeOutletSurvival b) j*complementaryWeight (outletPhase initial z j) :=
    funext (fun j => (recorded_energy p g k ho hi d hd f a c b initial z h0 hz j).2)
  dsimp only [prefixRead]
  rw [source_energy p g k ho hi b initial z h0 hz,hl,hr]
  exact outlet_register_prefix (nativeOutletSurvival b) initial z n

private theorem split_prefix (w : TreeN → F) (n : TreeN) :
    sumRL (omegaChildPrefix (s n)) w = w o + sumRL (omegaChildPrefix n) (fun j => w (s j)) := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change w (s n) + sumRL (omegaChildPrefix (s n)) w =
      w o + (w (s n) + sumRL (omegaChildPrefix n) (fun j => w (s j)))
    rw [ih,add_left_comm]

def simultaneousRead (side : Bool) (x : Quadratures p) (n : TreeN) : F :=
  sumRL (omegaChildPrefix n) (fun j => feederEnergy d f a c side (coeff p (V p g (s j)) x))

include ho in
theorem simultaneous_prefix (b : TreeN) (initial z : C) (side : Bool) (n : TreeN) :
    simultaneousRead p g d f a c side (orbit p g k b initial z n) n =
      prefixRead p g k d f a c b initial z side n := by
  induction n with
  | nil => exact Eq.refl (𝟘 : F)
  | cons h n ih =>
    cases h
    change simultaneousRead p g d f a c side (orbit p g k b initial z (s n)) (s n) =
      recorded p g k d f a c b initial z side n + prefixRead p g k d f a c b initial z side n
    unfold simultaneousRead
    rw [split_prefix]
    apply congrArg (fun t => recorded p g k d f a c b initial z side n + t)
    rw [← ih]
    unfold simultaneousRead
    apply sumRL_congr
    intro j _
    rw [orbit_succ,old_bin_shifts p g k ho]

include ho hi hd in
theorem simultaneous_ledger (b : TreeN) (initial z : C) (h0 : r173RotationUnit initial)
    (hz : r173RotationUnit z) (n : TreeN) :
    let x := orbit p g k b initial z n
    let l := simultaneousRead p g d f a c false x n
    let r := simultaneousRead p g d f a c true x n
    let m := (M (csq initial) (outletFiniteMoment (nativeOutletSurvival b) z n)).2
    let remaining := r173RotationNorm (coeff p (cl104U p g k) x)
    l = (𝟙+ -remaining+m)*c109Half ∧ r = (𝟙+ -remaining+ -m)*c109Half ∧
    l+r+remaining = 𝟙 := by
  dsimp only
  rw [simultaneous_prefix p g k ho,simultaneous_prefix p g k ho]
  exact recorded_prefix p g k ho hi d hd f a c b initial z h0 hz n

include ho hi hd in
theorem first_both_positive (b : TreeN) (z : C) (hz : r173RotationUnit z) :
    𝟘 < recorded p g k d f a c b U z false o ∧ 𝟘 < recorded p g k d f a c b U z true o := by
  obtain ⟨hl,hr⟩ := recorded_energy p g k ho hi d hd f a c b U z r173Rotation_one_unit hz o
  have he : outletPhase U z o = U := r173Rotation_mul_one U
  rw [hl,hr,he]
  have hw : responseWeight U = c109Half := outletComparisonValue.1
  have hv : complementaryWeight U = c109Half := by
    change (𝟙 + -(M U U).2)*c109Half = _
    rw [r173Rotation_mul_one]
    change (𝟙 + -(𝟘 : F))*c109Half = _
    rw [neg_zero,add_zero,one_mul]
  rw [hw,hv]
  have hp := TreeR.mul_pos (native_outlet_emission_positive b o) c109_half_pos
  exact ⟨hp,hp⟩

def diagonal : C := (r84C_sqrtR c109Half,r84C_sqrtR c109Half)

theorem diagonal_unit : r173RotationUnit diagonal := by
  unfold diagonal r173RotationUnit r173RotationNorm
  dsimp only
  rw [r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos),c109_half_double]

theorem diagonal_weights :
    responseWeight diagonal = 𝟙 ∧ complementaryWeight diagonal = 𝟘 ∧
    responseWeight (J diagonal) = 𝟘 ∧ complementaryWeight (J diagonal) = 𝟙 := by
  have hh : (csq diagonal).2 = 𝟙 :=
    (congrArg (fun t : F => t+t) (r84C_sqrtR_square _ (TreeR.le_of_lt c109_half_pos))).trans c109_half_double
  have hc : (csq (J diagonal)).2 = -𝟙 := by
    change -(r84C_sqrtR c109Half)*r84C_sqrtR c109Half + r84C_sqrtR c109Half*(-r84C_sqrtR c109Half) = _
    rw [neg_mul,mul_neg,← neg_add]
    exact congrArg (fun t : F => -t) hh
  unfold responseWeight complementaryWeight
  rw [hh,hc,neg_neg,add_neg_cancel,zero_mul,right_distrib,one_mul,c109_half_double]
  exact ⟨rfl,rfl,rfl,rfl⟩

include ho hi hd in
theorem orientation_control (b : TreeN) :
    let m := outletMass (nativeOutletSurvival b) TreeN.one
    let read := recorded p g k d f a c b U
    fresh p g k b U diagonal o = fresh p g k b U (J diagonal) o ∧
    𝟘 < m ∧ read diagonal false TreeN.one = m ∧ read diagonal true TreeN.one = 𝟘 ∧
    read (J diagonal) false TreeN.one = 𝟘 ∧ read (J diagonal) true TreeN.one = m := by
  have h0 := r173Rotation_one_unit
  obtain ⟨hl,hr⟩ := recorded_energy p g k ho hi d hd f a c b U diagonal h0 diagonal_unit TreeN.one
  obtain ⟨hl',hr'⟩ := recorded_energy p g k ho hi d hd f a c b U (J diagonal) h0
    (r173Rotation_inv_unit _ diagonal_unit) TreeN.one
  have he : ∀ z : C, outletPhase U z TreeN.one = z := by
    intro z
    unfold outletPhase
    rw [r240_power_one,r173Rotation_mul_comm U,r173Rotation_mul_one]
  obtain ⟨h1,h2,h3,h4⟩ := diagonal_weights
  rw [he,h1,mul_one] at hl
  rw [he,h2,mul_zero] at hr
  rw [he,h3,mul_zero] at hl'
  rw [he,h4,mul_one] at hr'
  refine ⟨?_,native_outlet_emission_positive b TreeN.one,hl,hr,hl',hr'⟩
  rw [orbit_fresh p g k ho hi,orbit_fresh p g k ho hi]
  rfl

def quadrature : C := (𝟘,𝟙)

theorem quadrature_unit : r173RotationUnit quadrature := by
  change (𝟘 : F)*𝟘+𝟙*𝟙 = 𝟙
  rw [zero_mul,zero_add,one_mul]

theorem quadrature_weights (z : C) :
    responseWeight (M quadrature z) = complementaryWeight z ∧
    complementaryWeight (M quadrature z) = responseWeight z := by
  have he : (csq (M quadrature z)).2 = -(csq z).2 := by
    change (csq (M (𝟘,𝟙) z)).2 = -(csq z).2
    rw [r179Complex_i_mul]
    change z.1*(-z.2)+(-z.2)*z.1 = -(z.2*z.1+z.1*z.2)
    rw [mul_neg,neg_mul,add_comm,neg_add]
  unfold responseWeight complementaryWeight
  rw [he,neg_neg]
  exact ⟨rfl,rfl⟩

include ho hi hd in
theorem same_step_axis_swap (b : TreeN) (z : C) (hz : r173RotationUnit z) (n : TreeN) :
    recorded p g k d f a c b quadrature z false n = recorded p g k d f a c b U z true n ∧
    recorded p g k d f a c b quadrature z true n = recorded p g k d f a c b U z false n := by
  obtain ⟨hl,hr⟩ := recorded_energy p g k ho hi d hd f a c b U z r173Rotation_one_unit hz n
  obtain ⟨hl',hr'⟩ := recorded_energy p g k ho hi d hd f a c b quadrature z quadrature_unit hz n
  rw [hl,hr,hl',hr']
  unfold outletPhase
  rw [r173Rotation_mul_comm U,r173Rotation_mul_one,(quadrature_weights _).1,(quadrature_weights _).2]
  exact ⟨rfl,rfl⟩

include ho hi hd in
theorem same_step_control (b : TreeN) :
    let m := outletMass (nativeOutletSurvival b) TreeN.one
    let read := recorded p g k d f a c b
    (∀ side, read U diagonal side o = read quadrature diagonal side o) ∧
    𝟘 < m ∧ read U diagonal false TreeN.one = m ∧ read U diagonal true TreeN.one = 𝟘 ∧
    read quadrature diagonal false TreeN.one = 𝟘 ∧ read quadrature diagonal true TreeN.one = m := by
  obtain ⟨_,hm,hl,hr,_,_⟩ := orientation_control p g k ho hi d hd f a c b
  have hs := same_step_axis_swap p g k ho hi d hd f a c b diagonal diagonal_unit
  refine ⟨?_,hm,hl,hr,(hs TreeN.one).1.trans hr,(hs TreeN.one).2.trans hl⟩
  have he : recorded p g k d f a c b U diagonal false o = recorded p g k d f a c b U diagonal true o := by
    obtain ⟨h1,h2⟩ := recorded_energy p g k ho hi d hd f a c b U diagonal r173Rotation_one_unit diagonal_unit o
    have hh : outletPhase U diagonal o = U := r173Rotation_mul_one U
    rw [h1,h2,hh]
    unfold responseWeight complementaryWeight csq
    rw [r173Rotation_mul_one]
    change _ = _*((𝟙 + -(𝟘 : F))*c109Half)
    rw [neg_zero]
    rfl
  intro side
  cases side
  · exact he.trans (hs o).1.symm
  · exact he.symm.trans (hs o).2.symm

include hd f c in
theorem feeder_power_both_lit (n : TreeN) :
    let z := r240Powers (ffFoilAdjacentCoord a) n
    𝟘 < responseWeight z * complementaryWeight z := by
  have hz : r173RotationUnit (ffFoilAdjacentCoord a) := r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes a c)
  have he := (c109_axis_fed_records_both_lit d hd a f o n c).2.1
  obtain ⟨hl,hr⟩ := c109_feeder_register_energies d hd a f o c (r240Powers (ffFoilAdjacentCoord a) n).1
    (r240Powers (ffFoilAdjacentCoord a) n).2
  rw [hl,hr] at he
  dsimp only
  rw [rotating_register_weight _ (power_unit _ hz n),rotating_complementary_weight _ (power_unit _ hz n)]
  exact he

include ho hi hd in
theorem adjacent_always_both_lit (b n : TreeN) :
    𝟘 < recorded p g k d f a c b U (ffFoilAdjacentCoord a) false n *
      recorded p g k d f a c b U (ffFoilAdjacentCoord a) true n := by
  have hz : r173RotationUnit (ffFoilAdjacentCoord a) := r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes a c)
  obtain ⟨hl,hr⟩ := recorded_energy p g k ho hi d hd f a c b U _ r173Rotation_one_unit hz n
  rw [hl,hr,mul_mul_mul_comm]
  unfold outletPhase
  rw [r173Rotation_mul_comm U,r173Rotation_mul_one]
  have hm := native_outlet_emission_positive b n
  exact TreeR.mul_pos (TreeR.mul_pos hm hm) (feeder_power_both_lit d hd f a c n)

#print axioms joint_step_pair
#print axioms joint_step_add
#print axioms joint_step_scale
#print axioms joint_step_inverse
#print axioms joint_inverse_step
#print axioms orbit_source
#print axioms orbit_fresh
#print axioms history_stable
#print axioms every_bin_positive
#print axioms recorded_energy
#print axioms simultaneous_ledger
#print axioms first_both_positive
#print axioms orientation_control
#print axioms same_step_control
#print axioms adjacent_always_both_lit

end CNNA.PaperFRotatingOutlet
