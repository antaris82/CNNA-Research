import Phase3_0266.Res17Time

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pulse loaded pilot control)
open CNNA.Radiative (orbit)
open CNNA.ContactTreeN (turn recip denominator recip_spec)
open LocalStar.Rootless.ResponseDynamics
open LocalStar.Rootless.PaperG.Dynamics

namespace CNNA.Res17Time

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => omegaHaarCompletion_difference
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)

private theorem add_fixed (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (t : F) (x y z : V p) (hz : K z = Z p) (hm : midpoint p K t x y) :
    midpoint p K t (A p z x) (A p z y) := by
    have hc : M p (A p z y) (A p z x) = M p y x := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            CRing.add_sub_add_left]
    unfold midpoint at hm ⊢
    rw [hc,hm,omegaHaarSkewOperator_add p K hk,omegaHaarSkewOperator_add p K hk,
        omegaHaarSkewOperator_add p K hk z,omegaHaarSkewOperator_add p K hk z,hz,
        omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]

private theorem unique (K : R165Endo p) (hk : OmegaHaarSkewOperator p K)
    (t : F) (x y z : V p) (hm : midpoint p K t x y) (hn : midpoint p K t x z) : y = z := by
    apply (omegaHaarCompletion_difference_zero_iff p y z).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,midpoint_pair p K hk _ _ _ _ _ hm hm,
        midpoint_pair p K hk _ _ _ _ _ hm hn,midpoint_pair p K hk _ _ _ _ _ hn hm,
        midpoint_pair p K hk _ _ _ _ _ hn hn,add_neg_cancel]

private theorem parameters (t : F) :
    (turn t).1 + -𝟙 = -t*(turn t).2 ∧ (turn t).2 = -(-t*((turn t).1+𝟙)) := by
    let x := PE.var o
    let y := PE.var i
    let a := (PE.one+ -(x*x))*y
    let d := (x+x)*y
    let w := (PE.one+x*x)*y
    have ha : (turn t).1 + -(denominator t * recip t) = -t*(turn t).2 :=
        polyCheck_sound (lookup [t,recip t])
            (show polyCheck (a + -w) (-x*d) = true by decide +kernel)
    have hd : (turn t).2 = -(-t*((turn t).1+denominator t*recip t)) :=
        polyCheck_sound (lookup [t,recip t])
            (show polyCheck d (-(-x*(a+w))) = true by decide +kernel)
    rw [recip_spec] at ha hd
    exact ⟨ha,hd⟩

theorem ambient_midpoint (a d : V p) (hf : r170OrthonormalFrame p a d)
    (t : F) (x : V p) :
    midpoint p (r175SimpleAction p a d) (-t) x (r174AmbientRotation p a d (turn t) x) := by
    let z := r174PlaneComplement p a d x
    let y := r174PlaneProjection p a d x
    obtain ⟨ha,hd⟩ := r174Complement_coord p a d x hf
    have hz : r175SimpleAction p a d z = Z p := by
        rw [r175SimpleAction,show z = r174PlaneComplement p a d x from rfl,ha,hd,neg_zero,
            r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_zero]
    have he : A p z y = x := by
        apply omegaHaarCompletion_pair_ext p
        intro w
        change B p w (A p (M p x y) y) = _
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
            LocalStar.sub_add_cancel']
    have hm := (plane_midpoint_iff p a d hf (turn t) (-t)).mpr (parameters t) y
        ⟨B p x a,B p x d,rfl⟩
    have hh := add_fixed p _ (r175SimpleAction_skew p a d) _ _ _ z hz hm
    rw [he,show y = r169Frame p a d (B p x a) (B p x d) from rfl,
        r173RotationAction_coordinates _ _ _ _ hf] at hh
    exact hh

local notation "h" => ClockInlet.inlet c.g.second
local notation "O" => orbit p c b
local notation "W" => ffLateralIn p c.g.second
local notation "P" => pulse p c
local notation "L" => mode p c.g.first c.l o
local notation "G" => cl104U p c.g.first c.k
local notation "J" => r175SimpleAction p L G

theorem contact_iff (x y : V p) :
    y = Radiative.contact p c x ↔ midpoint p J (-(control p c x)) x y := by
    have hm := ambient_midpoint p L G (Radiative.frame p c) (control p c x) x
    constructor
    · rintro rfl
      exact hm
    · intro hy
      exact unique p J (r175SimpleAction_skew p L G) _ _ _ _ hy hm

theorem timed_contact (x : V p) (n : TreeN) :
    let a := B p (W o) (O x n)
    let d := B p (W i) (O x n)
    let u := pilot p c x
    (∀ y, y = Radiative.contact p c (O x (s n)) ↔ midpoint p J (-(u*a)) (O x (s n)) y) ∧
    (∀ y, y = Radiative.contact p c (O x (s (s n))) ↔ midpoint p J (-(u*d)) (O x (s (s n))) y) := by
    obtain ⟨ha,hd⟩ := next_pair p c b x n
    dsimp only
    rw [ha,hd]
    constructor
    · intro y
      rw [contact_iff,LoadedContact.control,Radiative.pilot_orbit]
    · intro y
      rw [contact_iff,LoadedContact.control,Radiative.pilot_orbit]

theorem exchange_loaded (k : TreeN) (hk : TreeN.PathLT i k) (r u t : F) (y : V p) :
    y = P r u t i ↔ midpoint p (r181AlgebraRep p
        (clockBracket p h k (hArmBoost p h))) 𝟙 (P r u t o) y := by
    rw [ClockGeometry.turn_from_cut p h k hk]
    let K := ClockGeometry.turn p h
    have hz : K (loaded p c r u) = Z p := by
        have hw (j : TreeN) : B p (loaded p c r u) (ffLateralOut p h j) = 𝟘 := by
            change B p (loaded p c r u) (W j) = _
            rw [omegaHaarCompletion_pair_comm]
            simp only [loaded,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_scale_right,LoadedContact.inlet_orth,mul_zero,add_zero]
        rw [show K = ClockGeometry.turn p h from rfl,ClockGeometry.turn,r175SimpleAction,
            hw,hw,neg_zero,r169Frame,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add,omegaHaarCompletion_scale_zero]
    have hs : OmegaHaarSkewOperator p K := ClockGeometry.turn_skew p h
    have hw : midpoint p K 𝟙 (W o) (W i) := ClockGeometry.turn_contact p h
    have hd : M p (S p t (W i)) (S p t (W o)) = S p t (M p (W i) (W o)) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
    have hm : midpoint p K 𝟙 (S p t (W o)) (S p t (W i)) := by
        unfold midpoint at hw ⊢
        rw [hd,hw,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_one,
            ← omegaHaarCompletion_scale_add,omegaHaarSkewOperator_scale p _ hs]
    have hh := add_fixed p K hs 𝟙 _ _ _ hz hm
    constructor
    · rintro rfl
      exact hh
    · intro hy
      exact unique p K hs 𝟙 _ _ _ hy hh

end CNNA.Res17Time
