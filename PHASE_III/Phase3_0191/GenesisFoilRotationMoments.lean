import Phase3_0183.GenesisDRPStationaryPort

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "U" => omegaHaarCompletion_responseStep
local notation "two" => omegaRealTwo

def ffFoilSeedCut (g : FFLateralSite) : OmegaHaarAnchorIndex := ffBufferRead g.node g.arity g.out

def ffFoilSeedState (p : N) (g : FFLateralSite) (f : TreeN) (a t : F) : H p :=
    A p (S p a (ffLateralOut p g o)) (S p t (ffRecordTransverse p g f))

def ffFoilSeedStep (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
    U p (ffFoilSeedCut g) (ffRecordForeign g f) x

theorem ff_foil_rotation_native_step (p : N) (g : FFLateralSite)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t : F) :
    ffFoilSeedStep p g f (ffFoilSeedState p g f a t) =
      ffFoilSeedState p g f (ffDRPEmit g f a t) (ffDRPNext g f a t) := by
    let l := ffRecordAngle g f
    let M := ffLateralOut p g o
    let Z := ffRecordTransverse p g f
    let R := U p (ffFoilSeedCut g) (ffRecordForeign g f)
    let d := two*((𝟙+-l)*l)
    have hm := ff_record_foreign_angle_mode p g f hf
    change R (A p (S p a M) (S p t Z)) = _
    have hR₁ : ∀ x y, R (A p x y) = A p (R x) (R y) :=
        fun x y => r247_iter_add_vec p _ _ TreeN.one x y
    have hR₂ : ∀ x α, R (S p α x) = S p α (R x) :=
        fun x α => r247_iter_scale p _ _ TreeN.one x α
    rw [hR₁,hR₂,hR₂]
    have hM : R M = A p (S p (ffRecordSelfAmplitude g f) M) (S p (-two) Z) := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        unfold R
        dsimp only [ffFoilSeedCut,M,l]
        rw [r240_mode_step_U_pair p _ _ _ _ y hm, omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]
        rfl
    have hZ : R Z = A p (S p d M) (S p (ffRecordSelfAmplitude g f) Z) := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        change B p y (R (omegaHaarAngleTransverse p (ffRecordForeign g f) l M)) = _
        unfold R
        dsimp only [ffFoilSeedCut,M,l]
        rw [r240_mode_step_Z_pair p _ _ _ _ y hm, omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
        rfl
    rw [hM,hZ]
    unfold ffFoilSeedState ffDRPEmit ffDRPNext
    change _ = A p (S p (a*ffRecordSelfAmplitude g f+t*d) M)
      (S p (a*(-two)+t*ffRecordSelfAmplitude g f) Z)
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      right_distrib,left_distrib,mul_assoc]
    exact add_add_add_comm _ _ _ _

theorem ff_foil_rotation_native_energies (p : N) (g : FFLateralSite)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t : F) :
    E p (ffFoilSeedState p g f a t) = a*a+(t*t)*((𝟙+-ffRecordAngle g f)*ffRecordAngle g f) ∧
    E p (P p (ffFoilSeedCut g) (ffFoilSeedState p g f a t)) = a*a := by
    let l := ffRecordAngle g f
    let M := ffLateralOut p g o
    let Z := ffRecordTransverse p g f
    let zero := omegaHaarCompletion_zero p
    have hm : P p (ffFoilSeedCut g) M = M := ff_buffer_read_same p g.node g.arity g.out o
    have hz : P p (ffFoilSeedCut g) Z = zero := ff_record_foreign_transverse_dark p g f hf
    have hM : B p M M = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 o
    have hZ : B p Z Z = (𝟙+-l)*l := by
        rw [omegaHaarCompletion_pair_self]
        exact ff_record_foreign_transverse_energy p g f hf
    have horth : B p M Z = 𝟘 := by
        calc
            _ = B p (P p (ffFoilSeedCut g) M) Z := congrArg (fun x => B p x Z) hm.symm
            _ = B p M (P p (ffFoilSeedCut g) Z) := omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
            _ = _ := by rw [hz]; exact omegaHaarCompletion_pair_zero_right p M
    constructor
    · change E p (A p (S p a M) (S p t Z)) = a*a+(t*t)*((𝟙+-l)*l)
      rw [← omegaHaarCompletion_pair_self]
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
      rw [omegaHaarCompletion_pair_comm p Z M,hM,hZ,horth]
      simp only [mul_zero,mul_one,add_zero,zero_add,mul_assoc]
    · change E p (P p (ffFoilSeedCut g) (A p (S p a M) (S p t Z))) = _
      rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,hm,hz,omegaHaarCompletion_scale_zeroVector,
          omegaHaarCompletion_add_zero,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,hM,mul_one]

def ffFoilSeedCoords (g : FFLateralSite) (f : TreeN) (a t : F) : TreeN → F × F
  | [] => (a,t)
  | _::n => let x := ffFoilSeedCoords g f a t n; (ffDRPEmit g f x.1 x.2,ffDRPNext g f x.1 x.2)

theorem ff_foil_rotation_actual_orbit (p : N) (g : FFLateralSite)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t : F) (n : TreeN) :
    let T := ffFoilSeedCoords g f a t n
    UnaryPath.iterate (ffFoilSeedStep p g f) n (ffFoilSeedState p g f a t) =
      ffFoilSeedState p g f T.1 T.2 := by
    dsimp only
    induction n with
    | nil => rfl
    | cons hd n ih =>
        rw [show UnaryPath.iterate (ffFoilSeedStep p g f) (hd::n) (ffFoilSeedState p g f a t) =
          ffFoilSeedStep p g f (UnaryPath.iterate (ffFoilSeedStep p g f) n (ffFoilSeedState p g f a t)) from rfl,ih]
        exact ff_foil_rotation_native_step p g f hf _ _

theorem ff_foil_rotation_actual_energy_isometry (p : N) (g : FFLateralSite)
    (f : TreeN) (n : TreeN) (x : H p) :
    E p (UnaryPath.iterate (ffFoilSeedStep p g f) n x) = E p x := by
    induction n with
    | nil => rfl
    | cons hd n ih =>
        change E p (U p _ _ (UnaryPath.iterate (ffFoilSeedStep p g f) n x)) = _
        rw [omegaHaarCompletion_responseStep_energy,ih]

open LocalStar.PolyId

private def r₂ : F := 𝟙+𝟙
private def r₃ : F := r₂+𝟙
private def r₄ : F := r₂*r₂
private def r₆ : F := r₂*r₃
private def e₀ : PE := PE.var o
private def e₁ : PE := PE.var (TreeN.succ o)
private def e₂ : PE := PE.var (TreeN.succ (TreeN.succ o))
private def e₃ : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ o)))
private def e₄ : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ o))))
private def p₂ : PE := PE.one+PE.one
private def p₃ : PE := p₂+PE.one
private def p₄ : PE := p₂*p₂
private def p₆ : PE := p₂*p₃
private def dH (d f k : PE) : PE := d*d+ -(k*(f*f))
private def dA (d f k c u : PE) : PE := c*d+ -(k*(u*f))
private def dB (d f c u : PE) : PE := u*d+c*f
private def dC (k c u : PE) : PE := c*c+ -(k*(u*u))
private def dJ (d f k : PE) : PE := -p₃*dH d f k+p₄*(d*f)

private theorem fourth_phase_cert :
    polyCheck (dJ (dA e₀ e₁ e₂ e₃ e₄) (dB e₀ e₁ e₃ e₄) e₂)
      ((-p₃*dC e₂ e₃ e₄+p₄*(e₃*e₄))*dH e₀ e₁ e₂+
        (-p₃*(-(p₄*(e₂*(e₃*e₄))))+p₄*dC e₂ e₃ e₄)*(e₀*e₁)) = true := by decide +kernel

private theorem combine_phase_cert :
    polyCheck (p₃*e₀+p₄*e₁) ((-p₃*e₀+p₄*e₁)+p₆*e₀) = true := by decide +kernel

def ffFoilSeedFourth (d f k : F) : F := d*d+ -(k*(f*f))

def ffFoilSeedBoundary (d f k : F) : F := -r₃*ffFoilSeedFourth d f k+r₄*(d*f)

theorem ff_foil_rotation_harmonic_coboundary (d f k c u : F)
    (h₁ : -r₃*(c*c+ -(k*(u*u)))+r₄*(c*u) = r₃)
    (h₂ : -r₃*(-(r₄*(k*(c*u))))+r₄*(c*c+ -(k*(u*u))) = r₄) :
    ffFoilSeedBoundary (c*d+ -(k*(u*f))) (u*d+c*f) k =
      ffFoilSeedBoundary d f k+r₆*ffFoilSeedFourth d f k := by
    have hh : ffFoilSeedBoundary (c*d+ -(k*(u*f))) (u*d+c*f) k =
      (-r₃*(c*c+ -(k*(u*u)))+r₄*(c*u))*ffFoilSeedFourth d f k+
      (-r₃*(-(r₄*(k*(c*u))))+r₄*(c*c+ -(k*(u*u))))*(d*f) :=
      polyCheck_sound (ρ := lookup [d,f,k,c,u]) fourth_phase_cert
    rw [hh,h₁,h₂]
    exact polyCheck_sound (ρ := lookup [ffFoilSeedFourth d f k,d*f]) combine_phase_cert

def ffFoilHarmonicOrbit (k c u d f : F) : TreeN → F × F
  | [] => (d,f)
  | _::n =>
      let v := ffFoilHarmonicOrbit k c u d f n
      (c*v.1+ -(k*(u*v.2)),u*v.1+c*v.2)

def ffFoilHarmonicPrefix (g : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _::n => ffFoilHarmonicPrefix g n+g n

theorem ff_foil_rotation_harmonic_prefix (k c u d f : F)
    (h₁ : -r₃*(c*c+ -(k*(u*u)))+r₄*(c*u) = r₃)
    (h₂ : -r₃*(-(r₄*(k*(c*u))))+r₄*(c*c+ -(k*(u*u))) = r₄) (n : TreeN) :
    let a := ffFoilHarmonicOrbit k c u d f
    let j := fun m => ffFoilSeedFourth (a m).1 (a m).2 k
    ffFoilSeedBoundary (a n).1 (a n).2 k =
      ffFoilSeedBoundary d f k+r₆*ffFoilHarmonicPrefix j n := by
    dsimp only
    induction n with
    | nil =>
        change _ = _ + r₆*𝟘
        rw [mul_zero,add_zero]
        rfl
    | cons hd n ih =>
        let a := ffFoilHarmonicOrbit k c u d f
        have h := ff_foil_rotation_harmonic_coboundary (a n).1 (a n).2 k c u h₁ h₂
        change ffFoilSeedBoundary (c*(a n).1+ -(k*(u*(a n).2))) (u*(a n).1+c*(a n).2) k =
          ffFoilSeedBoundary d f k+r₆*(ffFoilHarmonicPrefix (fun m => ffFoilSeedFourth (a m).1 (a m).2 k) n +
            ffFoilSeedFourth (a n).1 (a n).2 k)
        rw [h,ih,left_distrib,add_assoc]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_rotation_native_step
#print axioms LocalStar.Rootless.ff_foil_rotation_native_energies
#print axioms LocalStar.Rootless.ff_foil_rotation_actual_orbit
#print axioms LocalStar.Rootless.ff_foil_rotation_actual_energy_isometry
#print axioms LocalStar.Rootless.ff_foil_rotation_harmonic_coboundary
#print axioms LocalStar.Rootless.ff_foil_rotation_harmonic_prefix
