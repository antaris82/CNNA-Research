import Phase3_0193.GenesisDRPRecordPullback

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "W" => ffDRPProtectedRounds
local notation "X" => ffDRPSourceOnly
local notation "ord" => (TreeN.succ (TreeN.succ TreeN.two))

theorem ff_foil_pulled_feedback_read_locked (p : N) (g : FFLateralSite) (f n : TreeN)
    (c : Bool) (x : H p) (T : H p → H p)
    (hi : ∀ u v, B p (T u) (T v) = B p u v)
    (hc : ffDRPPulledRecord p g f n c (T x) = T (ffDRPPulledRecord p g f n c x)) :
    E p (P p (ffDRPRegisterCut g c) (W p g f (T x) (ord+n))) =
      E p (P p (ffDRPRegisterCut g c) (W p g f x (ord+n))) := by
  calc
    _ = B p (T x) (ffDRPPulledRecord p g f n c (T x)) :=
      (ff_drp_pulled_record_observed_energy p g f n c (T x)).symm
    _ = B p x (ffDRPPulledRecord p g f n c x) := by rw [hc,hi]
    _ = _ := ff_drp_pulled_record_observed_energy p g f n c x

def ffFoilAxisTurn (p : N) (l r y : H p) : H p :=
  A p (S p (B p r y) l) (S p (-(B p l y)) r)

theorem ff_foil_axis_turn_tangent (p : N) (l r y : H p) :
    B p y (ffFoilAxisTurn p l r y) = 𝟘 := by
  unfold ffFoilAxisTurn
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p y l,
      omegaHaarCompletion_pair_comm p y r,neg_mul,
      mul_comm (B p l y) (B p r y),add_neg_cancel]

theorem ff_foil_axis_turn_left_pair (p : N) (l r : H p) (ho : B p l r = 𝟘) :
    B p l (ffFoilAxisTurn p l r (A p l r)) = B p l l * B p r r := by
  have hr := (omegaHaarCompletion_pair_comm p r l).trans ho
  unfold ffFoilAxisTurn
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,ho,mul_zero,add_zero,
      omegaHaarCompletion_pair_add_right,hr,zero_add,mul_comm (B p r r) (B p l l)]

theorem ff_foil_axis_turn_right_pair (p : N) (l r : H p) (ho : B p l r = 𝟘) :
    B p r (ffFoilAxisTurn p l r (A p l r)) = -(B p l l * B p r r) := by
  have hr := (omegaHaarCompletion_pair_comm p r l).trans ho
  unfold ffFoilAxisTurn
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,hr,mul_zero,zero_add,
      omegaHaarCompletion_pair_add_right,ho,add_zero,neg_mul]

theorem ff_foil_pulled_turn_left_pair (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n m : TreeN) :
    let x := X p g f a b
    let l := ffDRPPulledRecord p g f n false x
    let r := ffDRPPulledRecord p g f m true x
    B p l (ffFoilAxisTurn p l r x) = B p l l * B p r r := by
  let x := X p g f a b
  let l := ffDRPPulledRecord p g f n false x
  let r := ffDRPPulledRecord p g f m true x
  change B p l (ffFoilAxisTurn p l r x) = B p l l * B p r r
  have hc : A p l r = x := ff_drp_pulled_axes_complete p g h f hf a b n m
  have ho : B p l r = 𝟘 := ff_drp_pulled_axes_orthogonal p g h f hf a b n m
  calc
    _ = B p l (ffFoilAxisTurn p l r (A p l r)) :=
      congrArg (fun y => B p l (ffFoilAxisTurn p l r y)) hc.symm
    _ = _ := ff_foil_axis_turn_left_pair p l r ho

private def fp₀ : PE := PE.var TreeN.zero
private def fp₁ : PE := PE.var TreeN.one
private def fp₂ : PE := PE.var TreeN.two
private def fp₃ : PE := PE.var (TreeN.succ TreeN.two)
private def fp₄ : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def fpl (c d a b : PE) : PE := c*a+d*b
private def fpr (c d a b : PE) : PE := c*b + -(d*a)
private theorem foil_rotation_cert : polyCheck
    (fp₄*(fpl fp₀ fp₁ fp₂ fp₃*fpl fp₀ fp₁ fp₂ fp₃)+
      fp₄*(fpr fp₀ fp₁ fp₂ fp₃*fpr fp₀ fp₁ fp₂ fp₃))
    ((fp₀*fp₀+fp₁*fp₁)*(fp₄*(fp₂*fp₂)+fp₄*(fp₃*fp₃))) = true := by decide +kernel

theorem ff_foil_pulled_rotation_energy (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b c d : F) (hr : c*c+d*d = 𝟙) :
    E p (X p g f (c*a+d*b) (c*b + -(d*a))) = E p (X p g f a b) := by
  rw [ff_drp_calibrated_source_energy p g h f hf,
      ff_drp_calibrated_source_energy p g h f hf]
  have he : ffDRPRecordGain g f*((c*a+d*b)*(c*a+d*b)) +
      ffDRPRecordGain g f*((c*b + -(d*a))*(c*b + -(d*a))) =
      (c*c+d*d)*(ffDRPRecordGain g f*(a*a)+ffDRPRecordGain g f*(b*b)) :=
    polyCheck_sound (ρ := lookup [c,d,a,b,ffDRPRecordGain g f]) foil_rotation_cert
  rw [he,hr,one_mul]

private theorem foil_cayley_cert : polyCheck
    (((PE.one + -(fp₀*fp₀))*fp₁)*((PE.one + -(fp₀*fp₀))*fp₁)+
       ((fp₀+fp₀)*fp₁)*((fp₀+fp₀)*fp₁))
    ((fp₁*(PE.one+fp₀*fp₀))*(fp₁*(PE.one+fp₀*fp₀))) = true := by decide +kernel

theorem ff_foil_pulled_cayley_unit (k z : F) (hz : z*(𝟙+k*k) = 𝟙) :
    ((𝟙 + -(k*k))*z)*((𝟙 + -(k*k))*z)+((k+k)*z)*((k+k)*z) = 𝟙 := by
  have hh : ((𝟙 + -(k*k))*z)*((𝟙 + -(k*k))*z)+((k+k)*z)*((k+k)*z) =
      (z*(𝟙+k*k))*(z*(𝟙+k*k)) := polyCheck_sound (ρ := lookup [k,z]) foil_cayley_cert
  rw [hh,hz,one_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_pulled_feedback_read_locked
#print axioms LocalStar.Rootless.ff_foil_axis_turn_tangent
#print axioms LocalStar.Rootless.ff_foil_axis_turn_left_pair
#print axioms LocalStar.Rootless.ff_foil_axis_turn_right_pair
#print axioms LocalStar.Rootless.ff_foil_pulled_turn_left_pair
#print axioms LocalStar.Rootless.ff_foil_pulled_rotation_energy
#print axioms LocalStar.Rootless.ff_foil_pulled_cayley_unit
