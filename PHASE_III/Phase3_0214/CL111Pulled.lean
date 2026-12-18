import Phase3_0193.GenesisFoilPulledFeedback
import Phase3_0163.GenesisMassBoostCriterion
-- CL-111 (claim 52100372bbb649c6bccd4c4cf930be5e): accepted candidate file candidates/CL-111/52100372bbb649c6bccd4c4cf930be5e/Pulled.lean, body verbatim; integrated as native module Phase3_0214.CL111Pulled.

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "X" => ffDRPSourceOnly

def c111Turn (p : N) (l r : H p) : H p := ffFoilAxisTurn p l r (A p l r)

def c111Contrast (p : N) (d : F) (l r : H p) : H p :=
  S p (d*(B p l l + -B p r r)) (c111Turn p l r)

theorem c111_turn_eq (p : N) (l r : H p) (h : B p l r = 𝟘) :
    c111Turn p l r = A p (S p (B p r r) l) (S p (-(B p l l)) r) := by
  have hr := (omegaHaarCompletion_pair_comm p r l).trans h
  unfold c111Turn ffFoilAxisTurn
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hr,h,zero_add,add_zero]

theorem c111_tangent (p : N) (d : F) (l r : H p) :
    B p (A p l r) (c111Contrast p d l r) = 𝟘 := by
  unfold c111Contrast c111Turn
  rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_tangent,mul_zero]

theorem c111_swap (p : N) (d : F) (l r : H p) (h : B p l r = 𝟘) :
    c111Contrast p d r l = c111Contrast p d l r := by
  unfold c111Contrast
  rw [c111_turn_eq p l r h,c111_turn_eq p r l ((omegaHaarCompletion_pair_comm p r l).trans h)]
  apply omegaHaarCompletion_pair_ext p
  intro v
  simp only [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right]
  let a := PE.var TreeN.zero
  let b := PE.var TreeN.one
  let m := PE.var TreeN.two
  let n := PE.var (TreeN.succ TreeN.two)
  let dd := PE.var (TreeN.succ (TreeN.succ TreeN.two))
  have hc : polyCheck (dd*(b+ -a)*(a*n+(-b)*m)) (dd*(a+ -b)*(b*m+(-a)*n)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [B p l l,B p r r,B p v l,B p v r,d]) hc

theorem c111_equal_fixed (p : N) (d : F) (l r : H p) (h : B p l l = B p r r) :
    c111Contrast p d l r = Z p := by
  unfold c111Contrast
  rw [h,add_neg_cancel,mul_zero,omegaHaarCompletion_scale_zero]

theorem c111_scaling (p : N) (d t : F) (l r : H p) (h : B p l r = 𝟘) :
    c111Turn p (S p t l) (S p t r) = S p (t*t*t) (c111Turn p l r) ∧
    c111Contrast p d (S p t l) (S p t r) = S p (t*t*t*t*t) (c111Contrast p d l r) := by
  have hh : B p (S p t l) (S p t r) = 𝟘 := by
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h,mul_zero,mul_zero]
  have hscale : c111Turn p (S p t l) (S p t r) = S p (t*t*t) (c111Turn p l r) := by
    rw [c111_turn_eq p _ _ hh,c111_turn_eq p l r h]
    apply omegaHaarCompletion_pair_ext p
    intro v
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_left]
    let a := PE.var TreeN.zero
    let b := PE.var TreeN.one
    let m := PE.var TreeN.two
    let n := PE.var (TreeN.succ TreeN.two)
    let w := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    have hc : polyCheck ((w*(w*b))*(w*m)+(-(w*(w*a)))*(w*n))
      ((w*w*w)*(b*m+(-a)*n)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p l l,B p r r,B p v l,B p v r,t]) hc
  refine ⟨hscale,?_⟩
  unfold c111Contrast
  rw [hscale,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
  let a := PE.var TreeN.zero
  let b := PE.var TreeN.one
  let w := PE.var TreeN.two
  let dd := PE.var (TreeN.succ TreeN.two)
  have hc : polyCheck (dd*(w*(w*a)+ -(w*(w*b)))*(w*w*w))
    ((w*w*w*w*w)*(dd*(a+ -b))) = true := by decide +kernel
  have hsc : d*(t*(t*B p l l)+ -(t*(t*B p r r)))*(t*t*t) =
      (t*t*t*t*t)*(d*(B p l l + -B p r r)) :=
    polyCheck_sound (ρ := lookup [B p l l,B p r r,t,d]) hc
  rw [hsc]

theorem c111_actual_pulled (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b d : F) (n m : TreeN) :
    let x := X p g f a b
    let l := ffDRPPulledRecord p g f n false x
    let r := ffDRPPulledRecord p g f m true x
    let L := B p l l
    let R := B p r r
    ffFoilAxisTurn p l r x = A p (S p R l) (S p (-L) r) ∧
    B p x (c111Contrast p d l r) = 𝟘 ∧
    B p l (c111Contrast p d l r) = (d*(L + -R))*(L*R) ∧
    B p r (c111Contrast p d l r) = -((d*(L + -R))*(L*R)) := by
  dsimp only
  let x := X p g f a b
  let l := ffDRPPulledRecord p g f n false x
  let r := ffDRPPulledRecord p g f m true x
  have hp : A p l r = x := ff_drp_pulled_axes_complete p g h f hf a b n m
  have ho : B p l r = 𝟘 := ff_drp_pulled_axes_orthogonal p g h f hf a b n m
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (ffFoilAxisTurn p l r) hp.symm).trans (c111_turn_eq p l r ho)
  · exact (congrArg (fun y => B p y (c111Contrast p d l r)) hp.symm).trans (c111_tangent p d l r)
  · unfold c111Contrast c111Turn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_left_pair p l r ho]
  · unfold c111Contrast c111Turn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_right_pair p l r ho,mul_neg]

theorem c111_actual_cayley_energy (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b k z : F) (hz : z*(𝟙+k*k) = 𝟙) :
    let c := (𝟙 + -(k*k))*z
    let s := (k+k)*z
    E p (X p g f (c*a+s*b) (c*b + -(s*a))) = E p (X p g f a b) :=
  ff_foil_pulled_rotation_energy p g h f hf a b _ _ (ff_foil_pulled_cayley_unit k z hz)

theorem c111_no_fixed_homogeneous_update (p : N) (d t : F) (l r : H p)
    (h : B p l r = 𝟘) (hn : c111Contrast p d l r ≠ Z p)
    (ht : t*t*t*t*t ≠ t) :
    c111Contrast p d (S p t l) (S p t r) ≠ S p t (c111Contrast p d l r) := by
  intro he
  rw [(c111_scaling p d t l r h).2] at he
  exact hn (ff_mass_scale_eq_distinct p _ _ ht _ he)

theorem c111_nonzero_from_reads (p : N) (d : F) (l r : H p)
    (h : B p l r = 𝟘)
    (hs : (d*(B p l l + -B p r r))*(B p l l*B p r r) ≠ 𝟘) :
    c111Contrast p d l r ≠ Z p := by
  intro he
  have hh := congrArg (B p l) he
  change B p l (S p (d*(B p l l + -B p r r)) (ffFoilAxisTurn p l r (A p l r))) =
    B p l (Z p) at hh
  rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_left_pair p l r h,
    omegaHaarCompletion_pair_zero_right] at hh
  exact hs hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c111Turn
#print axioms LocalStar.Rootless.c111Contrast
#print axioms LocalStar.Rootless.c111_turn_eq
#print axioms LocalStar.Rootless.c111_tangent
#print axioms LocalStar.Rootless.c111_swap
#print axioms LocalStar.Rootless.c111_equal_fixed
#print axioms LocalStar.Rootless.c111_scaling
#print axioms LocalStar.Rootless.c111_actual_pulled
#print axioms LocalStar.Rootless.c111_actual_cayley_energy
#print axioms LocalStar.Rootless.c111_no_fixed_homogeneous_update
#print axioms LocalStar.Rootless.c111_nonzero_from_reads
