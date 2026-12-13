import Phase3_0147.PreparationRule

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground



local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "L" => p3csStep
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "i0" => (fun z => p3daBinaryMode (oZ z) [])
local notation "r0" => (fun z => p3csEmitted z TreeN.zero)
local notation "n3" => TreeN.succ (TreeN.succ TreeN.one)
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar)*inv (natCast n5))
local notation "d" => TreeR.ofQ ((natCast n3 : QStar)*inv (natCast n5))

def p3dapCell (z : TreeZ) (a b : TreeR QStar) : H (oZ z) :=
  ad (oZ z) (sc (oZ z) a (hld z)) (sc (oZ z) b (i0 z))

def p3dapAperture (z : TreeZ) (x : H (oZ z)) : Prop :=
  ∃ (a b : TreeR QStar) (y : H (oZ z)),
    p3slSector z y ∧ x = ad (oZ z) (p3dapCell z a b) y

def p3dapProtectedAperture (z : TreeZ) (x : H (oZ z)) : Prop :=
  p3dapAperture z x ∧ p3rqProtected z x

theorem p3dap_sector_add (z : TreeZ) (x y : H (oZ z))
    (hx : p3slSector z x) (hy : p3slSector z y) : p3slSector z (ad (oZ z) x y) := by
  constructor
  · rw [omegaHaarCompletion_reminimize_add,hx.1,hy.1]
  · rw [omegaHaarCompletion_pair_add_right,hx.2,hy.2,add_zero]

theorem p3dap_sector_scale (z : TreeZ) (a : TreeR QStar) (x : H (oZ z))
    (hx : p3slSector z x) : p3slSector z (sc (oZ z) a x) := by
  constructor
  · rw [omegaHaarCompletion_reminimize_scale,hx.1]
  · rw [omegaHaarCompletion_pair_scale_right,hx.2,mul_zero]

theorem p3dap_frame (z : TreeZ) (x y : H (oZ z)) (a b : TreeR QStar) :
    r169Frame (oZ z) x y a b = ad (oZ z) (sc (oZ z) a x) (sc (oZ z) b y) := rfl

theorem p3dap_step_cell (z : TreeZ) (a b : TreeR QStar) :
    L z (p3dapCell z a b) =
      ad (oZ z) (p3dapCell z (a*c + b*(-d)) 𝟘) (sc (oZ z) (a*d + b*c) (r0 z)) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  unfold p3dapCell
  rw [p3ca_step_add,p3ca_step_scale,p3ca_step_scale,p3ca_actual_h,p3ca_actual_i]
  simp only [p3dap_frame,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    zero_mul,add_zero,right_distrib,left_distrib,← mul_assoc]
  rw [add_add_add_comm]

theorem p3dap_aperture_step (z : TreeZ) (x : H (oZ z))
    (hx : p3dapAperture z x) : p3dapAperture z (L z x) := by
  rcases hx with ⟨a,b,y,hy,rfl⟩
  refine ⟨a*c + b*(-d),𝟘,ad (oZ z) (sc (oZ z) (a*d + b*c) (r0 z)) (L z y),?_,?_⟩
  · exact p3dap_sector_add z _ _ (p3dap_sector_scale z _ _ (p3aw_primary_sector z TreeN.zero))
      (p3sl_step_sector z y hy)
  · rw [p3ca_step_add,p3dap_step_cell,omegaHaarCompletion_add_assoc]

theorem p3dap_protected_step (z : TreeZ) (x : H (oZ z))
    (hx : p3dapProtectedAperture z x) : p3dapProtectedAperture z (L z x) :=
  ⟨p3dap_aperture_step z x hx.1,p3rq_protected_step z x hx.2⟩

theorem p3dap_sector_zero (z : TreeZ) : p3slSector z (omegaHaarCompletion_zero (oZ z)) := by
  constructor
  · exact omegaHaarCompletion_reminimize_zero _ _
  · rw [omegaHaarCompletion_pair_zero_right]

theorem p3dap_prepare_shape (z : TreeZ) (x : H (oZ z)) :
    p3rqPrepare z x = p3dapCell z (ip (oZ z) x (hld z)) (ip (oZ z) x (i0 z)) := by
  unfold p3rqPrepare p3dapCell
  rw [cnna_binary_shell_rank_one,cnna_binary_shell_rank_one,omegaHaarCompletion_add_comm]

theorem p3dap_prepared_aperture (z : TreeZ) (x : H (oZ z)) :
    p3dapProtectedAperture z (p3rqPrepare z x) := by
  refine ⟨⟨ip (oZ z) x (hld z),ip (oZ z) x (i0 z),_,p3dap_sector_zero z,?_⟩,p3rq_prepared_protected z x⟩
  rw [omegaHaarCompletion_add_zero,p3dap_prepare_shape]

theorem p3dap_cell_prepared (z : TreeZ) (a b : TreeR QStar) :
    p3rqPrepare z (p3dapCell z a b) = p3dapCell z a b := by
  rw [p3dap_prepare_shape]
  congr 1
  · unfold p3dapCell
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,p3da_binary_mode_unit,
      omegaHaarCompletion_pair_comm _ (i0 z) (hld z),← show p3raIncoming z TreeN.zero = i0 z from rfl,
      p3ra_h_i,mul_one,mul_zero,add_zero]
  · unfold p3dapCell
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,p3da_binary_mode_unit,
      ← show p3raIncoming z TreeN.zero = i0 z from rfl,p3ra_h_i,mul_zero,mul_one,zero_add]

theorem p3dap_dark_slice (z : TreeZ) (x : H (oZ z)) :
    p3dapAperture z x ∧ p3rqDark z x ↔ p3rqPrepare z x = x := by
  constructor
  · rintro ⟨⟨a,b,y,hy,rfl⟩,hd⟩
    have hh := hd y hy
    unfold p3dapCell at hh
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm _ y (hld z),omegaHaarCompletion_pair_comm _ y (i0 z),
      p3aw_sector_held_orth z y hy,p3aw_sector_inlet_orth z y hy,mul_zero,mul_zero,add_zero,zero_add] at hh
    have hy0 : y = omegaHaarCompletion_zero (oZ z) := by
      apply omegaHaarNamedEnergyCompletion_pinned_injective (oZ z)
      rw [omegaHaarCompletion_zero_pinned]
      exact (omegaHaarCompletion_pair_self_zero _ _).mp hh
    rw [hy0,omegaHaarCompletion_add_zero]
    exact p3dap_cell_prepared z a b
  · intro hx
    rw [← hx]
    exact ⟨(p3dap_prepared_aperture z x).1,p3rq_prepared_dark z x⟩

theorem p3dap_sector_late_inlet_orth (z : TreeZ) (k : TreeN) (y : H (oZ z))
    (hy : p3slSector z y) : ip (oZ z) (p3raIncoming z k) y = 𝟘 := by
  induction k generalizing y with
  | nil => exact p3aw_sector_inlet_orth z y hy
  | cons _ k ih =>
    change ip (oZ z) (p3caBack z (p3raIncoming z k)) y = 𝟘
    rw [← p3ca_step_adj]
    exact ih _ (p3sl_step_sector z y hy)

theorem p3dap_aperture_no_late_inlet (z : TreeZ) (k : TreeN) (x : H (oZ z))
    (hx : p3dapAperture z x) :
    ip (oZ z) (p3raIncoming z (TreeN.succ k)) x = 𝟘 := by
  rcases hx with ⟨a,b,y,hy,rfl⟩
  unfold p3dapCell
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    p3dap_sector_late_inlet_orth z _ _ hy,
    omegaHaarCompletion_pair_comm _ _ (hld z),p3ra_h_i]
  change a * 𝟘 + b * ip (oZ z) (p3raIncoming z (TreeN.succ k)) (p3raIncoming z TreeN.zero) + 𝟘 = 𝟘
  rw [p3ra_i_orth z _ _ (by intro h; cases h),mul_zero,mul_zero,add_zero,add_zero]

theorem p3dap_late_inlet_excluded (z : TreeZ) (k : TreeN) :
    ¬ p3dapAperture z (p3raIncoming z (TreeN.succ k)) := by
  intro hx
  have hh := p3dap_aperture_no_late_inlet z k _ hx
  rw [p3ra_i_unit] at hh
  exact TreeR.zero_ne_one hh.symm

theorem p3dap_immediate_inlet_admitted (z : TreeZ) : p3dapAperture z (i0 z) := by
  refine ⟨𝟘,𝟙,_,p3dap_sector_zero z,?_⟩
  unfold p3dapCell
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
    omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]

theorem p3dap_not_backward_invariant (z : TreeZ) :
    ¬ (∀ x : H (oZ z), p3dapAperture z x → p3dapAperture z (p3caBack z x)) := by
  intro hi
  exact p3dap_late_inlet_excluded z TreeN.zero (hi _ (p3dap_immediate_inlet_admitted z))

theorem p3dap_step_no_immediate_inlet (z : TreeZ) (x : H (oZ z)) (hx : p3dapAperture z x) :
    ip (oZ z) (i0 z) (L z x) = 𝟘 := by
  rw [p3ca_step_adj]
  exact p3dap_aperture_no_late_inlet z TreeN.zero x hx

def p3dapProject (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
  ad (oZ z) (p3rqPrepare z x) (p3slOutput z x)

theorem p3dap_out_sector (z : TreeZ) (x : H (oZ z)) : p3slSector z (p3slOutput z x) := by
  exact (p3sl_sector_output_iff z _).mp (p3or_idem z x)

theorem p3dap_out_symm (z : TreeZ) (x y : H (oZ z)) :
    ip (oZ z) (p3slOutput z x) y = ip (oZ z) x (p3slOutput z y) :=
  p3or_symm z x y

theorem p3dap_out_dark_zero (z : TreeZ) (x : H (oZ z)) (hx : p3rqDark z x) :
    p3slOutput z x = omegaHaarCompletion_zero (oZ z) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [← p3dap_out_symm,omegaHaarCompletion_pair_zero_right]
  exact hx _ (p3dap_out_sector z w)

theorem p3dap_prepare_dark_sector (z : TreeZ) (y : H (oZ z)) (hy : p3slSector z y) :
    p3rqPrepare z y = omegaHaarCompletion_zero (oZ z) := by
  rw [p3dap_prepare_shape,omegaHaarCompletion_pair_comm _ y (hld z),
    omegaHaarCompletion_pair_comm _ y (i0 z),p3aw_sector_held_orth z y hy,
    p3aw_sector_inlet_orth z y hy]
  unfold p3dapCell
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem p3dap_prepare_add (z : TreeZ) (x y : H (oZ z)) :
    p3rqPrepare z (ad (oZ z) x y) = ad (oZ z) (p3rqPrepare z x) (p3rqPrepare z y) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  simp only [p3dap_prepare_shape,p3dapCell,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  rw [add_add_add_comm]

theorem p3dap_out_add (z : TreeZ) (x y : H (oZ z)) :
    p3slOutput z (ad (oZ z) x y) = ad (oZ z) (p3slOutput z x) (p3slOutput z y) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [← p3dap_out_symm,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    p3dap_out_symm,p3dap_out_symm]

theorem p3dap_proj_in (z : TreeZ) (x : H (oZ z)) : p3dapAperture z (p3dapProject z x) := by
  refine ⟨ip (oZ z) x (hld z),ip (oZ z) x (i0 z),_,p3dap_out_sector z x,?_⟩
  unfold p3dapProject
  rw [p3dap_prepare_shape]

theorem p3dap_proj_fixed_iff (z : TreeZ) (x : H (oZ z)) :
    p3dapProject z x = x ↔ p3dapAperture z x := by
  constructor
  · intro hx
    rw [← hx]
    exact p3dap_proj_in z x
  · rintro ⟨a,b,y,hy,rfl⟩
    unfold p3dapProject
    have hc : p3rqDark z (p3dapCell z a b) := by
      rw [← p3dap_cell_prepared]
      exact p3rq_prepared_dark z _
    rw [p3dap_prepare_add,p3dap_out_add,p3dap_cell_prepared,p3dap_prepare_dark_sector z y hy,
      p3dap_out_dark_zero z _ hc,(p3sl_sector_output_iff z y).mpr hy,
      omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem p3dap_proj_idem (z : TreeZ) (x : H (oZ z)) :
    p3dapProject z (p3dapProject z x) = p3dapProject z x :=
  (p3dap_proj_fixed_iff z _).mpr (p3dap_proj_in z x)

theorem p3dap_project_step_absorbs (z : TreeZ) (x : H (oZ z)) :
    p3dapProject z (L z (p3dapProject z x)) = L z (p3dapProject z x) :=
  (p3dap_proj_fixed_iff z _).mpr (p3dap_aperture_step z _ (p3dap_proj_in z x))

theorem p3dap_prepare_symm (z : TreeZ) (x y : H (oZ z)) :
    ip (oZ z) (p3rqPrepare z x) y = ip (oZ z) x (p3rqPrepare z y) := by
  simp only [p3dap_prepare_shape,p3dapCell,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right]
  rw [omegaHaarCompletion_pair_comm _ (hld z) y,omegaHaarCompletion_pair_comm _ (i0 z) y,
    mul_comm (ip (oZ z) x (hld z)),mul_comm (ip (oZ z) x (i0 z))]

theorem p3dap_proj_symm (z : TreeZ) (x y : H (oZ z)) :
    ip (oZ z) (p3dapProject z x) y = ip (oZ z) x (p3dapProject z y) := by
  unfold p3dapProject
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    p3dap_prepare_symm,p3dap_out_symm]

theorem p3dap_proj_energy (z : TreeZ) (x : H (oZ z)) :
    ip (oZ z) x (p3dapProject z x) = omegaHaarCompletion_energy (oZ z) (p3dapProject z x) := by
  rw [← omegaHaarCompletion_pair_self,p3dap_proj_symm,p3dap_proj_idem]

theorem p3dap_backward_complement (z : TreeZ) (x : H (oZ z))
    (hx : p3dapProject z x = omegaHaarCompletion_zero (oZ z)) :
    p3dapProject z (p3caBack z x) = omegaHaarCompletion_zero (oZ z) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [← p3dap_proj_symm,omegaHaarCompletion_pair_comm _ (p3dapProject z w) (p3caBack z x),
     ← p3ca_step_adj,omegaHaarCompletion_pair_comm _ x (L z (p3dapProject z w)),
     ← p3dap_project_step_absorbs z w,
     p3dap_proj_symm,hx,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

theorem p3dap_project_late_inlet_zero (z : TreeZ) (k : TreeN) :
    p3dapProject z (p3raIncoming z (TreeN.succ k)) = omegaHaarCompletion_zero (oZ z) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  rw [← p3dap_proj_symm,omegaHaarCompletion_pair_comm _ (p3dapProject z w),
    p3dap_aperture_no_late_inlet z k _ (p3dap_proj_in z w),omegaHaarCompletion_pair_zero_right]

theorem p3dap_pr_forward_backward_asymmetry (z : TreeZ) :
    p3dapProject z (i0 z) = i0 z ∧
      p3dapProject z (p3caBack z (i0 z)) = omegaHaarCompletion_zero (oZ z) :=
  ⟨(p3dap_proj_fixed_iff z _).mpr (p3dap_immediate_inlet_admitted z),
    p3dap_project_late_inlet_zero z TreeN.zero⟩

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dap_sector_add
#print axioms LocalStar.Rootless.p3dap_sector_scale
#print axioms LocalStar.Rootless.p3dap_frame
#print axioms LocalStar.Rootless.p3dap_step_cell
#print axioms LocalStar.Rootless.p3dap_aperture_step
#print axioms LocalStar.Rootless.p3dap_protected_step
#print axioms LocalStar.Rootless.p3dap_sector_zero
#print axioms LocalStar.Rootless.p3dap_prepare_shape
#print axioms LocalStar.Rootless.p3dap_prepared_aperture
#print axioms LocalStar.Rootless.p3dap_cell_prepared
#print axioms LocalStar.Rootless.p3dap_dark_slice
#print axioms LocalStar.Rootless.p3dap_sector_late_inlet_orth
#print axioms LocalStar.Rootless.p3dap_aperture_no_late_inlet
#print axioms LocalStar.Rootless.p3dap_late_inlet_excluded
#print axioms LocalStar.Rootless.p3dap_immediate_inlet_admitted
#print axioms LocalStar.Rootless.p3dap_not_backward_invariant
#print axioms LocalStar.Rootless.p3dap_step_no_immediate_inlet
#print axioms LocalStar.Rootless.p3dap_out_sector
#print axioms LocalStar.Rootless.p3dap_out_symm
#print axioms LocalStar.Rootless.p3dap_out_dark_zero
#print axioms LocalStar.Rootless.p3dap_prepare_dark_sector
#print axioms LocalStar.Rootless.p3dap_prepare_add
#print axioms LocalStar.Rootless.p3dap_out_add
#print axioms LocalStar.Rootless.p3dap_proj_in
#print axioms LocalStar.Rootless.p3dap_proj_fixed_iff
#print axioms LocalStar.Rootless.p3dap_proj_idem
#print axioms LocalStar.Rootless.p3dap_project_step_absorbs
#print axioms LocalStar.Rootless.p3dap_prepare_symm
#print axioms LocalStar.Rootless.p3dap_proj_symm
#print axioms LocalStar.Rootless.p3dap_proj_energy
#print axioms LocalStar.Rootless.p3dap_backward_complement
#print axioms LocalStar.Rootless.p3dap_project_late_inlet_zero
#print axioms LocalStar.Rootless.p3dap_pr_forward_backward_asymmetry
