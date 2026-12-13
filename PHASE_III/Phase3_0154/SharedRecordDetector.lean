import Phase3_0154.SharedRecordExact
import Phase3_0154.FirstRecordStations

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)

def ffSharedWeight (o : N) (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) :=
    E o (ffSharedProbe o b gs x)

theorem ff_shared_target_unit (o : N) (b : Bool) :
    E o (ffSharedMode o b) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self]
    exact r249_eval_unit _ _ _ _

theorem ff_shared_energy_read (o : N) (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) :
    ffSharedWeight o b gs x =
      TreeR.ofQ (ffSharedCoordinate b gs x) * TreeR.ofQ (ffSharedCoordinate b gs x) := by
    rw [ffSharedWeight,ff_shared_scalar_native,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_self,ff_shared_target_unit,mul_one]

theorem ff_shared_weight_zero_iff (o : N) (b : Bool) (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) :
    ffSharedWeight o b gs x = 𝟘 ↔ ffSharedCoordinate b gs x = 𝟘 := by
    constructor
    · intro h
      rw [ff_shared_energy_read] at h
      cases decEqK (ffSharedCoordinate b gs x) 𝟘 with
      | isTrue hq => exact hq
      | isFalse hq =>
        have hv : TreeR.ofQ (ffSharedCoordinate b gs x) ≠ 𝟘 := by
            intro hz
            exact hq (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))
        exact (mul_ne_zero' hv hv h).elim
    · intro h
      rw [ff_shared_energy_read,h,TreeR.ofQ_zero,zero_mul]

theorem ff_shared_root_energies_equal (o : N) (n : TreeN) :
    ffSharedWeight o false (ffSharedRepeat n) ffSharedRoot =
      ffSharedWeight o true (ffSharedRepeat n) ffSharedRoot := by
    rw [ff_shared_energy_read,ff_shared_energy_read,ff_shared_root_opposite_all,
        TreeR.ofQ_neg,mul_neg,neg_mul,neg_neg]

private theorem ff_shared_int_nonzero (n : TreeZ) (h : n ≠ 𝟘) : (TreeQ.ofZ n : QStar) ≠ 𝟘 := by
    intro hz
    exact h (TreeQ.ofZ_injective (show TreeQ.ofZ n = TreeQ.ofZ (𝟘 : TreeZ) from hz))

private theorem ff_shared_signed_twenty_nonzero (b : Bool) :
    (TreeQ.ofZ (if b then (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))) else (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))))))))))) : QStar) ≠ 𝟘 := by
    apply ff_shared_int_nonzero
    cases b <;> decide +kernel

theorem ff_shared_dark_energies (o : N) (phase : Bool) :
    ffSharedWeight o false [] (ffSharedDark phase) = 𝟘 ∧
    ffSharedWeight o true [] (ffSharedDark phase) = 𝟘 ∧
    ffSharedWeight o (!phase) ffSharedWord (ffSharedDark phase) = 𝟘 ∧
    ffSharedWeight o phase ffSharedWord (ffSharedDark phase) ≠ 𝟘 := by
    refine ⟨(ff_shared_weight_zero_iff ..).mpr (ff_shared_dark_begins_dark false phase),
      (ff_shared_weight_zero_iff ..).mpr (ff_shared_dark_begins_dark true phase),
      (ff_shared_weight_zero_iff ..).mpr (ff_shared_dark_other phase),?_⟩
    intro h
    have hc := (ff_shared_weight_zero_iff ..).mp h
    rw [ff_shared_dark_selected] at hc
    exact mul_ne_zero' (ff_shared_signed_twenty_nonzero phase) (TOField.inv_ne_zero ff_shared_den_ne_zero) hc

theorem ff_shared_outer_commute (o : N) (x : H o) :
    omegaHaarCompletion_responseStep o (p3exCut o .outerL) (p3exCut o .outerR) x =
      omegaHaarCompletion_responseStep o (p3exCut o .outerR) (p3exCut o .outerL) x := by
    let l := p3exCut o .outerL
    let r := p3exCut o .outerR
    have hn : p3daBinaryChild ≠ cnnaBinaryOne := by intro h; cases congrArg Child.idx h
    have hl : OmegaInCone TreeN.zero (ffStation o p3daBinaryChild) l.root :=
        (omegaSelectedCone_iff_suffix TreeN.zero o [p3daBinaryChild]
          [p3daBinaryChild,p3daBinaryChild]).mpr ⟨[p3daBinaryChild],rfl⟩
    have hr : OmegaInCone TreeN.zero (ffStation o cnnaBinaryOne) r.root :=
        (omegaSelectedCone_iff_suffix TreeN.zero o [cnnaBinaryOne]
          [p3daBinaryChild,cnnaBinaryOne]).mpr ⟨[p3daBinaryChild],rfl⟩
    have hd := ff_two_branches_disjoint o p3daBinaryChild cnnaBinaryOne hn l r hl hr
    exact (omegaHaarCompletion_responseStep_reverse_eq_iff o l r x).mpr
        (omegaHaarCompletion_commutator_disjoint_zero o l r x hd)

theorem ff_shared_round_order (o : N) (x : H o) :
    p3exActualWord o ffSharedWord x = p3exActualWord o [.outerR,.outerL,.base] x :=
    congrArg (omegaHaarCompletion_reflection o (p3exCut o .base))
        (ff_shared_outer_commute o x).symm

theorem ff_shared_without_parent_two_rounds (o : N) (x : H o) :
    p3exActualWord o [.outerL,.outerR,.outerL,.outerR] x = x := by
    let l := p3exCut o .outerL
    let r := p3exCut o .outerR
    let R := omegaHaarCompletion_reflection o
    have hc : R l (R r (R l x)) = R r (R l (R l x)) :=
        ff_shared_outer_commute o (R l x)
    change R r (R l (R r (R l x))) = x
    rw [hc]
    exact (omegaHaarCompletion_reflection_involution o r (R l (R l x))).trans
        (omegaHaarCompletion_reflection_involution o l x)

theorem ff_shared_dark_other_reopens (o : N) (phase : Bool) :
    ffSharedWeight o (!phase) (ffSharedRepeat TreeN.two) (ffSharedDark phase) ≠ 𝟘 := by
    intro h
    have hc := (ff_shared_weight_zero_iff ..).mp h
    rw [ff_shared_dark_other_second] at hc
    have hk : (TreeQ.ofZ (if phase then (-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))))))) else (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * TreeN.two))))))))))) : QStar) ≠ 𝟘 := by
        apply ff_shared_int_nonzero
        cases phase <;> decide +kernel
    exact mul_ne_zero' hk (TOField.inv_ne_zero ff_shared_den_ne_zero) hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shared_energy_read
#print axioms LocalStar.Rootless.ff_shared_weight_zero_iff
#print axioms LocalStar.Rootless.ff_shared_root_energies_equal
#print axioms LocalStar.Rootless.ff_shared_dark_energies
#print axioms LocalStar.Rootless.ff_shared_round_order

#print axioms LocalStar.Rootless.ff_shared_dark_other_reopens

#print axioms LocalStar.Rootless.ff_shared_outer_commute
#print axioms LocalStar.Rootless.ff_shared_without_parent_two_rounds
