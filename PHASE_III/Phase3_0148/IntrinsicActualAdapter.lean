import Phase3_0147.ActualWander
import Phase3_0148.IntrinsicAuxCompletion
import Phase3_0148.IntrinsicLaneRead

open CSR CRing TField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground



local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "L" => p3csStep
local notation "df" => omegaHaarCompletion_difference
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "n2" => TreeN.succ TreeN.one
local notation "n3" => TreeN.succ n2
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar)*inv (natCast n5))
local notation "d" => TreeR.ofQ ((natCast n3 : QStar)*inv (natCast n5))

abbrev p3iwAux := p3awAux

theorem p3iw_aux_shift (z : TreeZ) (k : TreeN) : L z (p3iwAux z k) = p3iwAux z (TreeN.succ k) :=
  p3aw_aux_shift z k

theorem p3iw_aux_sector (z : TreeZ) (k : TreeN) : p3slSector z (p3iwAux z k) :=
  p3aw_aux_sector z k

theorem p3iw_iter_pair (z : TreeZ) (k : TreeN) (x y : H (oZ z)) :
    ip (oZ z) (p3icIter z k x) (p3icIter z k y) = ip (oZ z) x y :=
  p3pm_iter_pair z k x y

theorem p3iw_aux_unit (z : TreeZ) (k : TreeN) :
    ip (oZ z) (p3iwAux z k) (p3iwAux z k) = 𝟙 := p3aw_aux_unit z k

theorem p3iw_aux_orth (z : TreeZ) (j k : TreeN) (hne : j ≠ k) :
    ip (oZ z) (p3iwAux z j) (p3iwAux z k) = 𝟘 := p3aw_aux_orth z j k hne

theorem p3iw_cross_orth (z : TreeZ) (j k : TreeN) :
    ip (oZ z) (p3csEmitted z j) (p3iwAux z k) = 𝟘 := p3aw_cross_orth z j k

def p3iwBank (z : TreeZ) : IntrinsicLaneRead.Bank (oZ z) where
  r := p3csEmitted z
  s := p3iwAux z
  rr j k := by
    unfold IntrinsicLaneRead.delta
    by_cases h : j = k
    · subst k
      rw [ite_eq_left rfl,p3cs_emitted_unit]
    · rw [ite_eq_right h]
      exact p3cs_emitted_orthogonal z j k h
  ss j k := by
    unfold IntrinsicLaneRead.delta
    by_cases h : j = k
    · subst k
      rw [ite_eq_left rfl,p3iw_aux_unit]
    · rw [ite_eq_right h]
      exact p3iw_aux_orth z j k h
  rs := p3iw_cross_orth z

theorem p3iw_diff (z : TreeZ) (x y : H (oZ z)) :
    L z (df (oZ z) x y) = df (oZ z) (L z x) (L z y) := by
  apply omegaHaarCompletion_pair_ext
  intro w
  rw [p3ca_step_adj,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3ca_step_adj,p3ca_step_adj]

def p3iwRead (z : TreeZ) (lag : TreeN) (label : Bool) (n : TreeN) (x : H (oZ z)) : H (oZ z) :=
  IntrinsicLaneRead.effect (p3iwBank z) IntrinsicLaneRead.exactHalf lag label n x

theorem p3iw_read_idem (z : TreeZ) (lag : TreeN) (label : Bool) (n : TreeN) (x : H (oZ z)) :
    p3iwRead z lag label n (p3iwRead z lag label n x) = p3iwRead z lag label n x :=
  IntrinsicLaneRead.effect_idempotent _ _ IntrinsicLaneRead.exactHalf_ok _ _ _ _

theorem p3iw_read_bounds (z : TreeZ) (lag : TreeN) (label : Bool) (n : TreeN) (x : H (oZ z)) :
    𝟘 ≤ ip (oZ z) x (p3iwRead z lag label n x) ∧
      ip (oZ z) x (p3iwRead z lag label n x) ≤ ip (oZ z) x x :=
  IntrinsicLaneRead.exact_effect_bounds _ _ _ _ _

theorem p3iw_unit (z : TreeZ) :
    ∀ i, ip (oZ z) (p3icInlet z (p3slSeed z) i) (p3icInlet z (p3slSeed z) i) = 𝟙 :=
  p3ic_inlet_unit_of_seed z _ (p3sl_seed_unit z)

theorem p3iw_orth (z : TreeZ) :
    ∀ i j, i ≠ j → ip (oZ z) (p3icInlet z (p3slSeed z) i) (p3icInlet z (p3slSeed z) j) = 𝟘 :=
  p3ic_inlet_orth_of_seed z _ (fun m => by
    change ip (oZ z) (p3slSeed z) (L z (p3iwAux z m)) = _
    exact p3aw_seed_entrance z _ (p3iw_aux_sector z m))

theorem p3iw_inlet_dark (z : TreeZ) (x : H (oZ z)) (hx : p3slSector z x) (m : TreeN) :
    ip (oZ z) x (p3icInlet z (p3slSeed z) m) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm,← p3ic_pair_left_inlet]
  apply p3aw_seed_entrance
  induction m with
  | nil => exact hx
  | cons u m ih =>
    change p3slSector z (L z (p3icIter z m x))
    exact p3sl_step_sector z _ ih

theorem p3iw_actual_completed (z : TreeZ) (lag : TreeN) :
    ∃ V : H (oZ z), ip (oZ z) V V = 𝟙 ∧
      (∀ w : H (oZ z), p3slSector z w → ip (oZ z) w V = 𝟘) ∧
      ∀ m : TreeN, ip (oZ z) (p3slSeed z) (p3icIter z (TreeN.succ m) V) =
        IntrinsicAuxHistory.auxInput lag (fun j => d * p3icPow c j) m := by
  obtain ⟨V,hV,hentry,hw⟩ := p3ic_signed_complete z (p3slSeed z) lag (p3iw_unit z) (p3iw_orth z)
  exact ⟨V,hV,fun w h => hw w (p3iw_inlet_dark z w h),hentry⟩

theorem p3iw_mixed_step (z : TreeZ) (lag : TreeN) (label : Bool) (j : TreeN) :
    L z (IntrinsicLaneRead.mixed (p3iwBank z) IntrinsicLaneRead.exactHalf lag label j) =
      IntrinsicLaneRead.mixed (p3iwBank z) IntrinsicLaneRead.exactHalf lag label (TreeN.succ j) := by
  have he : TreeN.succ (j+lag) = TreeN.succ j + lag := rfl
  cases label <;> simp only [IntrinsicLaneRead.mixed,IntrinsicLaneRead.plus,IntrinsicLaneRead.minus,
    p3iwBank,Bool.false_eq_true,ite_false,ite_true,p3ca_step_scale,p3ca_step_add,p3iw_diff,
    p3cs_actual_shift,p3iw_aux_shift,he]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iw_aux_orth
#print axioms LocalStar.Rootless.p3iw_cross_orth
#print axioms LocalStar.Rootless.p3iw_read_idem
#print axioms LocalStar.Rootless.p3iw_read_bounds
#print axioms LocalStar.Rootless.p3iw_actual_completed

#print axioms LocalStar.Rootless.p3iw_mixed_step
