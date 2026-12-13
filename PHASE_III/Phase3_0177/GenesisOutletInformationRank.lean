import Phase3_0177.GenesisOutletReturnFree

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_residual
local notation "U" => ffOutsideU
local notation "a₀" => (fun p => r249Base p o)
local notation "d₀" => (fun p => r249Deep p o (s (s (s TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "I" => cnnaMemory_iter
local notation "T" => ffOutletCoupled
local notation "e" => ffOutsideEta

def ffOutletReduced (p : N) (x : H p) : H p := P p (a₀ p) (U p (P p (a₀ p) x))

private theorem ffRank_reflection_fixed (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) : omegaHaarCompletion_reflection p a x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_reflection_right,hx,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem ff_outlet_reduced_selfAdjoint (p : N) (x y : H p) :
    B p (ffOutletReduced p x) y = B p x (ffOutletReduced p y) := by
  unfold ffOutletReduced ffOutsideU omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reflection_selfAdjoint,
    ffRank_reflection_fixed p _ _ (omegaHaarCompletion_reminimize_idem p _ y),
    omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
  rw [omegaHaarCompletion_reminimize_reflection]

theorem ff_outlet_reduced_eta (p : N) : ffOutletReduced p (e p) = S p ffOutsideDecay (e p) := by
  unfold ffOutletReduced
  rw [show P p (a₀ p) (e p) = e p from r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild],
    ff_outside_eta_step,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,
    show P p (a₀ p) (e p) = e p from r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild],
    ff_outside_hidden_dark,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem ff_outlet_input_reduced (p : N) (x : H p) :
    ffOutsideInput p (ffOutletReduced p x) = ffOutsideDecay * ffOutsideInput p x := by
  have he : B p (ffOutletReduced p x) (e p) = ffOutsideDecay * B p x (e p) := by
    rw [ff_outlet_reduced_selfAdjoint,ff_outlet_reduced_eta,omegaHaarCompletion_pair_scale_right]
  have hx : B p (P p (a₀ p) x) (e p) = B p x (e p) := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint,show P p (a₀ p) (e p) = e p from
      r249_eta_fixed p o [p3daBinaryChild,p3daBinaryChild]]
  have hp : P p (a₀ p) (ffOutletReduced p x) = ffOutletReduced p x :=
    omegaHaarCompletion_reminimize_idem p _ _
  unfold ffOutsideInput
  rw [hp,he,hx,← mul_assoc,mul_comm (r249CK o [p3daBinaryChild,p3daBinaryChild]) ffOutsideDecay,mul_assoc]

private theorem ffRank_outsideInput_projected (p : N) (x : H p) :
    ffOutsideInput p (P p (a₀ p) x) = ffOutsideInput p x := by
  unfold ffOutsideInput
  rw [omegaHaarCompletion_reminimize_idem]

private theorem ffRank_coupled_add (p : N) (g : FFOutletGeometry p) (x y : H p) :
    T p g (A p x y) = A p (T p g x) (T p g y) := by
  unfold ffOutletCoupled ffOutletStep
  rw [show U p (A p x y) = A p (U p x) (U p y) from
    r247_iter_add_vec p _ _ TreeN.one x y,ff_outlet_rank_add,g.slideAdd]

private theorem ffRank_residual_step (p : N) (g : FFOutletGeometry p) (x : H p) :
    R p (a₀ p) (T p g x) =
      A p (S p (ffOutsideInput p x * -omegaRealTwo) (g.out o))
        (R p (a₀ p) (T p g (R p (a₀ p) x))) := by
  calc
    R p (a₀ p) (T p g x) = R p (a₀ p) (T p g (A p (P p (a₀ p) x) (R p (a₀ p) x))) :=
      congrArg (fun y => R p (a₀ p) (T p g y)) (omegaHaarCompletion_residual_decompose p (a₀ p) x).symm
    _ = _ := by rw [ffRank_coupled_add,cnnaMemory_residual_add,ff_outlet_first_emission]

private theorem ffRank_reduced_input_equal (p : N) (x y : H p)
    (he : ffOutsideInput p x = ffOutsideInput p y) (n : TreeN) :
    ffOutsideInput p (I p (fun v => P p (a₀ p) (U p v)) n (P p (a₀ p) x)) =
      ffOutsideInput p (I p (fun v => P p (a₀ p) (U p v)) n (P p (a₀ p) y)) := by
  induction n with
  | nil => exact (ffRank_outsideInput_projected p x).trans (he.trans (ffRank_outsideInput_projected p y).symm)
  | cons u n ih =>
    cases u
    let v := I p (fun w => P p (a₀ p) (U p w)) n (P p (a₀ p) x)
    let w := I p (fun z => P p (a₀ p) (U p z)) n (P p (a₀ p) y)
    have hf (z : H p) : P p (a₀ p) (I p (fun t => P p (a₀ p) (U p t)) n (P p (a₀ p) z)) =
        I p (fun t => P p (a₀ p) (U p t)) n (P p (a₀ p) z) := by
      cases n with
      | nil => exact omegaHaarCompletion_reminimize_idem p _ _
      | cons c j => cases c; exact omegaHaarCompletion_reminimize_idem p _ _
    have hv : ffOutletReduced p v = P p (a₀ p) (U p v) := by
      unfold ffOutletReduced
      rw [show P p (a₀ p) v = v from hf x]
    have hw : ffOutletReduced p w = P p (a₀ p) (U p w) := by
      unfold ffOutletReduced
      rw [show P p (a₀ p) w = w from hf y]
    change ffOutsideInput p (P p (a₀ p) (U p v)) = ffOutsideInput p (P p (a₀ p) (U p w))
    rw [← hv,← hw,ff_outlet_input_reduced,ff_outlet_input_reduced]
    exact congrArg (fun t => ffOutsideDecay*t) ih

theorem ff_outlet_same_input_all_emissions (p : N) (g : FFOutletGeometry p) (x y : H p)
    (he : ffOutsideInput p x = ffOutsideInput p y) (n : TreeN) :
    R p (a₀ p) (I p (T p g) n (P p (a₀ p) x)) =
      R p (a₀ p) (I p (T p g) n (P p (a₀ p) y)) := by
  induction n with
  | nil =>
    change R p (a₀ p) (P p (a₀ p) x) = R p (a₀ p) (P p (a₀ p) y)
    have hz (v : H p) : R p (a₀ p) (P p (a₀ p) v) = Z p := by
      change omegaHaarCompletion_difference p (P p (a₀ p) v) (P p (a₀ p) (P p (a₀ p) v)) = Z p
      rw [omegaHaarCompletion_reminimize_idem]
      exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    rw [hz,hz]
  | cons c n ih =>
    cases c
    let v := I p (T p g) n (P p (a₀ p) x)
    let w := I p (T p g) n (P p (a₀ p) y)
    have hi : ffOutsideInput p v = ffOutsideInput p w := by
      rw [← ffRank_outsideInput_projected p v,← ffRank_outsideInput_projected p w]
      change ffOutsideInput p (P p (a₀ p) (I p (T p g) n (P p (a₀ p) x))) =
        ffOutsideInput p (P p (a₀ p) (I p (T p g) n (P p (a₀ p) y)))
      rw [ff_outlet_region_iterates_exactly,ff_outlet_region_iterates_exactly]
      exact ffRank_reduced_input_equal p x y he n
    change R p (a₀ p) (T p g v) = R p (a₀ p) (T p g w)
    rw [ffRank_residual_step p g v,ffRank_residual_step p g w,hi,show R p (a₀ p) v = R p (a₀ p) w from ih]

theorem ff_outlet_same_input_no_distinct_records (p : N) (g : FFOutletGeometry p) (x y : H p)
    (he : ffOutsideInput p x = ffOutsideInput p y) (n : TreeN) {V : Type} (f : H p → V) :
    f (R p (a₀ p) (I p (T p g) n (P p (a₀ p) x))) =
      f (R p (a₀ p) (I p (T p g) n (P p (a₀ p) y))) :=
  congrArg f (ff_outlet_same_input_all_emissions p g x y he n)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_outlet_reduced_selfAdjoint
#print axioms LocalStar.Rootless.ff_outlet_reduced_eta
#print axioms LocalStar.Rootless.ff_outlet_input_reduced
#print axioms LocalStar.Rootless.ff_outlet_same_input_all_emissions
#print axioms LocalStar.Rootless.ff_outlet_same_input_no_distinct_records
