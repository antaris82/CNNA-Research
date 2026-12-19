import EdgeReturnDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.VisibleTick
open EdgeReturn StarOverlap

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "G" => omegaHaarCompletion_difference
local notation "Q" => r249Base
local notation "U" => r163EdgeUnit
local notation "J" k => Child (r248Arity k)
local notation "H" => OmegaHaarNamedEnergyCompletion

def increment (k m : TreeN) : F := mass m + -mass k

def advance (p a : N) (k m : TreeN) (x : H p) :=
    G p (P p (Q a m) x) (P p (Q a k) x)

theorem read (p a : N) (k : TreeN) (i : J k) :
    B p (U p (a,i.idx)) (P p (Q a k) (U p (a,i.idx))) = mass k :=
    (r183RootProjectorEntry p a k i i).trans (by rw [pt_self]; rfl)

theorem exact_edge (p a : N) (k m : TreeN) (hk : TreeN.PathLE k m) (i : J k) :
    E p (advance p a k m (U p (a,i.idx))) = increment k m := by
    have h : OmegaHaarAnchorLE (Q a k) (Q a m) := ⟨hk,OmegaSelectedWordReach.origin⟩
    have he := read p a m (liftChild k m hk i)
    change B p (U p (a,i.idx)) (P p (Q a m) (U p (a,i.idx))) = mass m at he
    rw [advance,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_nested_up p _ _ h,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_nested_down p _ _ h,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
        he,read p a k i,add_neg_cancel,neg_zero,add_zero]
    rfl

theorem orthogonal (p a : N) (k m l : TreeN) (hk : TreeN.PathLE k m)
    (hm : TreeN.PathLE m l) (x y : H p) :
    B p (advance p a k m x) (advance p a m l y) = 𝟘 := by
    have h : OmegaHaarAnchorLE (Q a k) (Q a m) := ⟨hk,OmegaSelectedWordReach.origin⟩
    have g : OmegaHaarAnchorLE (Q a m) (Q a l) := ⟨hm,OmegaSelectedWordReach.origin⟩
    have hh : OmegaHaarAnchorLE (Q a k) (Q a l) :=
      ⟨TreeN.le_trans hk hm,OmegaSelectedWordReach.origin⟩
    rw [advance,advance,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_nested_down p _ _ g,omegaHaarCompletion_reminimize_idem,
        (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_nested_down p _ _ hh,
        omegaHaarCompletion_reminimize_nested_down p _ _ h,
        (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,omegaHaarCompletion_pair_zero_right,
        neg_zero,add_zero]

theorem joined (k m l : TreeN) : increment k m + increment m l = increment k l := by
    rw [increment,increment,increment,add_comm,add_assoc,← add_assoc (-mass m),
        neg_add_cancel,zero_add]

theorem budget (p a b : N) (k m : TreeN) (hk : TreeN.PathLE k m)
    (i j : J k) (r s : F) :
    E p (omegaHaarCompletion_scale p r (advance p a k m (U p (a,i.idx)))) +
    E p (omegaHaarCompletion_scale p s (advance p b k m (U p (b,j.idx)))) =
    (r*r+s*s)*increment k m := by
    rw [omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,
        exact_edge p a k m hk i,exact_edge p b k m hk j,right_distrib]

end LocalStar.Rootless.VisibleTick
