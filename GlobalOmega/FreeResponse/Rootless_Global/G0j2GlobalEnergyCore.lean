import Foundation.ListSums
import Rootless_Global.G0eGaugeResponseDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaNodeCode (axis : TreeN) : OmegaNode axis → TreeZ × Option (TreeN × Word TreeN)
  | .spine z => (z, none)
  | .side z c _ w => (z, some (c, w))

theorem omegaNodeCode_injective (axis : TreeN) :
    Function.Injective (omegaNodeCode axis) := by
  intro u v h
  cases u with
  | spine z =>
      cases v with
      | spine z' =>
          have hz : z = z' := congrArg Prod.fst h
          cases hz
          rfl
      | side z' c hc w =>
          have hs : (none : Option (TreeN × Word TreeN)) = some (c, w) :=
            congrArg Prod.snd h
          cases hs
  | side z c hc w =>
      cases v with
      | spine z' =>
          have hs : (some (c, w) : Option (TreeN × Word TreeN)) = none :=
            congrArg Prod.snd h
          cases hs
      | side z' d hd t =>
          have hz : z = z' := congrArg Prod.fst h
          have hp : (c, w) = (d, t) := Option.some.inj (congrArg Prod.snd h)
          have hc' : c = d := congrArg Prod.fst hp
          have hw' : w = t := congrArg Prod.snd hp
          cases hz
          cases hc'
          cases hw'
          rfl

def omegaNodeDecEq (axis : TreeN) : DecidableEq (OmegaNode axis) :=
  fun u v =>
    match decEq (omegaNodeCode axis u) (omegaNodeCode axis v) with
    | .isTrue h => isTrue (omegaNodeCode_injective axis h)
    | .isFalse h => isFalse (fun e => h (congrArg (omegaNodeCode axis) e))

instance omegaNodeDecidableEq (axis : TreeN) : DecidableEq (OmegaNode axis) :=
  omegaNodeDecEq axis

theorem omegaSupportedSum_le {α : Type} [DecidableEq α]
    (S F : List α) (hS : NodupL S) (hF : NodupL F)
    (f : α → QStar) (hpos : ∀ x, 𝟘 ≤ f x)
    (hzero : ∀ x, ¬ InL x S → f x = 𝟘) :
    sumL F f ≤ sumL S f := by
  let E : List α := FTree.dedupL (appL S F)
  have hE : NodupL E := FTree.nodup_dedupL _
  have hSinc : ∀ x, InL x S → InL x E := by
    intro x hx
    exact (FTree.mem_dedupL (appL S F) x).mpr (inL_appL_left F hx)
  have hFinc : ∀ x, InL x F → InL x E := by
    intro x hx
    exact (FTree.mem_dedupL (appL S F) x).mpr (inL_appL_right S hx)
  let g : α → QStar := fun x => if memB x F then f x else 𝟘
  have hFg : sumL F f = sumL F g := by
    apply sumL_congr
    intro x hx
    dsimp [g]
    rw [memB_true hx]
    rfl
  have hFE : sumL F g = sumL E g := by
    apply sumL_sub_carrier hF hE hFinc
    intro x _ hx
    dsimp [g]
    rw [memB_false hx]
    rfl
  have hg : sumL E g ≤ sumL E f := by
    apply sumL_le
    intro x _
    dsimp [g]
    cases hx : memB x F with
    | true => exact TOField.le_refl _
    | false => exact hpos x
  have hSE : sumL S f = sumL E f := by
    apply sumL_sub_carrier hS hE hSinc
    intro x _ hx
    exact hzero x hx
  calc
    sumL F f = sumL F g := hFg
    _ = sumL E g := hFE
    _ ≤ sumL E f := hg
    _ = sumL S f := hSE.symm

theorem omegaFiniteGradient_energyBound (axis : TreeN)
    (U : OmegaNode axis → QStar) (S : List (OmegaOrientedEdge axis))
    (hS : ∀ e, ¬ InL e S → omegaEdgeDrop axis U e = 𝟘) :
    omegaEnergyBound axis U
      (sumL (FTree.dedupL S) (omegaEdgeCost axis U)) := by
  intro F hF
  have hzero : ∀ e, ¬ InL e (FTree.dedupL S) → omegaEdgeCost axis U e = 𝟘 := by
    intro e he
    have hnotS : ¬ InL e S := by
      intro hs
      exact he ((FTree.mem_dedupL S e).mpr hs)
    unfold omegaEdgeCost
    rw [hS e hnotS]
    exact zero_mul _
  exact omegaSupportedSum_le (FTree.dedupL S) F (FTree.nodup_dedupL S) hF
    (omegaEdgeCost axis U) (fun e => mul_self_nonneg _) hzero

theorem omegaFiniteGradient_boundedEnergy (axis : TreeN)
    (U : OmegaNode axis → QStar)
    (h : omegaFiniteGradient axis U) : omegaBoundedEnergy axis U := by
  obtain ⟨S, hS⟩ := h
  exact ⟨sumL (FTree.dedupL S) (omegaEdgeCost axis U),
    omegaFiniteGradient_energyBound axis U S hS⟩

theorem omegaEnergyBound_edge (axis : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (h : omegaEnergyBound axis U M) (e : OmegaOrientedEdge axis) :
    omegaEdgeCost axis U e ≤ M := by
  have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
  rw [← omegaEnergyOn_singleton axis U e]
  exact h [e] hsingle

theorem omegaEnergyBound_positive_of_drop (axis : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (h : omegaEnergyBound axis U M) (e : OmegaOrientedEdge axis)
    (he : omegaEdgeDrop axis U e ≠ 𝟘) : 𝟘 < M := by
  exact lt_of_lt_of_le (mul_self_pos he) (omegaEnergyBound_edge axis U M h e)

def omegaZeroGradient (axis : TreeN) (U : OmegaNode axis → QStar) : Prop :=
  ∀ e : OmegaOrientedEdge axis, omegaEdgeDrop axis U e = 𝟘

theorem omegaZeroGradient_energyOn (axis : TreeN)
    (U : OmegaNode axis → QStar) (h : omegaZeroGradient axis U)
    (F : List (OmegaOrientedEdge axis)) : omegaEnergyOn axis U F = 𝟘 := by
  unfold omegaEnergyOn
  apply sumL_eq_zero
  intro e _
  unfold omegaEdgeCost
  rw [h e]
  exact zero_mul _

theorem omegaEnergyBound_zero_iff (axis : TreeN)
    (U : OmegaNode axis → QStar) :
    omegaEnergyBound axis U 𝟘 ↔ omegaZeroGradient axis U := by
  constructor
  · intro h e
    have hnonneg := omegaEnergyOn_nonneg axis U [e]
    have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
    have hle := h [e] hsingle
    have heq : omegaEnergyOn axis U [e] = 𝟘 :=
      TOField.le_antisymm hle hnonneg
    rw [omegaEnergyOn_singleton] at heq
    unfold omegaEdgeCost at heq
    exact eq_zero_of_mul_self_eq_zero heq
  · intro h F _
    rw [omegaZeroGradient_energyOn axis U h F]
    exact TOField.le_refl _

theorem omegaZeroGradient_step (axis : TreeN)
    (U : OmegaNode axis → QStar) (h : omegaZeroGradient axis U)
    (v : OmegaNode axis) (c : TreeN) :
    U v = U (omegaStep axis v c) := by
  have hd := h (v, c)
  change U v + -(U (omegaStep axis v c)) = 𝟘 at hd
  exact (sub_eq_zero_iff _ _).mp hd

theorem omegaZeroGradient_reachable (axis : TreeN)
    (U : OmegaNode axis → QStar) (h : omegaZeroGradient axis U)
    {u v : OmegaNode axis} (hr : OmegaReach axis u v) : U u = U v := by
  induction hr with
  | refl v => rfl
  | forward v c => exact omegaZeroGradient_step axis U h v c
  | reverse _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem omegaEnergyBound_zero_reachable (axis : TreeN)
    (U : OmegaNode axis → QStar)
    (h : omegaEnergyBound axis U 𝟘)
    {u v : OmegaNode axis} (hr : OmegaReach axis u v) : U u = U v :=
  omegaZeroGradient_reachable axis U ((omegaEnergyBound_zero_iff axis U).mp h) hr

theorem omegaEnergyBound_zero_gauge (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (h : omegaEnergyBound axis U 𝟘) :
    omegaEnergyBound axis (omegaAddConstant axis U a) 𝟘 :=
  omegaEnergyBound_addConstant axis U a 𝟘 h

theorem omegaFiniteGradient_boundedEnergy_gauge (axis : TreeN)
    (U : OmegaNode axis → QStar) (a : QStar)
    (h : omegaFiniteGradient axis U) :
    omegaBoundedEnergy axis (omegaAddConstant axis U a) :=
  omegaFiniteGradient_boundedEnergy axis (omegaAddConstant axis U a)
    (omegaFiniteGradient_addConstant axis U a h)

end Rootless
end LocalStar
