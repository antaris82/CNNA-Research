import Phase3_0001.Reduction
import Rootless_Global.G699HaarFiniteResponseCommutant

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

def p3FiniteLeakQ : QStar :=
  ((𝟙+𝟙)*(𝟙+𝟙))*inv ((natCast (TreeN.succ (TreeN.succ TreeN.one)) : QStar)*natCast (TreeN.succ (TreeN.succ TreeN.one)))

theorem p3_finite_leak_positive : (𝟘 : QStar) < p3FiniteLeakQ := by decide +kernel

private theorem p3_root_entry_scalar :
    -(𝟙+𝟙 : QStar) * ((𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))) *
      (𝟘 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one))))) = p3FiniteLeakQ :=
  -- Host-Patch: keine DecidableEq-Instanz für QStar im Importkontext; Gleichheit aus zwei ≤-Entscheidungen.
  TOField.le_antisymm (by decide +kernel) (by decide +kernel)

theorem p3_actual_edge_transfer (o : OmegaNode TreeN.zero) :
    r164EdgeCoord o (omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
      (r163EdgeUnit o (o,TreeN.zero))) (o,TreeN.succ TreeN.one) = TreeR.ofQ p3FiniteLeakQ := by
  let a : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩
  let d : OmegaHaarAnchorIndex := ⟨o,TreeN.one⟩
  let e : OmegaOrientedEdge TreeN.zero := (o,TreeN.zero)
  let f : OmegaOrientedEdge TreeN.zero := (o,TreeN.succ TreeN.one)
  let U := r163EdgeUnit o e
  let V := r163EdgeUnit o f
  have hne : e ≠ f := fun h => TreeN.succ_ne_zero _ (congrArg Prod.snd h).symm
  have ho : ∀ n, ¬ InL f (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n) :=
    r183RootEdge_omitted o TreeN.zero (TreeN.succ TreeN.one) (TreeN.lt_irrefl _)
  have hz (X : OmegaHaarNamedEnergyCompletion o) :
      omegaHaarCompletion_pair o V (omegaHaarCompletion_reminimize o a X) = 𝟘 := by
    change omegaHaarCompletion_pair o (r163EdgeUnit o f) (omegaHaarCompletion_reminimize o a X) = 𝟘
    rw [omegaHaarCompletion_pair_comm,r163EdgeUnit_pair]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero o a X f ho
  let q := TreeN.succ (TreeN.succ TreeN.one)
  let i : Child q := Child.first (TreeN.zero_lt_succ _)
  let j : Child q := ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩
  have hji : i.idx ≠ j.idx := fun h => TreeN.succ_ne_zero _ h.symm
  have hQ := r183RootProjectorEntry o o TreeN.one j i
  rw [pt_ne (Ne.symm hji)] at hQ
  change omegaHaarCompletion_pair o V (omegaHaarCompletion_reminimize o d U) = _ at hQ
  have hVU : omegaHaarCompletion_pair o V U = 𝟘 := r163EdgeUnit_pair_distinct o f e hne
  change omegaHaarCompletion_pair o (omegaHaarCompletion_responseStep o a d U) V = _
  rw [omegaHaarCompletion_pair_comm o (omegaHaarCompletion_responseStep o a d U) V,
    omegaHaarCompletion_responseStep_pair_expand]
  simp only [hz,hQ,hVU,mul_zero,neg_zero,zero_add,add_zero]
  unfold omegaRealTwo
  rw [← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← neg_mul]
  exact congrArg TreeR.ofQ p3_root_entry_scalar

private theorem p3_singleton_nodup (e : OmegaOrientedEdge TreeN.zero) : NodupL [e] := by
  change (¬ False) ∧ True
  exact ⟨fun h => h.elim,trivial⟩

theorem p3_edge_unit_fixed (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeProjection p [e] (r163EdgeUnit p e) = r163EdgeUnit p e := by
  apply (r164EdgeProjection_fixed_iff p [e] (p3_singleton_nodup e) _).mpr
  intro f hf
  change omegaHaarCompletion_pair p (r163EdgeUnit p e) (r163EdgeUnit p f) = 𝟘
  apply r163EdgeUnit_pair_distinct
  intro he
  exact hf (Or.inl he)

theorem p3_singleton_residual_coord (o : OmegaNode TreeN.zero) :
    let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ (r163EdgeUnit o (o,TreeN.zero))
    r164EdgeCoord o (omegaHaarCompletion_difference o Y (r164EdgeProjection o [(o,TreeN.zero)] Y))
      (o,TreeN.succ TreeN.one) = TreeR.ofQ p3FiniteLeakQ := by
  dsimp only
  let e : OmegaOrientedEdge TreeN.zero := (o,TreeN.zero)
  let f : OmegaOrientedEdge TreeN.zero := (o,TreeN.succ TreeN.one)
  let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ (r163EdgeUnit o e)
  have hn : ¬ InL f [e] := by
    intro h
    cases h with
    | inl he => exact TreeN.succ_ne_zero _ (congrArg Prod.snd he)
    | inr hf => exact hf.elim
  have hz : r164EdgeCoord o (r164EdgeProjection o [e] Y) f = 𝟘 :=
    r164EdgeSum_coord_out o [e] (p3_singleton_nodup e) _ f hn
  change r164EdgeCoord o (omegaHaarCompletion_difference o Y (r164EdgeProjection o [e] Y)) f = _
  calc
    _ = r164EdgeCoord o Y f + -r164EdgeCoord o (r164EdgeProjection o [e] Y) f :=
      omegaHaarCompletion_pair_difference_left o Y (r164EdgeProjection o [e] Y) (r163EdgeUnit o f)
    _ = _ := by rw [hz,neg_zero,add_zero]; exact p3_actual_edge_transfer o

theorem p3_edge_coord_energy_le (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord p U e * r164EdgeCoord p U e ≤ omegaHaarCompletion_energy p U := by
  have h := (omegaHaarCompletion_energy_exact p U).1 _ ⟨[e],p3_singleton_nodup e,rfl⟩
  rw [omegaRealEnergyOn_singleton] at h
  unfold omegaRealEdgeCost at h
  rw [r164EdgeCoord_drop]
  exact h

theorem p3_actual_singleton_energy_loss (o : OmegaNode TreeN.zero) :
    let U := r163EdgeUnit o (o,TreeN.zero)
    let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U
    TreeR.ofQ (p3FiniteLeakQ*p3FiniteLeakQ) ≤ omegaHaarCompletion_energy o U +
      -omegaHaarCompletion_energy o (r164EdgeProjection o [(o,TreeN.zero)] Y) := by
  dsimp only
  let e : OmegaOrientedEdge TreeN.zero := (o,TreeN.zero)
  let f : OmegaOrientedEdge TreeN.zero := (o,TreeN.succ TreeN.one)
  let U := r163EdgeUnit o e
  let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U
  let R := r164EdgeProjection o [e]
  have h := p3_projection_energy_split o R (r164EdgeProjection_selfAdjoint o [e])
    (r164EdgeProjection_idem o [e] (p3_singleton_nodup e)) Y
  change omegaHaarCompletion_energy o (R Y) + omegaHaarCompletion_energy o (omegaHaarCompletion_difference o Y (R Y)) =
    omegaHaarCompletion_energy o Y at h
  have hY : omegaHaarCompletion_energy o Y = omegaHaarCompletion_energy o U := omegaHaarCompletion_responseStep_energy o _ _ U
  rw [hY] at h
  have hb := p3_edge_coord_energy_le o (omegaHaarCompletion_difference o Y (R Y)) f
  have hl := p3_singleton_residual_coord o
  change r164EdgeCoord o (omegaHaarCompletion_difference o Y (R Y)) f = TreeR.ofQ p3FiniteLeakQ at hl
  rw [hl,← TreeR.ofQ_mul] at hb
  change TreeR.ofQ (p3FiniteLeakQ*p3FiniteLeakQ) ≤ omegaHaarCompletion_energy o U + -omegaHaarCompletion_energy o (R Y)
  rw [← h,add_comm (omegaHaarCompletion_energy o (R Y)),add_assoc,add_neg_cancel,add_zero]
  exact hb

theorem p3_actual_singleton_strict_loss (o : OmegaNode TreeN.zero) :
    let U := r163EdgeUnit o (o,TreeN.zero)
    let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U
    (𝟘 : TreeR QStar) < omegaHaarCompletion_energy o U +
      -omegaHaarCompletion_energy o (r164EdgeProjection o [(o,TreeN.zero)] Y) := by
  apply TreeR.lt_of_lt_of_le _ (p3_actual_singleton_energy_loss o)
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (TOField.mul_pos p3_finite_leak_positive p3_finite_leak_positive)

def p3FiniteKeepQ : QStar :=
  (𝟙 + inv (𝟙+𝟙)) + -((𝟙+𝟙)*((𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))) *
    (𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one))))))

def p3FiniteLossQ : QStar := 𝟙 + -(p3FiniteKeepQ*p3FiniteKeepQ)

theorem p3_finite_exact_loss_positive : (𝟘 : QStar) < p3FiniteLossQ := by
  -- Host-Patch: `decide +kernel` auf `1 − keep²` übersteigt 4,5 GB; Beweis über 0 ≤ keep < 1.
  have h0 : (𝟘 : QStar) ≤ p3FiniteKeepQ := by decide +kernel
  have h1 : p3FiniteKeepQ < (𝟙 : QStar) := by decide +kernel
  have h2 : p3FiniteKeepQ * p3FiniteKeepQ < 𝟙 := by
    apply TOField.lt_of_le_of_lt (TOField.mul_le_mul_of_nonneg_left h0 (TOField.le_of_lt h1))
    rw [mul_one]
    exact h1
  have h3 := TOField.add_lt_add_right (-(p3FiniteKeepQ * p3FiniteKeepQ)) h2
  rw [add_neg_cancel] at h3
  exact h3

private theorem p3_root_diagonal_scalar :
    (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙 + -inv (natCast (TreeN.succ TreeN.one))) *
      (𝟙 + -inv (natCast (TreeN.succ TreeN.one)))) +
      (-((𝟙+𝟙)*((𝟙 + -inv (natCast (TreeN.succ TreeN.one))) *
        (𝟙 + -inv (natCast (TreeN.succ TreeN.one))))) +
        (-((𝟙+𝟙)*((𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))) *
          (𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))))) + 𝟙))) = p3FiniteKeepQ := by
  -- Host-Patch: direkte Kernelentscheidung rekursiert zu tief; der ternäre Term ist beidseitig identisch.
  have hAB : ((𝟙+𝟙)*(𝟙+𝟙))*((𝟙 + -inv (natCast (TreeN.succ TreeN.one))) *
      (𝟙 + -inv (natCast (TreeN.succ TreeN.one)))) +
      -((𝟙+𝟙)*((𝟙 + -inv (natCast (TreeN.succ TreeN.one))) *
        (𝟙 + -inv (natCast (TreeN.succ TreeN.one))))) = (inv (𝟙+𝟙) : QStar) :=
    TOField.le_antisymm (by decide +kernel) (by decide +kernel)
  have hre : ∀ a c : QStar, a + (c + 𝟙) = (𝟙 + a) + c := fun a c => by
    rw [add_comm c 𝟙, ← add_assoc, add_comm a 𝟙]
  unfold p3FiniteKeepQ
  rw [← add_assoc, hAB]
  exact hre _ _

theorem p3_root_binary_ternary_nested (o : OmegaNode TreeN.zero) :
    OmegaHaarAnchorLE ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ :=
  ⟨TreeN.le_of_lt (TreeN.zero_lt_succ TreeN.zero),OmegaSelectedWordReach.origin⟩

theorem p3_root_response_involution (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
      (omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U) = U := by
  have h := omegaHaarCompletion_responseStep_inverse o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U
  rw [← omegaHaarCompletion_responseStep_nested_reverse_eq o _ _ (p3_root_binary_ternary_nested o)
    (omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U)] at h
  exact h

theorem p3_actual_edge_diagonal (o : OmegaNode TreeN.zero) :
    r164EdgeCoord o (omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
      (r163EdgeUnit o (o,TreeN.zero))) (o,TreeN.zero) = TreeR.ofQ p3FiniteKeepQ := by
  let a : OmegaHaarAnchorIndex := ⟨o,TreeN.zero⟩
  let d : OmegaHaarAnchorIndex := ⟨o,TreeN.one⟩
  let U := r163EdgeUnit o (o,TreeN.zero)
  let i : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
  let j : Child (TreeN.succ (TreeN.succ TreeN.one)) := Child.first (TreeN.zero_lt_succ _)
  have hp := r183RootProjectorEntry o o TreeN.zero i i
  have hq := r183RootProjectorEntry o o TreeN.one j j
  rw [pt_self] at hp hq
  change omegaHaarCompletion_pair o U (omegaHaarCompletion_reminimize o a U) = _ at hp
  change omegaHaarCompletion_pair o U (omegaHaarCompletion_reminimize o d U) = _ at hq
  change omegaHaarCompletion_pair o (omegaHaarCompletion_responseStep o a d U) U = _
  rw [omegaHaarCompletion_pair_comm o (omegaHaarCompletion_responseStep o a d U) U,
    omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_reminimize_nested_down o a d (p3_root_binary_ternary_nested o) U,
    hp,hq]
  rw [r163EdgeUnit_pair_self]
  unfold omegaRealTwo
  simp only [← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_mul,← TreeR.ofQ_neg] <;>
    exact congrArg TreeR.ofQ p3_root_diagonal_scalar

theorem p3_singleton_projection (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero)
    (U : OmegaHaarNamedEnergyCompletion p) :
    r164EdgeProjection p [e] U = omegaHaarCompletion_scale p (r164EdgeCoord p U e) (r163EdgeUnit p e) := by
  change omegaHaarCompletion_add p (omegaHaarCompletion_scale p (r164EdgeCoord p U e) (r163EdgeUnit p e))
    (omegaHaarCompletion_zero p) = _
  exact omegaHaarCompletion_add_zero p _

theorem p3_actual_singleton_compression (o : OmegaNode TreeN.zero) :
    r164EdgeProjection o [(o,TreeN.zero)] (omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
      (r163EdgeUnit o (o,TreeN.zero))) =
      omegaHaarCompletion_scale o (TreeR.ofQ p3FiniteKeepQ) (r163EdgeUnit o (o,TreeN.zero)) := by
  rw [p3_singleton_projection,p3_actual_edge_diagonal]

theorem p3_actual_singleton_exact_loss (o : OmegaNode TreeN.zero) :
    let U := r163EdgeUnit o (o,TreeN.zero)
    let Y := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩ U
    omegaHaarCompletion_energy o U + -omegaHaarCompletion_energy o (r164EdgeProjection o [(o,TreeN.zero)] Y) =
      TreeR.ofQ p3FiniteLossQ := by
  dsimp only
  rw [p3_actual_singleton_compression,omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self o (r163EdgeUnit o (o,TreeN.zero)),r163EdgeUnit_pair_self,mul_one]
  unfold p3FiniteLossQ
  simp only [← TreeR.ofQ_one,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem p3_actual_singleton_return (o : OmegaNode TreeN.zero) :
    let U := r163EdgeUnit o (o,TreeN.zero)
    let T := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
    r164EdgeProjection o [(o,TreeN.zero)] (T (T U)) = U := by
  dsimp only
  rw [p3_root_response_involution,p3_edge_unit_fixed]

theorem p3_step_scale (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (c : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_scale p c U) =
      omegaHaarCompletion_scale p c (omegaHaarCompletion_responseStep p a d U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a C _,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_responseStep_reverseAdjoint p d a C U]

theorem p3_actual_singleton_repeated (o : OmegaNode TreeN.zero) :
    let U := r163EdgeUnit o (o,TreeN.zero)
    let T := omegaHaarCompletion_responseStep o ⟨o,TreeN.zero⟩ ⟨o,TreeN.one⟩
    let R := r164EdgeProjection o [(o,TreeN.zero)]
    R (T (R (T U))) = omegaHaarCompletion_scale o (TreeR.ofQ (p3FiniteKeepQ*p3FiniteKeepQ)) U := by
  dsimp only
  rw [p3_actual_singleton_compression,p3_step_scale,
    r165SelfAdjoint_scale o (r164EdgeProjection o [(o,TreeN.zero)]) (r164EdgeProjection_selfAdjoint o [(o,TreeN.zero)]),
    p3_actual_singleton_compression,omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3FiniteLeakQ
#print axioms LocalStar.Rootless.p3_finite_leak_positive
#print axioms LocalStar.Rootless.p3_actual_edge_transfer
#print axioms LocalStar.Rootless.p3_edge_unit_fixed
#print axioms LocalStar.Rootless.p3_singleton_residual_coord
#print axioms LocalStar.Rootless.p3_edge_coord_energy_le
#print axioms LocalStar.Rootless.p3_actual_singleton_energy_loss
#print axioms LocalStar.Rootless.p3_actual_singleton_strict_loss
#print axioms LocalStar.Rootless.p3FiniteKeepQ
#print axioms LocalStar.Rootless.p3FiniteLossQ
#print axioms LocalStar.Rootless.p3_finite_exact_loss_positive
#print axioms LocalStar.Rootless.p3_root_binary_ternary_nested
#print axioms LocalStar.Rootless.p3_root_response_involution
#print axioms LocalStar.Rootless.p3_actual_edge_diagonal
#print axioms LocalStar.Rootless.p3_singleton_projection
#print axioms LocalStar.Rootless.p3_actual_singleton_compression
#print axioms LocalStar.Rootless.p3_actual_singleton_exact_loss
#print axioms LocalStar.Rootless.p3_actual_singleton_return
#print axioms LocalStar.Rootless.p3_step_scale
#print axioms LocalStar.Rootless.p3_actual_singleton_repeated
