import Phase3_0035.OperatorTopology
import Rootless_Ends.H1e7cForwardEndEmbedding

namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3ai_cantor_separated : p3ahBoolSeparated (TreeN → Bool) := by
  intro a b h
  funext i
  exact h (fun r => r i)

theorem p3ai_topology_ext {X : Type} (T U : Topology X) (h : T.IsOpen = U.IsOpen) : T = U := by
  cases T; cases U; cases h; rfl

theorem p3ai_signed_topology_eq (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    p3ahSignedTopology o b x ρ = Ray.prefixTopology Bool :=
  p3ai_topology_ext _ _ (funext fun U => propext (p3ah_strong_open_iff_prefix o b x ρ U))

def p3aiBitLabel (v : Bool) : TreeN := if v then TreeN.one else TreeN.zero

theorem p3ai_bit_label_injective : Function.Injective p3aiBitLabel := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (TreeN.succ_ne_zero TreeN.zero h.symm)
  · exact False.elim (TreeN.succ_ne_zero TreeN.zero h)
  · rfl

def p3aiBinaryLabels (σ : Ray Bool) : RayOmega := fun i => p3aiBitLabel (σ i)

theorem p3ai_binary_labels_injective : Function.Injective p3aiBinaryLabels := by
  intro σ τ h
  funext i
  exact p3ai_bit_label_injective (congrArg (fun r : RayOmega => r i) h)

theorem p3ai_bit_label_ne_third (v : Bool) : p3aiBitLabel v ≠ TreeN.succ TreeN.one := by
  cases v
  · intro h
    exact TreeN.succ_ne_zero TreeN.one h.symm
  · intro h
    exact TreeN.succ_ne_zero TreeN.zero (TreeN.succ_injective h).symm

def p3aiBinaryEnd (base : OmegaNode TreeN.zero) (σ : Ray Bool) : OmegaForwardEnd TreeN.zero :=
  omegaForwardEndOf ⟨base,p3aiBinaryLabels σ⟩

theorem p3ai_binary_end_injective (base : OmegaNode TreeN.zero) : Function.Injective (p3aiBinaryEnd base) := by
  intro σ τ h
  apply p3ai_binary_labels_injective
  exact omegaForwardCutEq_same_origin_labels base _ _ ((omegaForwardEnd_eq_iff_cutEq _ _).1 h)

theorem p3ai_binary_end_not_all (base : OmegaNode TreeN.zero) :
    ∃ e : OmegaForwardEnd TreeN.zero, ∀ σ, p3aiBinaryEnd base σ ≠ e := by
  let r : RayOmega := fun _ => TreeN.succ TreeN.one
  refine ⟨omegaForwardEndOf ⟨base,r⟩,fun σ h => ?_⟩
  have he := omegaForwardCutEq_same_origin_labels base (p3aiBinaryLabels σ) r
    ((omegaForwardEnd_eq_iff_cutEq _ _).1 h)
  exact p3ai_bit_label_ne_third (σ TreeN.zero) (congrArg (fun t : RayOmega => t TreeN.zero) he)

def p3aiOperatorEnd (base o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (T : p3aiOptimalOperator o b x ρ) : OmegaCertifiedRayEnd TreeN.zero :=
  omegaForwardEndIntoCertified (p3aiBinaryEnd base (p3aiDecode o b x ρ T))

theorem p3ai_operator_end_injective (base o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    Function.Injective (p3aiOperatorEnd base o b x ρ) := by
  intro T U h
  exact p3ai_decode_injective o b x ρ (p3ai_binary_end_injective base (omegaForwardEndIntoCertified_injective h))

theorem p3ai_binary_labels_agree (σ τ : Ray Bool) (r : TreeN) :
    Ray.Agree r (p3aiBinaryLabels σ) (p3aiBinaryLabels τ) ↔ Ray.Agree r σ τ := by
  constructor
  · intro h
    apply Ray.agree_of_pointwise
    intro i hi
    exact p3ai_bit_label_injective (Ray.pointwise_of_agree h i hi)
  · intro h
    apply Ray.agree_of_pointwise
    intro i hi
    exact congrArg p3aiBitLabel (Ray.pointwise_of_agree h i hi)

theorem p3ai_binary_labels_open_preimage (U : RayOmega → Prop) (hU : (Ray.prefixTopology TreeN).IsOpen U) :
    (Ray.prefixTopology Bool).IsOpen (fun σ => U (p3aiBinaryLabels σ)) := by
  intro σ hσ
  obtain ⟨r,hr⟩ := hU (p3aiBinaryLabels σ) hσ
  exact ⟨r,fun τ ht => hr _ ((p3ai_binary_labels_agree τ σ r).2 ht)⟩

theorem p3ai_operator_end_not_all (base o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ∃ e : OmegaCertifiedRayEnd TreeN.zero, ∀ T : p3aiOptimalOperator o b x ρ, p3aiOperatorEnd base o b x ρ T ≠ e := by
  obtain ⟨e,he⟩ := p3ai_binary_end_not_all base
  exact ⟨omegaForwardEndIntoCertified e,fun T h => he (p3aiDecode o b x ρ T) (omegaForwardEndIntoCertified_injective h)⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ai_cantor_separated
#print axioms LocalStar.Rootless.p3ai_topology_ext
#print axioms LocalStar.Rootless.p3ai_signed_topology_eq
#print axioms LocalStar.Rootless.p3aiBitLabel
#print axioms LocalStar.Rootless.p3ai_bit_label_injective
#print axioms LocalStar.Rootless.p3aiBinaryLabels
#print axioms LocalStar.Rootless.p3ai_binary_labels_injective
#print axioms LocalStar.Rootless.p3ai_bit_label_ne_third
#print axioms LocalStar.Rootless.p3aiBinaryEnd
#print axioms LocalStar.Rootless.p3ai_binary_end_injective
#print axioms LocalStar.Rootless.p3ai_binary_end_not_all
#print axioms LocalStar.Rootless.p3aiOperatorEnd
#print axioms LocalStar.Rootless.p3ai_operator_end_injective
#print axioms LocalStar.Rootless.p3ai_binary_labels_agree
#print axioms LocalStar.Rootless.p3ai_binary_labels_open_preimage
#print axioms LocalStar.Rootless.p3ai_operator_end_not_all
