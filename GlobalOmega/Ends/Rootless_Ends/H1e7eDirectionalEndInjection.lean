import Rootless_Ends.H1e7dBackwardEndEmbedding

namespace LocalStar
namespace Rootless

def omegaCanonicalBackwardEnd : OmegaCertifiedRayEnd TreeN.zero :=
  omegaCertifiedBackwardEndOf TreeN.zero (OmegaNode.spine TreeZ.zeroZ)

theorem omegaCanonicalBackwardEnd_eq (v : OmegaNode TreeN.zero) :
    omegaCanonicalBackwardEnd = omegaCertifiedBackwardEndOf TreeN.zero v := by
  exact omegaCertifiedBackwardEnd_all (OmegaNode.spine TreeZ.zeroZ) v

def OmegaDirectionalRayEnd : Type :=
  Sum PUnit (OmegaForwardEnd TreeN.zero)

def omegaDirectionalEndIntoCertified :
    OmegaDirectionalRayEnd → OmegaCertifiedRayEnd TreeN.zero
  | Sum.inl _ => omegaCanonicalBackwardEnd
  | Sum.inr x => omegaForwardEndIntoCertified x

theorem omegaDirectionalEndIntoCertified_inl (u : PUnit) :
    omegaDirectionalEndIntoCertified (Sum.inl u) =
      omegaCanonicalBackwardEnd := by
  rfl

theorem omegaDirectionalEndIntoCertified_inr
    (x : OmegaForwardEnd TreeN.zero) :
    omegaDirectionalEndIntoCertified (Sum.inr x) =
      omegaForwardEndIntoCertified x := by
  rfl

theorem omegaCanonicalBackwardEnd_ne_forward
    (x : OmegaForwardEnd TreeN.zero) :
    omegaCanonicalBackwardEnd ≠ omegaForwardEndIntoCertified x := by
  refine Quotient.inductionOn
    (motive := fun q => omegaCanonicalBackwardEnd ≠ omegaForwardEndIntoCertified q)
    x ?_
  intro y
  exact omegaCertifiedBackwardEnd_ne_forward
    (OmegaNode.spine TreeZ.zeroZ) y

theorem omegaDirectionalEndIntoCertified_injective :
    Function.Injective omegaDirectionalEndIntoCertified := by
  intro a b h
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      exact congrArg
        (fun t : PUnit => (Sum.inl t : OmegaDirectionalRayEnd))
        (PUnit.ext u v)
    | inr y =>
      exfalso
      exact (omegaCanonicalBackwardEnd_ne_forward y) h
  | inr x =>
    cases b with
    | inl u =>
      exfalso
      exact (omegaCanonicalBackwardEnd_ne_forward x) h.symm
    | inr y =>
      exact congrArg
        (fun t : OmegaForwardEnd TreeN.zero => (Sum.inr t : OmegaDirectionalRayEnd))
        (omegaForwardEndIntoCertified_injective h)

theorem omegaDirectionalEndIntoCertified_eq_iff
    (a b : OmegaDirectionalRayEnd) :
    omegaDirectionalEndIntoCertified a = omegaDirectionalEndIntoCertified b ↔
      a = b := by
  constructor
  · intro h
    exact omegaDirectionalEndIntoCertified_injective h
  · intro h
    exact congrArg omegaDirectionalEndIntoCertified h

end Rootless
end LocalStar

