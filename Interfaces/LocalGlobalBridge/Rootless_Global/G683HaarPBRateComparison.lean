import Rootless_Global.G597HaarBoundaryHierarchicalKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r181LevelSum (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r181LevelSum q n + omegaWordLevelCount q n

theorem r181LevelSum_closed_cert :
    polyCheck ((PE.var TreeN.one + -PE.one) + (PE.var TreeN.zero + -PE.one)*PE.var TreeN.one)
      (PE.var TreeN.zero*PE.var TreeN.one + -PE.one) = true := by decide +kernel

theorem r181LevelSum_closed (q n : TreeN) :
    (natCast q + -𝟙)*r181LevelSum q n = omegaWordLevelCount q n + -𝟙 := by
  induction n with
  | nil =>
    change (natCast q + -𝟙)*(𝟘 : QStar) = 𝟙 + -𝟙
    rw [mul_zero,add_neg_cancel]
  | cons c n ih =>
    change (natCast q + -𝟙)*(r181LevelSum q n + omegaWordLevelCount q n) =
      natCast q*omegaWordLevelCount q n + -𝟙
    rw [left_distrib,ih]
    exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r181LevelSum_closed_cert

def r181PBScaledRate (q n : TreeN) : QStar :=
  (𝟙+𝟙)*((natCast q + -𝟙)*r181LevelSum q n + natCast q*omegaWordLevelCount q n)

theorem r181PBScaledRate_affine_cert :
    polyCheck ((PE.var TreeN.zero + -PE.one)*((PE.one+PE.one)*((PE.var TreeN.one + -PE.one)+PE.var TreeN.zero*PE.var TreeN.one)))
      (((PE.one+PE.one)*(PE.var TreeN.zero+PE.one))*((PE.var TreeN.zero + -PE.one)*PE.var TreeN.one) +
        -((PE.one+PE.one)*(PE.var TreeN.zero + -PE.one))) = true := by decide +kernel

theorem r181PBScaledRate_affine (q n : TreeN) :
    (natCast q + -𝟙)*r181PBScaledRate q n =
      ((𝟙+𝟙)*(natCast q+𝟙))*omegaHaarEnergyRate q n + -((𝟙+𝟙)*(natCast q + -𝟙)) := by
  unfold r181PBScaledRate omegaHaarEnergyRate
  rw [r181LevelSum_closed]
  exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r181PBScaledRate_affine_cert

def r181PBScaledKernel (q n : TreeN) : QStar :=
  (𝟙+𝟙)*(natCast q*(omegaWordLevelCount q n*omegaWordLevelCount q n))

theorem r181PBScaledKernel_affine_cert :
    polyCheck ((PE.one+PE.one)*((PE.var TreeN.zero + -PE.one)*(PE.var TreeN.zero*(PE.var TreeN.one*PE.var TreeN.one)+PE.one)) +
        -((PE.one+PE.one)*(PE.var TreeN.zero + -PE.one)))
      ((PE.var TreeN.zero + -PE.one)*((PE.one+PE.one)*(PE.var TreeN.zero*(PE.var TreeN.one*PE.var TreeN.one)))) = true := by decide +kernel

theorem r181PBScaledKernel_affine (q n : TreeN) :
    ((𝟙+𝟙)*(natCast q+𝟙))*r164PrefixKernelMagnitude q n + -((𝟙+𝟙)*(natCast q + -𝟙)) =
      (natCast q + -𝟙)*r181PBScaledKernel q n := by
  rw [mul_assoc,r164PrefixKernel_closed]
  unfold r181PBScaledKernel
  exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r181PBScaledKernel_affine_cert

end Rootless
end LocalStar
