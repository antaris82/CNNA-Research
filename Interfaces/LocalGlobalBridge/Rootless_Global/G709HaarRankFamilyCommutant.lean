import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G708HaarAlgebraComplexClassification

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r185RankFamilyScalar (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (u : OmegaHaarNamedEnergyCompletion p) (t : TreeR QStar) : TreeR QStar :=
  t * omegaHaarCompletion_pair p u (T u)

theorem r185RankFamily_eigen (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (X : R181ResponseExpr) (u : OmegaHaarNamedEnergyCompletion p) (t : TreeR QStar)
    (hn : t * omegaHaarCompletion_pair p u u = 𝟙)
    (hX : ∀ x, r181ResponseEval p X x = omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p u x) u) :
    T u = omegaHaarCompletion_scale p (r185RankFamilyScalar p T u t) u := by
  have h := r181SectorCommutant_expr p T hT ha hs X u
  rw [hX u,hn,omegaHaarCompletion_scale_one,hX (T u)] at h
  exact h

theorem r185RankFamily_coord (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (X : R181ResponseExpr) (u x : OmegaHaarNamedEnergyCompletion p) (t : TreeR QStar)
    (hn : t * omegaHaarCompletion_pair p u u = 𝟙)
    (hX : ∀ y, r181ResponseEval p X y = omegaHaarCompletion_scale p (t * omegaHaarCompletion_pair p u y) u) :
    omegaHaarCompletion_pair p u (T x) = r185RankFamilyScalar p T u t * omegaHaarCompletion_pair p u x := by
  have h := r181SectorCommutant_expr p T hT ha hs X x
  rw [hX x,hs,r185RankFamily_eigen p T hT ha hs X u t hn hX,omegaHaarCompletion_scale_mul,hX (T x)] at h
  have hp := congrArg (omegaHaarCompletion_pair p u) h
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hp
  let g := omegaHaarCompletion_pair p u u
  let a := omegaHaarCompletion_pair p u x
  let b := omegaHaarCompletion_pair p u (T x)
  let c := r185RankFamilyScalar p T u t
  change ((t*a)*c)*g = (t*b)*g at hp
  have hleft : ((t*a)*c)*g = c*a := by
    rw [mul_assoc t a c,mul_comm a c,← mul_assoc t c a,mul_comm (t*c) a,mul_assoc a (t*c) g,
      mul_comm t c,mul_assoc c t g,show t*g = 𝟙 from hn,mul_one,mul_comm a c]
  have hright : (t*b)*g = b := by
    rw [mul_comm t b,mul_assoc b t g,show t*g = 𝟙 from hn,mul_one]
  exact hright.symm.trans (hp.symm.trans hleft)

theorem r185RankFamily_overlap (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (u v : OmegaHaarNamedEnergyCompletion p) (c d : TreeR QStar)
    (hu : ∀ x, omegaHaarCompletion_pair p u (T x) = c * omegaHaarCompletion_pair p u x)
    (hv : T v = omegaHaarCompletion_scale p d v)
    (h : omegaHaarCompletion_pair p u v ≠ 𝟘) : c = d := by
  have he := hu v
  rw [hv,omegaHaarCompletion_pair_scale_right] at he
  apply TreeR.mul_left_cancel_of_ne h
  rw [mul_comm (omegaHaarCompletion_pair p u v) c,mul_comm (omegaHaarCompletion_pair p u v) d]
  exact he.symm

inductive R185OverlapReach {α : Type} (p : OmegaNode TreeN.zero) (u : α → OmegaHaarNamedEnergyCompletion p) : α → α → Prop
  | refl (i : α) : R185OverlapReach p u i i
  | step {i j k : α} : R185OverlapReach p u i j → omegaHaarCompletion_pair p (u j) (u k) ≠ 𝟘 → R185OverlapReach p u i k

theorem r185OverlapReach_constant {α : Type} (p : OmegaNode TreeN.zero) (u : α → OmegaHaarNamedEnergyCompletion p)
    (s : α → TreeR QStar) (h : ∀ i j, omegaHaarCompletion_pair p (u i) (u j) ≠ 𝟘 → s i = s j)
    {i j : α} (hr : R185OverlapReach p u i j) : s i = s j := by
  induction hr with
  | refl => rfl
  | step _ he ih => exact ih.trans (h _ _ he)

theorem r185TotalRankFamily_scalar {α : Type} (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R181SectorCommutant p T)
    (ha : ∀ U V, T (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (T U) (T V))
    (hs : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (T U))
    (u : α → OmegaHaarNamedEnergyCompletion p) (t : α → TreeR QStar) (X : α → R181ResponseExpr)
    (hn : ∀ i, t i * omegaHaarCompletion_pair p (u i) (u i) = 𝟙)
    (hX : ∀ i x, r181ResponseEval p (X i) x = omegaHaarCompletion_scale p (t i * omegaHaarCompletion_pair p (u i) x) (u i))
    (seed : α) (hc : ∀ i, R185OverlapReach p u seed i)
    (ht : ∀ U V : OmegaHaarNamedEnergyCompletion p, (∀ i, omegaHaarCompletion_pair p (u i) U = omegaHaarCompletion_pair p (u i) V) → U = V) :
    ∀ x, T x = omegaHaarCompletion_scale p (r185RankFamilyScalar p T (u seed) (t seed)) x := by
  let s := fun i => r185RankFamilyScalar p T (u i) (t i)
  have he (i : α) := r185RankFamily_eigen p T hT ha hs (X i) (u i) (t i) (hn i) (hX i)
  have hp (i : α) (x : OmegaHaarNamedEnergyCompletion p) := r185RankFamily_coord p T hT ha hs (X i) (u i) x (t i) (hn i) (hX i)
  have hh (i j : α) (h : omegaHaarCompletion_pair p (u i) (u j) ≠ 𝟘) : s i = s j :=
    r185RankFamily_overlap p T (u i) (u j) (s i) (s j) (hp i) (he j) h
  intro x
  apply ht
  intro i
  rw [hp i x,omegaHaarCompletion_pair_scale_right]
  exact congrArg (fun r : TreeR QStar => r * omegaHaarCompletion_pair p (u i) x) (r185OverlapReach_constant p u s hh (hc i)).symm

end Rootless
end LocalStar
