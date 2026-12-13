import Rootless_Global.G467HaarBalanceProjection
import Rootless_Global.G460HaarGraphClosedness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarBalanceMC {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (X : MC (omegaHaarWeightedForm q hq)) : MC (omegaHaarWeightedForm q hq) where
  seq := fun n => omegaHaarBalancePot (X.seq n)
  mod := X.mod
  cauchy := by
    intro k i j hi hj
    let Q := omegaHaarWeightedForm q hq
    change Q.sq ((omegaHaarBalancePot (X.seq i)).sub (omegaHaarBalancePot (X.seq j))) ≤ _
    rw [Q.sq_congr (omegaHaarBalancePot_sub (X.seq i) (X.seq j)).symm]
    exact le_trans (omegaHaarBalancePot_sq_le hq ((X.seq i).sub (X.seq j))) (X.cauchy k i j hi hj)

theorem omegaHaarBalanceMC_resp {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    {X Y : MC (omegaHaarWeightedForm q hq)} (h : MRel _ X Y) : MRel _ (omegaHaarBalanceMC hq X) (omegaHaarBalanceMC hq Y) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  let Q := omegaHaarWeightedForm q hq
  change Q.sq ((omegaHaarBalancePot (X.seq n)).sub (omegaHaarBalancePot (Y.seq n))) ≤ _
  rw [Q.sq_congr (omegaHaarBalancePot_sub (X.seq n) (Y.seq n)).symm]
  exact le_trans (omegaHaarBalancePot_sq_le hq ((X.seq n).sub (Y.seq n))) (hN n hn)

def omegaHaarBalanceProjection {q : TreeN} (hq : (𝟘 : QStar) < natCast q) : OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  Quotient.lift (fun X => cls (omegaHaarBalanceMC hq X))
    (fun _ _ h => (cls_eq_iff _ _).mpr (omegaHaarBalanceMC_resp hq h))

theorem omegaHaarBalanceProjection_balanced {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x : OmegaHaarCompletion q hq) :
    OmegaHaarTrackedBoundary q hq (omegaHaarBalanceProjection hq x) := by
  induction x using Quotient.ind with
  | _ X =>
    apply (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
    exact ⟨omegaHaarBalanceMC hq X,rfl,fun n => omegaHaarBalancePot_balanced hq (X.seq n)⟩

theorem omegaHaarBalanceProjection_fixed {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) : omegaHaarBalanceProjection hq x = x := by
  obtain ⟨X,hX,hB⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  have he : cls (omegaHaarBalanceMC hq X) = cls X := by
    apply (cls_eq_iff _ _).mpr
    intro k
    refine ⟨TreeN.zero,fun n _ => ?_⟩
    let Q := omegaHaarWeightedForm q hq
    change Q.sq ((omegaHaarBalancePot (X.seq n)).sub (X.seq n)) ≤ _
    have he : FinPot.Eqv ((omegaHaarBalancePot (X.seq n)).sub (X.seq n)) ((X.seq n).sub (X.seq n)) := by
      intro w
      exact congrArg (fun a : QStar => a + -(X.seq n).fn w) (omegaHaarBalancePot_fixed (X.seq n) (hB n) w)
    rw [Q.sq_congr he,Q.sq_sub_self]
    exact epsq_nonneg k
  exact (congrArg (omegaHaarBalanceProjection hq) hX.symm).trans (he.trans hX)

theorem omegaHaarBalanceProjection_fixed_iff {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x : OmegaHaarCompletion q hq) :
    omegaHaarBalanceProjection hq x = x ↔ OmegaHaarTrackedBoundary q hq x := by
  constructor
  · intro h
    exact h ▸ omegaHaarBalanceProjection_balanced hq x
  · exact omegaHaarBalanceProjection_fixed hq x

theorem omegaHaarBalanceProjection_idempotent {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x : OmegaHaarCompletion q hq) :
    omegaHaarBalanceProjection hq (omegaHaarBalanceProjection hq x) = omegaHaarBalanceProjection hq x :=
  omegaHaarBalanceProjection_fixed hq _ (omegaHaarBalanceProjection_balanced hq x)

theorem omegaHaarBalanceProjection_range_iff {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x : OmegaHaarCompletion q hq) :
    OmegaHaarTrackedBoundary q hq x ↔ ∃ y : OmegaHaarCompletion q hq, omegaHaarBalanceProjection hq y = x := by
  constructor
  · intro h
    exact ⟨x,omegaHaarBalanceProjection_fixed hq x h⟩
  · intro h
    obtain ⟨y,hy⟩ := h
    exact hy ▸ omegaHaarBalanceProjection_balanced hq y

theorem omegaHaarBalanceProjection_distance_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (x y : OmegaHaarCompletion q hq) :
    cdist2 (omegaHaarBalanceProjection hq x) (omegaHaarBalanceProjection hq y) ≤ cdist2 x y := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      let Q := omegaHaarWeightedForm q hq
      change TreeR.mkR (MC.pairCSeq (MC.sub (omegaHaarBalanceMC hq X) (omegaHaarBalanceMC hq Y))
        (MC.sub (omegaHaarBalanceMC hq X) (omegaHaarBalanceMC hq Y))) ≤ TreeR.mkR (MC.pairCSeq (MC.sub X Y) (MC.sub X Y))
      apply Energy.mkR_le_mkR TreeN.zero
      intro n _
      change Q.sq ((omegaHaarBalancePot (X.seq n)).sub (omegaHaarBalancePot (Y.seq n))) ≤ Q.sq ((X.seq n).sub (Y.seq n))
      rw [Q.sq_congr (omegaHaarBalancePot_sub (X.seq n) (Y.seq n)).symm]
      exact omegaHaarBalancePot_sq_le hq ((X.seq n).sub (Y.seq n))

theorem omegaHaarBalanceProjection_converges {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (f : TreeN → OmegaHaarCompletion q hq) (x : OmegaHaarCompletion q hq) (h : CompConvergesTo f x) :
    CompConvergesTo (fun n => omegaHaarBalanceProjection hq (f n)) (omegaHaarBalanceProjection hq x) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  exact ⟨N,fun n hn => TreeR.le_trans (omegaHaarBalanceProjection_distance_le hq (f n) x) (hN n hn)⟩

theorem omegaHaarTrackedBoundary_closed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (f : TreeN → OmegaHaarCompletion q hq) (x : OmegaHaarCompletion q hq)
    (hf : ∀ n, OmegaHaarTrackedBoundary q hq (f n)) (h : CompConvergesTo f x) : OmegaHaarTrackedBoundary q hq x := by
  have hP := omegaHaarBalanceProjection_converges hq f x h
  have h' : CompConvergesTo f (omegaHaarBalanceProjection hq x) := by
    intro k
    obtain ⟨N,hN⟩ := hP k
    refine ⟨N,fun n hn => ?_⟩
    have he := hN n hn
    change cdist2 (omegaHaarBalanceProjection hq (f n)) (omegaHaarBalanceProjection hq x) ≤ _ at he
    rw [omegaHaarBalanceProjection_fixed hq (f n) (hf n)] at he
    exact he
  exact (omegaHaarBalanceProjection_fixed_iff hq x).mp (Energy.comp_limit_unique h' h)

theorem omegaHaarTrackedBoundary_of_approx {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq)
    (h : ∀ k, ∃ z : OmegaHaarCompletion q hq, OmegaHaarTrackedBoundary q hq z ∧
      cdist2 x z ≤ TreeR.ofQ (eps k * eps k)) : OmegaHaarTrackedBoundary q hq x := by
  apply (omegaHaarBalanceProjection_fixed_iff hq x).mp
  apply Energy.eq_of_cdist2_eq_zero
  apply Energy.cdist2_eq_zero_of_le
  intro k
  obtain ⟨z,hz,hclose⟩ := h (TreeN.succ k)
  have hp := omegaHaarBalanceProjection_distance_le hq x z
  rw [omegaHaarBalanceProjection_fixed hq z hz] at hp
  have hback : cdist2 z x ≤ TreeR.ofQ (eps (TreeN.succ k) * eps (TreeN.succ k)) := by
    rw [Energy.cdist2_comm z x]
    exact hclose
  exact Energy.cdist2_tri_eps (TreeR.le_trans hp hclose) hback

theorem omegaHaarTrackedBoundary_iff_finite_approx {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) : OmegaHaarTrackedBoundary q hq x ↔
      ∀ k, ∃ C : OmegaFiniteCylinderQuotient q, cdist2 x (omegaFiniteCylinderEmbed q hq C) ≤ TreeR.ofQ (eps k * eps k) := by
  constructor
  · exact fun hx k => omegaHaarTrackedBoundary_density q hq x hx k
  · intro h
    apply omegaHaarTrackedBoundary_of_approx hq x
    intro k
    obtain ⟨C,hC⟩ := h k
    exact ⟨omegaFiniteCylinderEmbed q hq C,omegaHaarTrackedBoundary_embed q hq C,hC⟩

theorem omegaHaarTrackedGraph_boundary {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (h : OmegaHaarTrackedOperatorGraph hq x y) :
    OmegaHaarTrackedBoundary q hq x ∧ OmegaHaarTrackedBoundary q hq y := by
  obtain ⟨X,Y,hX,hY,hBX,hBY,_⟩ := h
  exact ⟨(omegaHaarTrackedBoundary_iff_balanced q hq x).mpr ⟨X,hX,hBX⟩,
    (omegaHaarTrackedBoundary_iff_balanced q hq y).mpr ⟨Y,hY,hBY⟩⟩

theorem omegaHaarTrackedGraph_closed_ambient {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (f g : TreeN → OmegaHaarCompletion q hq)
    (x y : OmegaHaarCompletion q hq) (h : ∀ n, OmegaHaarTrackedOperatorGraph hq (f n) (g n))
    (hf : CompConvergesTo f x) (hg : CompConvergesTo g y) : OmegaHaarTrackedOperatorGraph hq x y := by
  apply omegaHaarTrackedGraph_closed_relative hq hp f g x y h hf hg
  · apply omegaHaarTrackedBoundary_closed hq f x _ hf
    intro n
    exact (omegaHaarTrackedGraph_boundary hq (f n) (g n) (h n)).1
  · apply omegaHaarTrackedBoundary_closed hq g y _ hg
    intro n
    exact (omegaHaarTrackedGraph_boundary hq (f n) (g n) (h n)).2

end Rootless
end LocalStar
