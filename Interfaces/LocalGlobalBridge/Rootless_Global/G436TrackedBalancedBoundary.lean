import Rootless_Global.G435BalancedHaarImage
import Rootless_Global.G427TrackedTraceKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarTrackedBoundary_iff_balanced (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) : OmegaHaarTrackedBoundary q hq x ↔
      ∃ X : MC (omegaHaarWeightedForm q hq), cls X = x ∧ ∀ n, OmegaHaarFiniteBalanced (X.seq n) := by
  constructor
  · intro h
    obtain ⟨X,hX,C,hC⟩ := h
    refine ⟨X,hX,fun n => ?_⟩
    exact omegaHaarFiniteBalanced_congr (hC n).symm
      (omegaHaarWordPot_balanced (omegaLevelHaarAnalyze q hq (C n).depth (C n).data))
  · intro h
    obtain ⟨X,hX,hB⟩ := h
    refine ⟨X,hX,fun n => omegaHaarRecoverCylinder (X.seq n) (hB n),fun n => ?_⟩
    exact (omegaHaarRecoverCylinder_exact hq (X.seq n) (hB n)).symm

theorem omegaHaarTrackedBoundary_embed (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaFiniteCylinderQuotient q) : OmegaHaarTrackedBoundary q hq (omegaFiniteCylinderEmbed q hq C) := by
  induction C using Quot.inductionOn with
  | _ C =>
    apply (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
    exact ⟨MC.const _ (omegaCylinderCodePot hq C),rfl,fun _ =>
      omegaHaarWordPot_balanced (omegaLevelHaarAnalyze q hq C.depth C.data)⟩

theorem omegaHaarTrackedBoundary_zero (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    OmegaHaarTrackedBoundary q hq (Comp.zero _) :=
  (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
    ⟨MC.const _ FinPot.zero,rfl,fun _ => omegaHaarFiniteBalanced_zero q⟩

theorem omegaHaarTrackedBoundary_add (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (hx : OmegaHaarTrackedBoundary q hq x)
    (hy : OmegaHaarTrackedBoundary q hq y) : OmegaHaarTrackedBoundary q hq (Comp.add x y) := by
  obtain ⟨X,hX,hBX⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  obtain ⟨Y,hY,hBY⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq y).mp hy
  apply (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
  refine ⟨MC.add X Y,?_,fun n => omegaHaarFiniteBalanced_add (X.seq n) (Y.seq n) (hBX n) (hBY n)⟩
  rw [← Comp.add_cls,hX,hY]

theorem omegaHaarTrackedBoundary_density (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (x : OmegaHaarCompletion q hq) (hx : OmegaHaarTrackedBoundary q hq x) (k : TreeN) :
    ∃ C : OmegaFiniteCylinderQuotient q,
      cdist2 x (omegaFiniteCylinderEmbed q hq C) ≤ TreeR.ofQ (eps k * eps k) := by
  obtain ⟨X,hX,hB⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  let n := X.mod k
  let C := omegaHaarRecoverCylinder (X.seq n) (hB n)
  refine ⟨Quot.mk _ C,?_⟩
  have he : omegaFiniteCylinderEmbed q hq (Quot.mk _ C) = Energy.embed (omegaHaarWeightedForm q hq) (X.seq n) :=
    (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaHaarRecoverCylinder_exact hq (X.seq n) (hB n))
  rw [he,← hX]
  exact Energy.density X k n (TreeN.le_refl _)

theorem omegaHaarBalancedTower_limit (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (T : Tower (omegaHaarWeightedForm q hq)) (h : ∀ i n, OmegaHaarFiniteBalanced ((T.r i).seq n)) :
    OmegaHaarTrackedBoundary q hq T.limit := by
  apply (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
  refine ⟨T.limitMC,rfl,fun n => ?_⟩
  change OmegaHaarFiniteBalanced ((T.r (T.I n)).seq ((T.r (T.I n)).mod n))
  exact h _ _

theorem omegaHaarBalancedTower_complete (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (T : Tower (omegaHaarWeightedForm q hq)) (h : ∀ i n, OmegaHaarFiniteBalanced ((T.r i).seq n)) :
    ∃ L : OmegaHaarCompletion q hq, OmegaHaarTrackedBoundary q hq L ∧
      ∀ k i, TreeN.PathLE (T.ν (TreeN.succ (TreeN.succ (TreeN.succ k)))) i →
        cdist2 (cls (T.r i)) L ≤ TreeR.ofQ (eps k * eps k) :=
  ⟨T.limit,omegaHaarBalancedTower_limit q hq T h,fun k i hi => T.converges k i hi⟩

theorem omegaPotentialCylinderTrace_budget_independent (b axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M N : QStar) (hM : omegaEnergyBound axis U M) (hN : omegaEnergyBound axis U N)
    (h0 : 𝟘 ≤ M) (h1 : 𝟘 ≤ N) (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b axis root U M hM h0 hp = omegaPotentialCylinderTrace b axis root U N hN h1 hp := by
  change cls (omegaPotentialCylinderTraceMC b axis root U M hM h0 hp) =
    cls (omegaPotentialCylinderTraceMC b axis root U N hN h1 hp)
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  let q := TreeN.succ (TreeN.succ b)
  let Q := omegaHaarWeightedForm q (natCast_pos (TreeN.zero_lt_succ _))
  let p := omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaPotentialCylinderCode q n axis root U)
  change Q.sq (p.sub p) ≤ eps k * eps k
  rw [Q.sq_sub_self]
  exact mul_self_nonneg _

end Rootless
end LocalStar
