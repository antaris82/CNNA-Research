import SuccessorSpareFrame
import Phase3_0256.CR91d2748cMirrorEstimate
import Phase3_0256.CR91d2748cMirrorWord
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless CNNA.MarkCoupling
namespace LocalStar.Rootless.SuccessorMixApprox
open SuccessorSpareFrame

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => r73HaarSqDist
local notation "M" => ffOutletRankReflection

def Isom (p : N) (f : H p → H p) := ∀ x y, B p (f x) (f y) = B p x y

def Approx (p : N) (f : H p → H p) :=
  ∀ k, ∃ g, CNNA.MirrorWord.Word p g ∧ ∀ x, Q p (f x) (g x) ≤ tol k*E p x

theorem swap_isom (p : N) (u v : H p) (hu : B p u u = 𝟙) (hv : B p v v = 𝟙)
    (h : B p v u = 𝟘) : Isom p (swap p u v) :=
  fun x y => ff_outlet_rank_pair p 𝟙 _ x y (swap_norm p u v hu hv h)

theorem swap_approx (p : N) (u v : H p) (hu : B p u u = 𝟙) (hv : B p v v = 𝟙)
    (h : B p v u = 𝟘) : Approx p (swap p u v) := by
  intro k
  obtain ⟨w,a,hm,hn,he⟩ := CNNA.MirrorEstimate.approx p (D p u v) 𝟙 (swap_norm p u v hu hv h) k
  exact ⟨M p a w,.mirror hm hn,he⟩

theorem distance (p : N) (f : H p → H p) (hf : Isom p f) (x y : H p) :
    Q p (f x) (f y) = Q p x y := by
  rw [CNNA.MarkGap.sq,CNNA.MarkGap.sq,hf,hf,hf]

theorem energy (p : N) (f : H p → H p) (hf : Isom p f) (x : H p) : E p (f x) = E p x := by
  rw [← omegaHaarCompletion_pair_self, hf,omegaHaarCompletion_pair_self]

theorem compose_isom (p : N) (f g : H p → H p) (hf : Isom p f) (hg : Isom p g) :
    Isom p (fun x => g (f x)) := fun x y => (hg (f x) (f y)).trans (hf x y)

theorem compose_approx (p : N) (f g : H p → H p) (hf : Isom p f)
    (h : Approx p f) (j : Approx p g) : Approx p (fun x => g (f x)) := by
  intro k
  obtain ⟨u,hu,eu⟩ := h (s (s k))
  obtain ⟨v,hv,ev⟩ := j (s (s k))
  refine ⟨fun x => v (u x),.compose hu hv,fun x => ?_⟩
  apply two_errors _ _ _ (E p x) k (p3j_sqdist_triangle_bound p _ (v (f x)) _)
  · rw [← energy p f hf x]
    exact ev (f x)
  · rw [distance p v (CNNA.MirrorWord.pair p hv)]
    exact eu x

theorem double_isom (p : N) (u v w z : H p) (h : r170OrthonormalFrame p u v)
    (g : r170OrthonormalFrame p w z) (hc : Cross p u v w z) :
    Isom p (doubleSwap p u v w z) :=
  compose_isom p (swap p u w) (swap p v z) (swap_isom p u w h.1 g.1 hc.1)
    (swap_isom p v z h.2.1 g.2.1 hc.2.2.2)

theorem double_approx (p : N) (u v w z : H p) (h : r170OrthonormalFrame p u v)
    (g : r170OrthonormalFrame p w z) (hc : Cross p u v w z) :
    Approx p (doubleSwap p u v w z) :=
  compose_approx p (swap p u w) (swap p v z) (swap_isom p u w h.1 g.1 hc.1)
    (swap_approx p u w h.1 g.1 hc.1) (swap_approx p v z h.2.1 g.2.1 hc.2.2.2)

theorem via_approx (p : N) (b : TreeN) (c : Child (r248Arity b)) : Approx p (viaSpare p b c) :=
  compose_approx p (doubleSwap p (base p b c) (detail p b c) (spareA p b) (spareB p b))
    (doubleSwap p (spareA p b) (spareB p b) (base p (s b) (liftChild b c)) (detail p (s b) (liftChild b c)))
    (double_isom p _ _ _ _ (frame p b c) (spare_frame p b) (cross_old p b c))
    (double_approx p _ _ _ _ (frame p b c) (spare_frame p b) (cross_old p b c))
    (double_approx p _ _ _ _ (spare_frame p b) (frame p (s b) (liftChild b c)) (cross_new p b c))

theorem chart_approx (p : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    ∃ g, CNNA.MirrorWord.Word p g ∧ ∀ x y : F,
      Q p (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c x y))
        (g (ffFoilAdjacentChart p b c x y)) ≤ tol k*(x*x+y*y) := by
  obtain ⟨g,hg,he⟩ := via_approx p b c k
  refine ⟨g,hg,fun x y => ?_⟩
  have h := he (ffFoilAdjacentChart p b c x y)
  rw [via_chart,← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair] at h
  exact h

theorem finite_common_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    ∃ g, CNNA.MirrorWord.Word p g ∧ CNNA.NormBarrier.Common p g ∧
      ∀ x y : F, x*x+y*y ≤ 𝟙 →
      r86C_haarDist p (g (ffFoilAdjacentChart p b c x y))
        (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c x y)) ≤ tol k := by
  obtain ⟨g,hg,he⟩ := chart_approx p b c (k+k)
  refine ⟨g,hg,CNNA.MirrorWord.common p hg,fun x y h => ?_⟩
  have hh := TreeR.le_trans (he x y) (TreeR.mul_le_mul_of_nonneg_left (tol_nonneg _) h)
  rw [mul_one,tol,TOField.eps_add,TreeR.ofQ_mul,← p3g_sqdist_symm] at hh
  apply r67C_le_of_sq_le _ _ (TreeR.le_of_lt (TreeR.ofQ_lt_ofQ (TOField.eps_pos k)))
  change r85D_energyNorm p _ * r85D_energyNorm p _ ≤ tol k*tol k
  rw [r85D_energyNorm_square]
  exact hh

end LocalStar.Rootless.SuccessorMixApprox
