import NativeRankCompiler
import SuccessorSpareFrame

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeSuccessorCompiler
open PrimitiveStrongClosure SuccessorSpareFrame SComplex
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Cut" => OmegaHaarAnchorIndex
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "d" => r86C_haarDist
local notation "run" => PrimitiveConjugateMark.run
local notation "cap" => MarkerModulus.precision
local notation "Chart" => ffFoilAdjacentChart
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem swap_primitive (p : N) (u v : H p) (hu : B p u u=𝟙) (hv : B p v v=𝟙)
    (h : B p v u=𝟘) : Approx p (swap p u v) :=
    NativeRankCompiler.arbitrary p (D p u v) 𝟙 (swap_norm p u v hu hv h)

theorem double_primitive (p : N) (u v w z : H p) (h : r170OrthonormalFrame p u v)
    (g : r170OrthonormalFrame p w z) (hc : Cross p u v w z) :
    Approx p (doubleSwap p u v w z) :=
    compose p (swap p u w) (swap p v z)
      (swap_primitive p u w h.1 g.1 hc.1) (swap_primitive p v z h.2.1 g.2.1 hc.2.2.2)

theorem via_primitive (p : N) (b : TreeN) (c : Child (r248Arity b)) : Approx p (viaSpare p b c) :=
    compose p (doubleSwap p (base p b c) (detail p b c) (spareA p b) (spareB p b))
      (doubleSwap p (spareA p b) (spareB p b) (base p (s b) (liftChild b c)) (detail p (s b) (liftChild b c)))
      (double_primitive p _ _ _ _ (frame p b c) (spare_frame p b) (cross_old p b c))
      (double_primitive p _ _ _ _ (spare_frame p b) (frame p (s b) (liftChild b c)) (cross_new p b c))

theorem via_pair (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : H p) :
    B p (viaSpare p b c x) (viaSpare p b c y)=B p x y := by
    have single (u v : H p) (hu : B p u u=𝟙) (hv : B p v v=𝟙) (h : B p v u=𝟘) (x y : H p) :
        B p (swap p u v x) (swap p u v y)=B p x y :=
      ff_outlet_rank_pair p 𝟙 (D p u v) x y (swap_norm p u v hu hv h)
    have hh := frame p b c
    have hg := frame p (s b) (liftChild b c)
    have hs := spare_frame p b
    have hc := cross_old p b c
    have hd := cross_new p b c
    unfold viaSpare doubleSwap
    rw [single _ _ hs.2.1 hg.2.1 hd.2.2.2,single _ _ hs.1 hg.1 hd.1,
      single _ _ hh.2.1 hs.2.1 hc.2.2.2,single _ _ hh.1 hs.1 hc.1]

theorem disk_abs (x y : F) (h : x*x+y*y ≤ 𝟙) : absR x ≤ 𝟙 ∧ absR y ≤ 𝟙 := by
    have h1 := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg y)
    rw [add_zero] at h1
    have h2 := TreeR.add_le_add_right (y*y) (omegaReal_square_nonneg x)
    rw [zero_add] at h2
    constructor
    · apply RationalTargetLift.square_order _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [r85D_absR_square,mul_one]
      exact TreeR.le_trans h1 h
    · apply RationalTargetLift.square_order _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
      rw [r85D_absR_square,mul_one]
      exact TreeR.le_trans h2 h

theorem successor (p : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    ∃ w : List Cut, ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (run p w (Chart p b c x y))
        (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (Chart p b c x y)) ≤ cap k := by
    obtain ⟨w,hw⟩ := via_primitive p b c [base p b c,detail p b c] (s k)
    have hbase := hw _ (Or.inl rfl)
    have hdetail := hw _ (Or.inr (Or.inl rfl))
    refine ⟨w,fun x y h => ?_⟩
    obtain ⟨hx,hy⟩ := disk_abs x y h
    rw [← via_chart,chart_form,EdgeLift.maps_add p _ (via_pair p b c),
      EdgeLift.maps_scale p _ (via_pair p b c),EdgeLift.maps_scale p _ (via_pair p b c)]
    unfold PrimitiveConjugateMark.run
    rw [r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale]
    apply TreeR.le_trans (FiniteMarkerPackets.sum_dist p _ _ _ _)
    rw [FiniteMarkerPackets.scale_dist,FiniteMarkerPackets.scale_dist,← FiniteMarker.cap_double k]
    have hn : (𝟘 : F) ≤ cap (s k) := ofQ_le_ofQ (eps_nonneg _)
    have h1 := TreeR.mul_le_mul_of_nonneg_left (absR_nonneg x) hbase
    have h2 := TreeR.mul_le_mul_of_nonneg_left (absR_nonneg y) hdetail
    have h3 := TreeR.mul_le_mul_of_nonneg_left hn hx
    have h4 := TreeR.mul_le_mul_of_nonneg_left hn hy
    rw [mul_comm (cap (s k)) (absR x),mul_one] at h3
    rw [mul_comm (cap (s k)) (absR y),mul_one] at h4
    exact TreeR.add_le_add (TreeR.le_trans h1 h3) (TreeR.le_trans h2 h4)

theorem step (p : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    ∃ w : List Cut, ∀ x y : F, x*x+y*y ≤ 𝟙 →
      d p (run p w (Chart p b c x y)) (Chart p (s b) (liftChild b c) x y) ≤ cap k := by
    obtain ⟨w,hw⟩ := successor p b c k
    refine ⟨w,fun x y h => ?_⟩
    have hh := hw x y h
    rw [ff_foil_adjacent_transport_chart] at hh
    exact hh

end LocalStar.Rootless.NativeSuccessorCompiler
