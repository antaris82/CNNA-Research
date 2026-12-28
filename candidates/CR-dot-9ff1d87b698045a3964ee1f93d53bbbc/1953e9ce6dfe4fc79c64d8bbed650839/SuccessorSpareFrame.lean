import Phase3_0199.GenesisFoilAdjacentTransport
import Phase3_0175.GenesisExteriorOutlet
import Rootless_Global.G726HaarComplexSupport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SuccessorSpareFrame
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "M" => ffOutletRankReflection
local notation "U" => r163EdgeUnit
local notation "Chart" => ffFoilAdjacentChart
local notation "J" => ffFoilAdjacentJ

def base (p : N) (b : TreeN) (c : Child (r248Arity b)) := r249Eta p b [c]
def detail (p : N) (b : TreeN) (c : Child (r248Arity b)) := J p b c (base p b c)

theorem chart_form (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    Chart p b c x y = A p (S p x (base p b c)) (S p y (detail p b c)) := rfl

theorem chart_base (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    Chart p b c 𝟙 𝟘 = base p b c := by
  rw [chart_form,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem chart_detail (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    Chart p b c 𝟘 𝟙 = detail p b c := by
  rw [chart_form,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem frame (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    r170OrthonormalFrame p (base p b c) (detail p b c) := by
  rw [← chart_base,← chart_detail]
  refine ⟨?_,?_,?_⟩ <;> rw [ff_foil_adjacent_chart_pair] <;> simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add]

theorem outside (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
    (h : TreeN.PathLE (s (s (s b))) n) :
    B p (U p (p,n)) (base p b c) = 𝟘 ∧ B p (U p (p,n)) (detail p b c) = 𝟘 := by
  have ha := r185Anchor_omit_largeLabel p (r249Base p b) n (TreeN.le_trans (TreeN.le_succ _) h)
  have hd := r185Anchor_omit_largeLabel p (r249Deep p b (s b) [c]) n h
  constructor
  · unfold base
    rw [← r249_eta_fixed p b [c],← omegaHaarCompletion_reminimize_selfAdjoint,
      r185Omitted_unit_zero p _ _ ha,omegaHaarCompletion_pair_zero_left]
  · unfold detail ffFoilAdjacentJ
    exact r187Complex_omitted_coordinate p _ _ (ffFoilAdjacentNormalizer b) (base p b c) (p,n) ha hd

def liftChild (b : TreeN) (c : Child (r248Arity b)) : Child (r248Arity (s b)) :=
  ⟨c.idx,TreeN.lt_trans c.lt (TreeN.lt_succ_self _)⟩

def spareLabel (b : TreeN) := s (s (s (s b)))
def spareA (p : N) (b : TreeN) := U p (p,spareLabel b)
def spareB (p : N) (b : TreeN) := U p (p,s (spareLabel b))

theorem spare_frame (p : N) (b : TreeN) : r170OrthonormalFrame p (spareA p b) (spareB p b) := by
  refine ⟨r163EdgeUnit_pair_self p _,r163EdgeUnit_pair_self p _,r163EdgeUnit_pair_distinct p _ _ ?_⟩
  intro h
  have hh := congrArg Prod.snd h
  exact TreeN.ne_of_lt (TreeN.lt_succ_self (spareLabel b)) hh

def Cross (p : N) (u v w z : H p) : Prop :=
  B p w u = 𝟘 ∧ B p w v = 𝟘 ∧ B p z u = 𝟘 ∧ B p z v = 𝟘

theorem cross_old (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    Cross p (base p b c) (detail p b c) (spareA p b) (spareB p b) := by
  obtain ⟨h₁,h₂⟩ := outside p b c (spareLabel b) (TreeN.le_succ _)
  obtain ⟨h₃,h₄⟩ := outside p b c (s (spareLabel b)) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem cross_new (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    Cross p (spareA p b) (spareB p b) (base p (s b) (liftChild b c)) (detail p (s b) (liftChild b c)) := by
  obtain ⟨h₁,h₂⟩ := outside p (s b) (liftChild b c) (spareLabel b) (TreeN.le_refl _)
  obtain ⟨h₃,h₄⟩ := outside p (s b) (liftChild b c) (s (spareLabel b)) (TreeN.le_succ _)
  exact ⟨(omegaHaarCompletion_pair_comm _ _ _).trans h₁,(omegaHaarCompletion_pair_comm _ _ _).trans h₃,
    (omegaHaarCompletion_pair_comm _ _ _).trans h₂,(omegaHaarCompletion_pair_comm _ _ _).trans h₄⟩

def swap (p : N) (u v : H p) := M p 𝟙 (D p u v)

theorem swap_norm (p : N) (u v : H p) (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) (h : B p v u = 𝟘) :
    𝟙*B p (D p u v) (D p u v) = 𝟙+𝟙 :=
  ff_outlet_matched_reflection p 𝟙 u v (by rw [hu,one_mul]) (hv.trans hu.symm) h

theorem swap_send (p : N) (u v : H p) (hu : B p u u = 𝟙) (h : B p v u = 𝟘) :
    swap p u v u = v := ff_outlet_matched_swap p 𝟙 u v (by rw [hu,one_mul]) h

theorem swap_fixed (p : N) (u v x : H p) (hu : B p u x = 𝟘) (hv : B p v x = 𝟘) :
    swap p u v x = x := by
  apply ff_outlet_rank_pass
  rw [omegaHaarCompletion_pair_difference_left,hu,hv,neg_zero,add_zero]

def doubleSwap (p : N) (u v w z : H p) (x : H p) := swap p v z (swap p u w x)

theorem double_columns (p : N) (u v w z : H p) (h : r170OrthonormalFrame p u v)
    (g : r170OrthonormalFrame p w z) (hc : Cross p u v w z) :
    doubleSwap p u v w z u = w ∧ doubleSwap p u v w z v = z := by
  obtain ⟨hu,hv,huv⟩ := h
  obtain ⟨hw,hz,hwz⟩ := g
  obtain ⟨hwu,hwv,hzu,hzv⟩ := hc
  constructor
  · rw [doubleSwap,swap_send p u w hu hwu,swap_fixed p v z w
      ((omegaHaarCompletion_pair_comm p v w).trans hwv) hwz]
  · rw [doubleSwap,swap_fixed p u w v ((omegaHaarCompletion_pair_comm p u v).trans huv) hwv,
      swap_send p v z hv hzv]

theorem double_add (p : N) (u v w z x y : H p) :
    doubleSwap p u v w z (A p x y) = A p (doubleSwap p u v w z x) (doubleSwap p u v w z y) := by
  simp only [doubleSwap,swap,ff_outlet_rank_add]

theorem double_scale (p : N) (u v w z x : H p) (r : F) :
    doubleSwap p u v w z (S p r x) = S p r (doubleSwap p u v w z x) := by
  simp only [doubleSwap,swap,ff_outlet_rank_scale]

def viaSpare (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :=
  doubleSwap p (spareA p b) (spareB p b) (base p (s b) (liftChild b c)) (detail p (s b) (liftChild b c))
    (doubleSwap p (base p b c) (detail p b c) (spareA p b) (spareB p b) x)

theorem via_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    viaSpare p b c (Chart p b c x y) = ffFoilAdjacentTransport p b (s b) c (liftChild b c) (Chart p b c x y) := by
  have h := double_columns p _ _ _ _ (frame p b c) (spare_frame p b) (cross_old p b c)
  have g := double_columns p _ _ _ _ (spare_frame p b) (frame p (s b) (liftChild b c)) (cross_new p b c)
  rw [ff_foil_adjacent_transport_chart,chart_form,chart_form,viaSpare,double_add,double_scale,double_scale,h.1,h.2,
    double_add,double_scale,double_scale,g.1,g.2]

end LocalStar.Rootless.SuccessorSpareFrame
