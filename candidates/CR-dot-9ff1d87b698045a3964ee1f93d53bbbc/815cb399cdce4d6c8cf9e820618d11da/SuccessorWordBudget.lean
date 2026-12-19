import SuccessorEdgeGeometry
import ConsolidatedR84.SqrtTotal

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SuccessorWordBudget
open SuccessorEdgeGeometry SuccessorSupport

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "C" => r164EdgeCoord
local notation "R" => omegaHaarCompletion_reflection
local notation "en" => omegaHaarCompletion_energy
local notation "u" => r163EdgeUnit
local notation "s" => TreeN.succ
local notation "four" => (omegaRealTwo*omegaRealTwo)

def Band (a x : F) : Prop := -a ≤ x ∧ x ≤ a

theorem band_neg {a x : F} (h : Band a x) : Band a (-x) := by
  refine ⟨TreeR.neg_le_neg h.2,?_⟩
  have hh := TreeR.neg_le_neg h.1
  rwa [neg_neg] at hh

theorem band_add {a b x y : F} (h : Band a x) (g : Band b y) : Band (a+b) (x+y) := by
  refine ⟨?_,TreeR.add_le_add h.2 g.2⟩
  rw [neg_add]
  exact TreeR.add_le_add h.1 g.1

theorem band_widen {a b x : F} (h : Band a x) (g : a ≤ b) : Band b x :=
  ⟨TreeR.le_trans (TreeR.neg_le_neg g) h.1,TreeR.le_trans h.2 g⟩

private theorem abs_upper {a x : F} (ha : 𝟘 ≤ a) (hx : x*x ≤ a*a) : x ≤ a := by
  apply TreeR.le_of_not_lt
  intro h
  have e := TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_of_lt h)
  have f := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_of_le_of_lt ha h) h
  rw [mul_comm a x] at e
  exact TreeR.not_lt_of_le hx (TreeR.lt_of_le_of_lt e f)

theorem band_of_square {a x : F} (ha : 𝟘 ≤ a) (hx : x*x ≤ a*a) : Band a x := by
  have hh : (-x)*(-x) ≤ a*a := by rw [neg_mul_neg]; exact hx
  exact ⟨by simpa only [neg_neg] using TreeR.neg_le_neg (abs_upper ha hh),abs_upper ha hx⟩

theorem band_square {a x : F} (h : Band a x) : x*x ≤ a*a := by
  have h₁ := TreeR.add_le_add_left a h.1
  have h₂ := TreeR.add_le_add_right (-x) h.2
  rw [add_neg_cancel] at h₁ h₂
  have h₃ := TreeR.mul_le_mul_of_nonneg_left h₁ h₂
  simp only [mul_zero] at h₃
  change TreeR.RNonneg (a*a + -(x*x))
  have he : a*a + -(x*x) = (a+x)*(a+ -x) := by
    rw [left_distrib,right_distrib,right_distrib,mul_neg, mul_neg,mul_comm x a,
      add_assoc (a*a),← add_assoc (a*x),add_neg_cancel,zero_add]
  rw [he]
  exact (TreeR.nonneg_iff _).1 h₃

def invMinimum (e : E) : QStar := inv (natCast (s e.2))

def priceSquare (e : E) : F := four*(ofQ (invMinimum e)+ofQ (invMinimum e))

def price (e : E) : F := r84C_sqrtR (priceSquare e)

theorem price_nonneg (e : E) : 𝟘 ≤ price e := r84C_sqrtR_nonneg _

private theorem nonneg_mul {x y : F} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
  have h := TreeR.mul_le_mul_of_nonneg_left hx hy
  rwa [mul_zero] at h

theorem price_square (e : E) : price e*price e = priceSquare e := by
  apply r84C_sqrtR_square
  have hq : (𝟘 : QStar) ≤ invMinimum e :=
    TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _)))
  have hr : (𝟘 : F) ≤ ofQ (invMinimum e) := by rw [← ofQ_zero]; exact ofQ_le_ofQ hq
  have hh := TreeR.add_le_add hr hr
  rw [zero_add] at hh
  exact nonneg_mul (nonneg_mul omegaRealTwo_nonneg omegaRealTwo_nonneg) hh

theorem sharp_step_formula (p : N) (e : E) (a : OmegaHaarAnchorIndex) (x : H p) :
    C p (R p a x) e + -C p x e = -(omegaRealTwo*B p x (Q p a (u p e))) := by
  change B p (R p a x) (u p e) + -B p x (u p e) = _
  rw [omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_reflection_right]
  change omegaRealTwo * B p x (P p a (u p e)) + -B p x (u p e) + -B p x (u p e) =
     -(omegaRealTwo * B p x (omegaHaarCompletion_difference p (u p e) (P p a (u p e))))
  rw [omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg,neg_add,neg_neg,
    omegaRealTwo_mul_eq_add (B p x (u p e)),neg_add,add_assoc
      (omegaRealTwo * B p x (P p a (u p e))),add_comm
      (-(B p x (u p e)) + -(B p x (u p e)))]

theorem member_increment_band (p : N) (e : E) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : en p x = 𝟙) (n : TreeN)
    (h : InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    Band (price e) (C p (R p a x) e + -C p x e) := by
  apply band_of_square (price_nonneg e)
  rw [sharp_step_formula, neg_mul_neg, mul_mul_mul_comm, price_square]
  apply TreeR.mul_le_mul_of_nonneg_left (nonneg_mul omegaRealTwo_nonneg omegaRealTwo_nonneg)
  have hc := r61C_haarPair_cauchySchwarz p x (Q p a (u p e))
  rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hx,one_mul] at hc
  apply TreeR.le_trans hc
  apply TreeR.le_trans (projection_rest_bound p a e n h)
  have h₁ := (anchor_of_edge_membership a e n h).1
  have h₂ : (natCast (s e.2) : QStar) ≤ r249P a.b :=
    TOField.natCast_le (TreeN.succ_le_of_lt h₁)
  have hq := TOField.inv_le_inv (TOField.natCast_pos (TreeN.zero_lt_succ e.2)) h₂
  exact TreeR.add_le_add (ofQ_le_ofQ hq) (ofQ_le_ofQ hq)

theorem admitted_or_omitted_band (p : N) (e : E) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : en p x = 𝟙) (t : F) (hb : Band t (C p x e)) :
    Band (t+price e) (C p (R p a x) e) := by
  have h₁ (n : TreeN)
      (hm : InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
      Band (t+price e) (C p (R p a x) e) := by
    have hh := band_add hb (member_increment_band p e a x hx n hm)
    rw [add_comm (C p x e),add_assoc,neg_add_cancel,add_zero] at hh
    exact hh
  have h₂ (ho : Omits e a) : Band (t+price e) (C p (R p a x) e) := by
    rw [omitted_reflect p e a ho x]
    have ht := TreeR.add_le_add_left t (price_nonneg e)
    rw [add_zero] at ht
    exact band_widen (band_neg hb) ht
  constructor
  · apply TreeR.le_of_not_lt
    intro hl
    have ho : Omits e a := fun n hn => TreeR.not_lt_of_le (h₁ n hn).1 hl
    exact TreeR.not_lt_of_le (h₂ ho).1 hl
  · apply TreeR.le_of_not_lt
    intro hl
    have ho : Omits e a := fun n hn => TreeR.not_lt_of_le (h₁ n hn).2 hl
    exact TreeR.not_lt_of_le (h₂ ho).2 hl

def wideCount (e : E) : List OmegaHaarAnchorIndex → TreeN
  | [] => TreeN.zero
  | a::w => if TreeN.PathLE (r248Arity a.b) e.2 then wideCount e w else s (wideCount e w)

def budget (e : E) (w : List OmegaHaarAnchorIndex) : F :=
    ofQ (natCast (wideCount e w))*price e

theorem word_budget (p : N) (e : E) (w : List OmegaHaarAnchorIndex)
    (x : H p) (h : en p x = 𝟙) (t : F) (hb : Band t (C p x e)) :
    Band (t+budget e w) (C p (p3psWord p w x) e) := by
  induction w generalizing x t with
  | nil =>
    change Band (t+ofQ 𝟘*price e) (C p x e)
    rw [ofQ_zero,zero_mul,add_zero]
    exact hb
  | cons a xs ih =>
    change Band (t+budget e (a::xs)) (C p (p3psWord p xs (R p a x)) e)
    have hR : en p (R p a x) = 𝟙 := (omegaHaarCompletion_reflection_energy p a x).trans h
    by_cases hold : TreeN.PathLE (r248Arity a.b) e.2
    · have hB : Band t (C p (R p a x) e) := by
        rw [omitted_reflect p e a (omits_of_label e a hold) x]
        exact band_neg hb
      unfold budget
      rw [wideCount,ite_eq_left hold]
      exact ih (R p a x) hR t hB
    · have hB := admitted_or_omitted_band p e a x h t hb
      unfold budget
      rw [wideCount,ite_eq_right hold]
      change Band (t+ofQ (𝟙+natCast (wideCount e xs))*price e)
        (C p (p3psWord p xs (R p a x)) e)
      rw [ofQ_add,ofQ_one,right_distrib,one_mul,← add_assoc]
      exact ih (R p a x) hR (t+price e) hB

end LocalStar.Rootless.SuccessorWordBudget
