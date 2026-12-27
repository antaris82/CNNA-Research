import Phase3_0271.D3ThresholdPartition
import Phase3_0271.D3AngularWidth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAlgorithm CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag

namespace CNNA.PaperEWaiting.LampCutoff

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "u" => TreeN.one

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Lit (K G : Quad) (m : TreeN) (v : Quad) : Prop := eval (qOrbit K G v m)<𝟙

def test (K G : Quad) (m : TreeN) (v : Quad) : Decidable (Lit K G m v) := by
  have e : eval (qconst (𝟙:Q))=𝟙 := by rw [eval_const,ofQ_one]
  letI := decideLt (qOrbit K G v m) (qconst (𝟙:Q))
  exact decidable_of_iff (eval (qOrbit K G v m)<eval (qconst (𝟙:Q))) (by rw [e]; rfl)

variable (p : N) (g : FFLateralSite)

theorem lit_iff (K G : Quad) (m : TreeN) (v : Quad) : Lit K G m v ↔
    lamp p g (orbit p g (eval K) (start_cell p g (eval G*eval v)) m)<𝟙 := by rw [Lit,orbit_eval p g]

include p g
theorem lit_down (K G : Quad) (m : TreeN) (v w : Quad) (hk : 𝟘≤eval K) (hg : 𝟘≤eval G)
    (hv : 𝟘≤eval v) (h : eval v≤eval w) (hw : Lit K G m w) : Lit K G m v := by
  have t:=excess_order p g hk hg hv h m
  exact (lit_iff p g K G m v).2 (TreeR.lt_of_le_of_lt t ((lit_iff p g K G m w).1 hw))

theorem lit_zero (K G : Quad) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (m : TreeN) : Lit K G m (qconst 𝟘) := by
  apply (lit_iff p g K G m (qconst 𝟘)).2
  rw [eval_const,ofQ_zero]
  have h := (window p g hk hg (TreeR.le_refl 𝟘) (TreeR.le_of_lt TreeR.zero_lt_one) m).1
  apply h
  rw [mul_zero,mul_zero]
  exact TreeR.zero_lt_one

omit p g
theorem full_one (K G : Quad) (hg : 𝟙≤eval G) (m : TreeN) : eval (qOrbit K G (qconst 𝟙) m)=𝟙 := by
  induction m with
  | nil => rw [qOrbit,fraction_eval,product_eval,eval_const,ofQ_one,mul_one,yield_one hg]
  | cons i m ih =>
    cases i
    rw [qOrbit,renew_eval,ih,add_neg_cancel,zero_mul,neg_zero,add_zero]

theorem not_lit_one (K G : Quad) (hg : 𝟙≤eval G) (m : TreeN) : ¬ Lit K G m (qconst 𝟙) := by
  unfold Lit
  rw [full_one K G hg m]
  exact TreeR.lt_irrefl _

omit p g in
def mid (a b : Q) : Q := a+halfQ*(b+ -a)

omit p g in
theorem mid_bounds {a b : Q} (h : a≤b) : a≤mid a b ∧ mid a b≤b := by
  have hg := TOField.add_le_add_right (-a) h
  rw [add_neg_cancel] at hg
  have hp := TOField.mul_nonneg (TOField.le_of_lt ff_ew_half_facts.2.1) hg
  have hq := TOField.mul_le_mul_of_nonneg_right hg (TOField.le_of_lt ff_ew_half_facts.2.2)
  rw [one_mul] at hq
  have h1 := TOField.add_le_add_left a hp
  rw [add_zero] at h1
  have h2 := TOField.add_le_add_left a hq
  rw [add_left_comm a b,add_neg_cancel,add_zero] at h2
  exact ⟨h1,h2⟩

omit p g in
theorem mid_left (a b : Q) : mid a b+ -a=halfQ*(b+ -a) := by
  unfold mid
  rw [add_right_comm,add_neg_cancel,zero_add]

omit p g in
theorem mid_right (a b : Q) : b+ -(mid a b)=halfQ*(b+ -a) := by
  unfold mid
  rw [neg_add,← add_assoc]
  have h : (b+ -a) = halfQ*(b+ -a)+halfQ*(b+ -a) := by rw [← right_distrib,half_double,one_mul]
  calc
    b+ -a+ -(halfQ*(b+ -a)) = (halfQ*(b+ -a)+halfQ*(b+ -a))+ -(halfQ*(b+ -a)) := congrArg (fun z : Q => z+ -(halfQ*(b+ -a))) h
    _ = _ := by rw [add_assoc,add_neg_cancel,add_zero]

omit p g in
def split (K G : Quad) (m : TreeN) (ab : Q×Q) : Q×Q :=
  let d:=mid ab.1 ab.2
  letI := test K G m (qconst d)
  if Lit K G m (qconst d) then (d,ab.2) else (ab.1,d)

omit p g in
def brackets (K G : Quad) (m : TreeN) : TreeN→Q×Q
  | [] => (𝟘,𝟙)
  | _::n => split K G m (brackets K G m n)

omit p g in
def lo (K G : Quad) (m n : TreeN) : Q := (brackets K G m n).1
omit p g in
def hi (K G : Quad) (m n : TreeN) : Q := (brackets K G m n).2

omit p g in
theorem split_left (K G : Quad) (m : TreeN) (ab : Q×Q) (h : Lit K G m (qconst (mid ab.1 ab.2))) :
    split K G m ab=(mid ab.1 ab.2,ab.2) := by rw [split,ite_eq_left h]

omit p g in
theorem split_right (K G : Quad) (m : TreeN) (ab : Q×Q) (h : ¬Lit K G m (qconst (mid ab.1 ab.2))) :
    split K G m ab=(ab.1,mid ab.1 ab.2) := by rw [split,ite_eq_right h]

omit p g in
theorem eps_half (n : TreeN) : halfQ*eps n=eps (s n) := by
  rw [← eps_succ_add n,left_distrib,← right_distrib,half_double,one_mul]

include p g
theorem bracket_valid (K G : Quad) (m : TreeN) (hk : 𝟙<eval K) (hg : 𝟙≤eval G) (n : TreeN) :
    let a:=lo K G m n
    let b:=hi K G m n
    𝟘≤a ∧ a≤b ∧ b≤𝟙 ∧ Lit K G m (qconst a) ∧ ¬Lit K G m (qconst b) ∧ b+ -a=eps n := by
  induction n with
  | nil =>
    refine ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _,?_,not_lit_one K G hg m,?_⟩
    · exact lit_zero p g K G hk hg m
    · change (𝟙:Q)+ -𝟘=eps o
      rw [neg_zero,add_zero,eps_zero]
  | cons i n ih =>
    cases i
    let ab:=brackets K G m n
    let d:=mid ab.1 ab.2
    have hmid := mid_bounds ih.2.1
    have hw : ab.2+ -ab.1=eps n := ih.2.2.2.2.2
    letI := test K G m (qconst d)
    by_cases h : Lit K G m (qconst d)
    · have e : brackets K G m (s n)=(d,ab.2) := split_left K G m ab h
      change let a:=(brackets K G m (s n)).1; let b:=(brackets K G m (s n)).2; 𝟘≤a ∧ a≤b ∧ b≤𝟙 ∧ Lit K G m (qconst a) ∧ ¬Lit K G m (qconst b) ∧ b+ -a=eps (s n)
      rw [e]
      exact ⟨TOField.le_trans ih.1 hmid.1,hmid.2,ih.2.2.1,h,ih.2.2.2.2.1,by
        change ab.2+ -d=eps (s n)
        rw [mid_right,hw,eps_half]⟩
    · have e : brackets K G m (s n)=(ab.1,d) := split_right K G m ab h
      change let a:=(brackets K G m (s n)).1; let b:=(brackets K G m (s n)).2; 𝟘≤a ∧ a≤b ∧ b≤𝟙 ∧ Lit K G m (qconst a) ∧ ¬Lit K G m (qconst b) ∧ b+ -a=eps (s n)
      rw [e]
      exact ⟨ih.1,hmid.1,TOField.le_trans hmid.2 ih.2.2.1,ih.2.2.2.1,h,by
        change d+ -ab.1=eps (s n)
        rw [mid_left,hw,eps_half]⟩

end CNNA.PaperEWaiting.LampCutoff
