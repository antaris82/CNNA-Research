import D3IntegerGrid
import D3ProfileBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit CNNA.PaperELag
open CNNA.PaperEWaiting CNNA.PaperEWaiting.IntegerGrid CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.ActualIntervals
open CNNA.PaperEWaiting.ProfileBounds CNNA.PaperEWaiting.ContactCross
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperEWaiting.ActualCross
open CNNA.PaperECompletion CNNA.PaperEWaiting.FinitePause

namespace CNNA.PaperEWaiting.ConjugateFloor

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "T" => TreeN.PathLT
local notation "cn" => (natCast : TreeN → Q)
local notation "num" => (TreeR.natR : TreeN → F)
local notation "zq" => (TreeQ.ofZ : TreeZ → Q)
local notation "w" => r162SevenQ
local notation "child" => Child (r248Arity o)
local notation "two" => (𝟙+𝟙:F)
local notation "cap" => ((two+two)+𝟙:F)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def conj (a : Quad) : Quad := (a.1,-a.2)
def normQ (a : Quad) : Q := a.1*a.1 + -(a.2*a.2*w)

theorem norm_nonzero (a : Quad) (hp : 𝟘<eval a) : normQ a≠𝟘 := by
  intro h
  have e:=eval_conjugate a.1 a.2
  change eval a*eval (conj a)=ofQ (normQ a) at e
  rw [h,ofQ_zero] at e
  have e' := TreeR.eq_zero_of_mul_eq_zero_of_ne (TreeR.ne_of_apart (Or.inr hp)) e
  obtain ⟨ha,hb⟩:=eval_injective_zero _ _ e'
  have hb' : a.2=𝟘 := by
    have hh:=congrArg Neg.neg hb
    rwa [neg_neg,neg_zero] at hh
  change ofQ a.1+ofQ a.2*r162SqrtSevenReal>𝟘 at hp
  rw [ha,hb',ofQ_zero,zero_mul,zero_add] at hp
  exact TreeR.lt_irrefl _ hp

theorem norm_grid {D : TreeN} {a : Quad} (ha : Grid D a.1) (hb : Grid D a.2) :
    Grid (D*D) (normQ a) := by
  unfold normQ
  apply grid_add (grid_mul ha ha)
  apply grid_neg
  rw [r162SevenQ_eq_natCast,mul_comm (a.2*a.2)]
  exact grid_times_nat (grid_mul hb hb) _

private theorem one_le_nonneg_integer (z : TreeZ) (hz : z≠𝟘) (h : TreeZ.NonNeg z) :
    (𝟙:Q)≤zq z := by
  have he:=TreeZ.nonNeg_eq h
  have hp : z.pos≠o := by
    intro hz'
    rw [hz',TreeZ.ofN_zero] at he
    exact hz he
  rw [he,← TreeQ.natCast_eq_ofZ,← natCast_one]
  exact TOField.natCast_le (TreeN.succ_le_of_lt (TreeN.pos_of_ne_zero hp))

theorem integer_gap (z : TreeZ) (hz : z≠𝟘) : (𝟙:Q)≤zq z ∨ zq z≤ -𝟙 := by
  rcases TreeZ.nonNeg_or_neg_nonNeg z with h|h
  · exact Or.inl (one_le_nonneg_integer z hz h)
  · have hn : -z≠𝟘 := fun e => hz (by
      have t:=congrArg Neg.neg e
      rwa [neg_neg,neg_zero] at t)
    have t:=one_le_nonneg_integer (-z) hn h
    rw [TreeQ.ofZ_neg] at t
    exact Or.inr (by
      have q:=TOField.neg_le_neg t
      rwa [neg_neg] at q)

theorem norm_integer_floor {D : TreeN} {a : Quad} (ha : Grid D a.1) (hb : Grid D a.2)
    (hp : 𝟘<eval a) (hD : T o D) :
    (𝟙:F)≤(num D*num D)*(eval a*eval (conj a)) ∨
    (num D*num D)*(eval a*eval (conj a))≤ -𝟙 := by
  obtain ⟨z,hz⟩:=norm_grid ha hb
  have hne : z≠𝟘 := by
    intro h
    rw [h,TreeQ.ofZ_zero] at hz
    exact mul_ne_zero' (Ne.symm (TOField.ne_of_lt (natCast_pos (K:=Q) (TreeN.mul_pos hD hD)))) (norm_nonzero a hp) hz
  have h:=congrArg ofQ hz
  rw [ofQ_mul,natCast_mul,ofQ_mul] at h
  have e:=eval_conjugate a.1 a.2
  change eval a*eval (conj a)=ofQ (normQ a) at e
  rw [← e] at h
  change (num D*num D)*(eval a*eval (conj a))=ofQ (zq z) at h
  rw [h]
  rcases integer_gap z hne with x|x
  · left
    rw [← ofQ_one]
    exact ofQ_le_ofQ x
  · right
    rw [← ofQ_one,← ofQ_neg]
    exact ofQ_le_ofQ x

theorem positive_grid_floor {D : TreeN} {a : Quad} (ha : Grid D a.1) (hb : Grid D a.2)
    (hp : 𝟘<eval a) (hD : T o D) {B : F} (hc : Tiny (eval (conj a)) B) :
    (𝟙:F)≤B*(num D*num D)*eval a := by
  have hd : 𝟘<num D := by
    change 𝟘<ofQ (cn D)
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (natCast_pos hD)
  have hpos:=TreeR.mul_pos (TreeR.mul_pos hd hd) hp
  rcases norm_integer_floor ha hb hp hD with h|h
  · have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) hc.2
    rw [mul_assoc,mul_comm ((num D*num D)*eval a) B,← mul_assoc B] at z
    exact TreeR.le_trans h z
  · have h' := TreeR.neg_le_neg h
    rw [neg_neg,← mul_neg,← mul_neg] at h'
    have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) hc.negate.2
    rw [mul_assoc,mul_comm ((num D*num D)*eval a) B,← mul_assoc B] at z
    exact TreeR.le_trans h' z

theorem input_conj (j : child) (i e : Bool) (k : TreeN) :
    conj (input i e k)=input (!i) e k := by
  have h:=actual_profile j i e k
  have g:=actual_profile j (!i) e k
  dsimp only at h g
  rw [h,g]
  cases i
  · rfl
  · change (_, -(-(-coeff+coeff*C k+(halfQ*share e+ -quarterQ)*Y k))) =
      (_, -coeff+coeff*C k+(halfQ*share e+ -quarterQ)*Y k)
    rw [neg_neg]

private theorem profile_tiny (j : child) (i p e : Bool) (k : TreeN) :
    Tiny (profile i (parity p) (share e) (phaseX k) (phaseY k)) two := by
  have hs : (𝟘:Q)≤share e ∧ share e≤𝟙 := by
    cases e
    · exact ⟨TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _⟩
    · exact ⟨TOField.le_of_lt splitQ_pos.1,TOField.le_of_lt early_upper⟩
  obtain ⟨lo,hi⟩:=profile_range i p (share e) hs.1 hs.2 _ _ (phase_unit_actual j k)
  have h : (𝟙:F)≤two := TreeR.le_of_lt (above TreeR.zero_lt_one)
  exact ⟨TreeR.le_trans (TreeR.neg_le_neg h) (TreeR.le_of_lt lo),TreeR.le_of_lt hi⟩

theorem dose_difference (j : child) (i e : Bool) (k : TreeN) :
    Tiny (eval (input (!i) e k)+ -eval (input i e k)) (two+two) := by
  have h : ∀ p : Bool, ∀ n : TreeN,
      Tiny (eval (input (!i) e (block p n))+ -eval (input i e (block p n))) (two+two) := by
    intro p n
    rw [parity_contact j (!i) p e n,parity_contact j i p e n,neg_add,
      add_add_add_comm,add_neg_cancel,zero_add]
    exact (profile_tiny j (!i) p e (block p n)).minus (profile_tiny j i p e (block p n))
  rcases CNNA.PaperELag.parity k with ⟨n,hk|hk⟩
  · rw [hk]
    exact h false n
  · rw [hk]
    exact h true n

theorem actual_conj_bound (j : child) (i e : Bool) (k : TreeN) :
    Tiny (eval (conj (excessQ i e k))) cap := by
  unfold excessQ
  cases hs : starts i e k with
  | false =>
    rw [ite_eq_right (by decide : ¬ false=true)]
    have h0 : eval (conj (qconst (𝟘:Q)))=𝟘 := by
      change ofQ (𝟘:Q)+ofQ (-(𝟘:Q))*r162SqrtSevenReal=𝟘
      rw [neg_zero,ofQ_zero,zero_mul,zero_add]
    rw [h0]
    have h : 𝟘≤cap := TreeR.le_trans (TreeR.le_of_lt twice_pos) (TreeR.le_of_lt (above
      (x:=two) (TreeR.lt_trans twice_pos (above TreeR.zero_lt_one))))
    exact ⟨by have z:=TreeR.neg_le_neg h; rwa [neg_zero] at z,h⟩
  | true =>
    rw [ite_eq_left rfl]
    have h := ledger i e k
    have h0 : eval (conj (book i e k).2)=eval (input (!i) e k)+ -num (book i e k).1 := by
      rw [book_eq,← input_conj j i e k]
      unfold eval conj
      dsimp only
      rw [ofQ_add,ofQ_neg,add_right_comm]
      rfl
    have h1 : eval (conj (book i e k).2) =
        (eval (input (!i) e k)+ -eval (input i e k))+eval (book i e k).2 := by
      rw [h0,← h,neg_add,add_assoc (eval (input (!i) e k)),add_assoc,
        neg_add_cancel,add_zero]
      rfl
    have hr := contact_interior j i e k
    have hR : Tiny (eval (book i e k).2) 𝟙 :=
      ⟨TreeR.le_trans (by have hh:=TreeR.neg_le_neg (TreeR.le_of_lt  (TreeR.zero_lt_one (K:=Q))); rwa [neg_zero] at hh)
          (TreeR.le_of_lt hr.1),TreeR.le_of_lt hr.2⟩
    rw [h1]
    exact (dose_difference j i e k).plus hR

theorem actual_exponential_floor (j : child) :
    ∃ D : TreeN, T u D ∧ ∀ k v, ActualStart k v →
    (𝟙:F)≤cap*(num (denomPow D (s (k+k)))*num (denomPow D (s (k+k))))*v := by
  obtain ⟨D,hD,h⟩:=common_coeff_grid
  refine ⟨D,hD,?_⟩
  rintro k v ⟨i,e,hi,rfl⟩
  obtain ⟨ha,hb⟩:=actual_excess_grid j D h i e k
  exact positive_grid_floor ha hb ((excess_pos_iff j i e k).2 hi)
    (denomPow_pos (TreeN.lt_trans (TreeN.zero_lt_succ _) hD) _) (actual_conj_bound j i e k)

end CNNA.PaperEWaiting.ConjugateFloor
