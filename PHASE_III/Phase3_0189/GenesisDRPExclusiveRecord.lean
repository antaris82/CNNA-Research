import Phase3_0187.GenesisDRPSourceCalibration

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local notation "o" => TreeN.zero
local notation "drpN4" => (TreeN.succ (TreeN.succ TreeN.two))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "En" => omegaHaarCompletion_energy

def FFDRPExactlyOne (p q : Prop) : Prop := (p ∧ ¬ q) ∨ (q ∧ ¬ p)

theorem ff_drp_linear_records_both (p : N) (T : H p → H p) (L R : OmegaHaarAnchorIndex)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (u v : H p)
    (hu : P p L (T u) ≠ Z p ∧ P p R (T u) = Z p)
    (hv : P p L (T v) = Z p ∧ P p R (T v) ≠ Z p) :
    P p L (T (A p u v)) = P p L (T u) ∧
      P p R (T (A p u v)) = P p R (T v) ∧
      ¬ FFDRPExactlyOne (P p L (T (A p u v)) ≠ Z p) (P p R (T (A p u v)) ≠ Z p) := by
    have hl : P p L (T (A p u v)) = P p L (T u) := by
        rw [hadd,omegaHaarCompletion_reminimize_add,hv.1,omegaHaarCompletion_add_zero]
    have hr : P p R (T (A p u v)) = P p R (T v) := by
        rw [hadd,omegaHaarCompletion_reminimize_add,hu.2,omegaHaarCompletion_zero_add]
    refine ⟨hl,hr,?_⟩
    rw [hl,hr]
    intro h
    cases h with
    | inl h => exact h.2 hv.2
    | inr h => exact h.2 hu.1

def ffDRPRecordGain (g : FFLateralSite) (f : TreeN) : F :=
    let c := ffRecordSelfAmplitude g f
    c*c*omegaRealTwo + (c*c*c)*(c*c*c)*omegaRealTwo

def ffDRPRecordE (p : N) (g : FFLateralSite) (f : TreeN)
    (a b : F) (n : TreeN) (lane : Bool) : F :=
    En p (P p (ffDRPRegisterCut g lane)
      (ffDRPProtectedRounds p g f (ffDRPSourceOnly p g f a b) (drpN4+n)))

theorem ff_drp_calibrated_source_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) :
    En p (ffDRPSourceOnly p g f a b) = ffDRPRecordGain g f*(a*a) + ffDRPRecordGain g f*(b*b) := by
    have he := (ff_drp_source_effect_complete p g h f hf a b o).symm
    change En p (ffDRPSourceOnly p g f a b) = ffDRPRecordE p g f a b o false + ffDRPRecordE p g f a b o true at he
    rw [he]
    obtain ⟨hl,hr⟩ := ff_drp_source_calibrated_register_energy p g h f hf a b o
    unfold ffDRPRecordE
    rw [hl,hr]
    rfl

private theorem drp_record_values (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b : F) (n : TreeN) :
    ffDRPRecordE p g f a b n false = ffDRPRecordGain g f*(a*a) ∧
      ffDRPRecordE p g f a b n true = ffDRPRecordGain g f*(b*b) :=
    ff_drp_source_calibrated_register_energy p g h f hf a b n

theorem ff_drp_calibrated_both_permanent (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (hg : ffDRPRecordGain g f ≠ 𝟘)
    (a b : F) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) (n : TreeN) :
    let l := ffDRPRecordE p g f a b n false
    let r := ffDRPRecordE p g f a b n true
    let e := En p (ffDRPSourceOnly p g f a b)
    l ≠ 𝟘 ∧ r ≠ 𝟘 ∧ l ≠ e ∧ r ≠ e ∧ ¬ FFDRPExactlyOne (l ≠ 𝟘) (r ≠ 𝟘) := by
    dsimp only
    obtain ⟨hl,hr⟩ := drp_record_values p g h f hf a b n
    rw [hl,hr,ff_drp_calibrated_source_energy p g h f hf a b]
    have h₀ := TreeR.mul_ne_zero' hg (TreeR.mul_ne_zero' ha ha)
    have h₁ := TreeR.mul_ne_zero' hg (TreeR.mul_ne_zero' hb hb)
    refine ⟨h₀,h₁,?_,?_,?_⟩
    · intro he
      apply h₁
      apply add_left_cancel (a := ffDRPRecordGain g f*(a*a))
      rw [add_zero,← he]
    · intro he
      apply h₀
      apply add_right_cancel (c := ffDRPRecordGain g f*(b*b))
      rw [zero_add,← he]
    · intro hh
      cases hh with
      | inl hy => exact hy.2 h₁
      | inr hy => exact hy.2 h₀

theorem ff_drp_calibrated_balanced_common_rule (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a : F) (n : TreeN) (C : F → Prop) :
    ¬ FFDRPExactlyOne (C (ffDRPRecordE p g f a a n false)) (C (ffDRPRecordE p g f a a n true)) := by
    obtain ⟨hl,hr⟩ := drp_record_values p g h f hf a a n
    rw [hl,hr]
    intro hh
    cases hh with
    | inl h => exact h.2 h.1
    | inr h => exact h.2 h.1

theorem ff_drp_calibrated_no_equivariant_selection (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a : F) (n : TreeN) (choose : F → F → Bool) :
    let l := ffDRPRecordE p g f a a n false
    let r := ffDRPRecordE p g f a a n true
    choose l r ≠ !(choose r l) := by
    dsimp only
    obtain ⟨hl,hr⟩ := drp_record_values p g h f hf a a n
    rw [hl,hr]
    cases choose (ffDRPRecordGain g f*(a*a)) (ffDRPRecordGain g f*(a*a)) <;> decide

private def qn (n : TreeN) : QStar := natCast n
private def twoQ : QStar := qn TreeN.two
private def fiveQ : QStar := qn (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
def ffDRPRecodingTwo : F := TreeR.ofQ twoQ
def ffDRPRecodingFive : F := TreeR.ofQ fiveQ

local notation "c2" => ffDRPRecodingTwo
local notation "c5" => ffDRPRecodingFive

private theorem no_scalar_collapse (k : F) (hk : k ≠ 𝟘) {x y : F}
    (hs : x+y = c2*k) (hx : x = 𝟘 ∨ x = c5*k) (hy : y = 𝟘 ∨ y = c5*k) : False := by
    have distinct (a b : QStar) (hn : a + -b ≠ 𝟘) (he : TreeR.ofQ a*k = TreeR.ofQ b*k) : False := by
        apply TreeR.mul_ne_zero' (fun hz => hn (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))) hk
        rw [TreeR.ofQ_add,TreeR.ofQ_neg,right_distrib,neg_mul,he,add_neg_cancel]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx,hy] at hs
    · apply distinct (𝟘 : QStar) twoQ _ (by rw [TreeR.ofQ_zero,zero_mul]; rw [zero_add] at hs; exact hs)
      intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) he
    · apply distinct fiveQ twoQ _ (by rw [zero_add] at hs; exact hs)
      intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) he
    · apply distinct fiveQ twoQ _ (by rw [add_zero] at hs; exact hs)
      intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) he
    · apply distinct (fiveQ+fiveQ) twoQ _ (by rw [TreeR.ofQ_add,right_distrib]; exact hs)
      intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) he

theorem ff_drp_no_quadratic_deterministic_recoding (k : F) (hk : k ≠ 𝟘)
    (E : F → F → F)
    (cal₀ : E 𝟙 𝟘 = k) (cal₁ : E 𝟘 c2 = 𝟘)
    (para : E 𝟙 c2 + E 𝟙 (-c2) = c2*E 𝟙 𝟘 + c2*E 𝟘 c2) :
    ¬ ((E 𝟙 c2 = 𝟘 ∨ E 𝟙 c2 = c5*k) ∧ (E 𝟙 (-c2) = 𝟘 ∨ E 𝟙 (-c2) = c5*k)) := by
    rw [cal₀,cal₁,mul_zero,add_zero] at para
    intro hs
    exact no_scalar_collapse k hk para hs.1 hs.2

private def ternC : QStar :=
    twoQ * eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)) + -𝟙

private def ternGain : QStar :=
    ternC*ternC*twoQ + (ternC*ternC*ternC)*(ternC*ternC*ternC)*twoQ

theorem ff_drp_binary_ternary_gain (g : FFLateralSite) (h : g.arity = o) :
    ffDRPRecordGain g TreeN.one = TreeR.ofQ ternGain := by
    have htwo : omegaRealTwo = TreeR.ofQ twoQ := by
        unfold omegaRealTwo
        rw [← TreeR.ofQ_one,← TreeR.ofQ_add]
        apply congrArg TreeR.ofQ
        exact of_decide_eq_true (inst := decEqK _ _) (by decide)
    have hc : ffRecordSelfAmplitude g TreeN.one = TreeR.ofQ ternC := by
        unfold ffRecordSelfAmplitude ffRecordAngle ternC
        rw [h]
        change omegaRealTwo * TreeR.ofQ (r248CEnergy o (TreeN.succ o)) + -𝟙 = _
        rw [r248C_energy_binary o,r244C_lambda_q3,htwo,← TreeR.ofQ_one,
            ← TreeR.ofQ_neg,← TreeR.ofQ_mul,← TreeR.ofQ_add]
    unfold ffDRPRecordGain ternGain
    rw [hc,htwo]
    simp only [← TreeR.ofQ_add,← TreeR.ofQ_mul]

theorem ff_drp_binary_ternary_gain_nonzero (g : FFLateralSite) (h : g.arity = o) :
    ffDRPRecordGain g TreeN.one ≠ 𝟘 := by
    rw [ff_drp_binary_ternary_gain g h,← TreeR.ofQ_zero]
    intro he
    apply (ne_zero_of_pos (K := QStar) (x := ternGain) ?_) (TreeR.ofQ_injective he)
    have hc : ternC ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)
    have ht : (𝟘 : QStar) < twoQ := by
        intro hz
        exact (of_decide_eq_false (inst := decLE twoQ 𝟘) (by decide +kernel)) hz
    unfold ternGain
    have hh := TOField.add_lt_add_of_lt_of_le (TOField.mul_pos (mul_self_pos hc) ht)
        (TOField.mul_nonneg (mul_self_nonneg (ternC*ternC*ternC)) (le_of_lt ht))
    rw [add_zero] at hh
    exact hh

private def threeQ : QStar := qn (TreeN.succ TreeN.two)
private def fourQ : QStar := qn (TreeN.succ (TreeN.succ TreeN.two))
def ffDRPExclusiveA : F := TreeR.ofQ (threeQ * inv fiveQ)
def ffDRPExclusiveB : F := TreeR.ofQ (fourQ * inv fiveQ)

private theorem drp_exclusive_coeff (k : F) :
    k*(ffDRPExclusiveA*ffDRPExclusiveA) + k*(ffDRPExclusiveB*ffDRPExclusiveB) = k := by
    rw [← left_distrib]
    have h : ffDRPExclusiveA*ffDRPExclusiveA + ffDRPExclusiveB*ffDRPExclusiveB = 𝟙 := by
        unfold ffDRPExclusiveA ffDRPExclusiveB
        rw [← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add,← TreeR.ofQ_one]
        apply congrArg TreeR.ofQ
        rw [mul_mul_mul_comm threeQ (inv fiveQ) threeQ (inv fiveQ),
            mul_mul_mul_comm fourQ (inv fiveQ) fourQ (inv fiveQ),← right_distrib]
        have hh : threeQ*threeQ + fourQ*fourQ = fiveQ*fiveQ :=
            of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
        rw [hh,← mul_mul_mul_comm fiveQ (inv fiveQ) fiveQ (inv fiveQ),
            mul_inv_self (of_decide_eq_false (inst := decEqK fiveQ 𝟘) (by decide +kernel)),one_mul]
    rw [h,mul_one]

private theorem drp_exclusive_coeff_ne :
    ffDRPExclusiveA ≠ 𝟘 ∧ ffDRPExclusiveB ≠ 𝟘 := by
    unfold ffDRPExclusiveA ffDRPExclusiveB
    rw [← TreeR.ofQ_zero]
    constructor
    · intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)
    · intro he
      exact (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)) (TreeR.ofQ_injective he)

theorem ff_drp_same_source_energy_two_records (p : N) (g : FFLateralSite) (h : g.arity = o)
    (n : TreeN) :
    let f := TreeN.one
    let a := ffDRPExclusiveA
    let b := ffDRPExclusiveB
    let E := En p (ffDRPSourceOnly p g f 𝟙 𝟘)
    En p (ffDRPSourceOnly p g f a b) = E ∧
      ffDRPRecordE p g f 𝟙 𝟘 n false = E ∧
      ffDRPRecordE p g f 𝟙 𝟘 n true = 𝟘 ∧
      ffDRPRecordE p g f a b n false ≠ 𝟘 ∧
      ffDRPRecordE p g f a b n true ≠ 𝟘 ∧
      ffDRPRecordE p g f a b n false ≠ E ∧
      ffDRPRecordE p g f a b n true ≠ E := by
    dsimp only
    let f := TreeN.one
    have hf : TreeN.PathLE g.arity f := h.symm ▸ TreeN.zero_le f
    have he : En p (ffDRPSourceOnly p g f 𝟙 𝟘) = ffDRPRecordGain g f := by
        rw [ff_drp_calibrated_source_energy p g h f hf,mul_one,mul_one,mul_zero,mul_zero,add_zero]
    have hs : En p (ffDRPSourceOnly p g f ffDRPExclusiveA ffDRPExclusiveB) = ffDRPRecordGain g f :=
        (ff_drp_calibrated_source_energy p g h f hf _ _).trans (drp_exclusive_coeff _)
    change _ = En p (ffDRPSourceOnly p g f 𝟙 𝟘) ∧ _
    rw [he]
    obtain ⟨hl,hr⟩ := drp_record_values p g h f hf 𝟙 𝟘 n
    rw [hl,hr,mul_one,mul_one,mul_zero,mul_zero]
    obtain ⟨h₀,h₁,h₂,h₃,_⟩ := ff_drp_calibrated_both_permanent p g h f hf
        (ff_drp_binary_ternary_gain_nonzero g h) _ _ drp_exclusive_coeff_ne.1 drp_exclusive_coeff_ne.2 n
    rw [hs] at h₂ h₃
    exact ⟨hs,rfl,rfl,h₀,h₁,h₂,h₃⟩

theorem ff_drp_actual_source_no_quadratic_recoding (p : N) (g : FFLateralSite) (h : g.arity = o)
    (E : F → F → F)
    (cal₀ : E 𝟙 𝟘 = En p (ffDRPSourceOnly p g TreeN.one 𝟙 𝟘))
    (cal₁ : E 𝟘 c2 = 𝟘)
    (para : E 𝟙 c2 + E 𝟙 (-c2) = c2*E 𝟙 𝟘 + c2*E 𝟘 c2) :
    ¬ ((E 𝟙 c2 = 𝟘 ∨ E 𝟙 c2 = En p (ffDRPSourceOnly p g TreeN.one 𝟙 c2)) ∧
       (E 𝟙 (-c2) = 𝟘 ∨ E 𝟙 (-c2) = En p (ffDRPSourceOnly p g TreeN.one 𝟙 (-c2)))) := by
    let f := TreeN.one
    let k := ffDRPRecordGain g f
    have hf : TreeN.PathLE g.arity f := h.symm ▸ TreeN.zero_le f
    have hc : (𝟙 : F) + c2*c2 = c5 := by
        unfold ffDRPRecodingTwo ffDRPRecodingFive
        rw [← TreeR.ofQ_one,← TreeR.ofQ_mul,← TreeR.ofQ_add]
        exact congrArg TreeR.ofQ (of_decide_eq_true (inst := decEqK _ _) (by decide +kernel))
    have h₀ : En p (ffDRPSourceOnly p g f 𝟙 𝟘) = k := by
        rw [ff_drp_calibrated_source_energy p g h f hf,mul_one,mul_one,mul_zero,mul_zero,add_zero]
    have h₁ : En p (ffDRPSourceOnly p g f 𝟙 c2) = c5*k := by
        rw [ff_drp_calibrated_source_energy p g h f hf,mul_one,← left_distrib,hc,mul_comm]
    have h₂ : En p (ffDRPSourceOnly p g f 𝟙 (-c2)) = c5*k := by
        rw [ff_drp_calibrated_source_energy p g h f hf,mul_one,neg_mul_neg,← left_distrib,hc,mul_comm]
    change ¬ ((E 𝟙 c2 = 𝟘 ∨ E 𝟙 c2 = En p (ffDRPSourceOnly p g f 𝟙 c2)) ∧
       (E 𝟙 (-c2) = 𝟘 ∨ E 𝟙 (-c2) = En p (ffDRPSourceOnly p g f 𝟙 (-c2))))
    rw [h₁,h₂]
    exact ff_drp_no_quadratic_deterministic_recoding k (ff_drp_binary_ternary_gain_nonzero g h)
        E (cal₀.trans h₀) cal₁ para

theorem ff_drp_binary_label_must_flip (m : TreeN) (label : TreeN → Bool)
    (he : label o ≠ label m) :
    ∃ j, TreeN.PathLT j m ∧ label j ≠ label (TreeN.succ j) := by
    induction m with
    | nil => exact (he rfl).elim
    | cons hd m ih =>
        cases hd
        change label o ≠ label (TreeN.succ m) at he
        by_cases h : label m = label (TreeN.succ m)
        · obtain ⟨j,hj,hf⟩ := ih (fun h₀ => he (h₀.trans h))
          exact ⟨j,TreeN.lt_of_lt_of_le hj (TreeN.le_of_lt (TreeN.lt_succ_self m)),hf⟩
        · exact ⟨m,TreeN.lt_succ_self m,h⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_linear_records_both
#print axioms LocalStar.Rootless.ff_drp_calibrated_source_energy
#print axioms LocalStar.Rootless.ff_drp_calibrated_both_permanent
#print axioms LocalStar.Rootless.ff_drp_calibrated_balanced_common_rule
#print axioms LocalStar.Rootless.ff_drp_calibrated_no_equivariant_selection
#print axioms LocalStar.Rootless.ff_drp_no_quadratic_deterministic_recoding

#print axioms LocalStar.Rootless.ff_drp_binary_ternary_gain
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_gain_nonzero
#print axioms LocalStar.Rootless.ff_drp_same_source_energy_two_records

#print axioms LocalStar.Rootless.ff_drp_binary_label_must_flip

#print axioms LocalStar.Rootless.ff_drp_actual_source_no_quadratic_recoding
