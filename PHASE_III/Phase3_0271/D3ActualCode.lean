import Phase3_0271.D3Frequency
import Phase3_0271.D3Start
import Phase3_0271.H11Algebra
import Phase3_0271.D3LateHit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEWindow CNNA.DotActiveDetector CNNA.PaperERegeneration CNNA.PaperECompletion
open CNNA.PaperEWaiting CNNA.PaperELag CNNA.PaperEAlgorithm
open CNNA.PaperEActivation CNNA.PaperEService

namespace CNNA.PaperEWaiting.ActualCode

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "zz" => qconst (𝟘 : QStar)
local notation "uu" => qconst (𝟙 : QStar)

private theorem eval_zero : eval zz = 𝟘 := by rw [eval_const,ofQ_zero]
private theorem eval_one : eval uu = 𝟙 := by rw [eval_const,ofQ_one]

def stepAt (i early : Bool) (k : TreeN) : TreeN × Quad :=
    if early then Substep.first (feed i) k else Substep.second (feed i) k

def starts (i early : Bool) (k : TreeN) : Bool :=
    GateLedger.mark (stepAt i early k).1

def excessQ (i early : Bool) (k : TreeN) : Quad :=
    if starts i early k then (book i early k).2 else zz

def excess (i early : Bool) (k : TreeN) : F := eval (excessQ i early k)

theorem excess_pos_iff (j : Child (r248Arity o)) (i early : Bool) (k : TreeN) :
    𝟘 < excess i early k ↔ starts i early k = true := by
    unfold excess excessQ
    cases h : starts i early k
    · rw [ite_eq_right (by decide : ¬ false = true),eval_zero]
      exact ⟨fun h => False.elim (TreeR.lt_irrefl _ h),fun h => nomatch h⟩
    · rw [ite_eq_left (rfl : true = true)]
      exact ⟨fun _ => rfl,fun _ => (contact_interior j i early k).1⟩

theorem excess_bounds (j : Child (r248Arity o)) (i early : Bool) (k : TreeN) :
    𝟘 ≤ excess i early k ∧ excess i early k ≤ 𝟙 := by
    unfold excess excessQ
    cases h : starts i early k
    · rw [ite_eq_right (by decide : ¬ false = true),eval_zero]
      exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
    · rw [ite_eq_left (rfl : true = true)]
      exact ⟨TreeR.le_of_lt (contact_interior j i early k).1,
        TreeR.le_of_lt (contact_interior j i early k).2⟩

theorem late_rest (j : Child (r248Arity o)) (i : Bool) (k : TreeN) :
    (stepAt i false k).2 = (book i false k).2 := by
    cases i
    · change (refined weight k).2 = (run 𝟘 weight (s k)).2
      rw [(native_refinement j k).1]
      rfl
    · change (refined counterWeight k).2 = (run 𝟘 counterWeight (s k)).2
      rw [(native_refinement j k).2]
      rfl

theorem excess_at_start (j : Child (r248Arity o)) (i early : Bool) (k : TreeN)
    (h : starts i early k = true) : excessQ i early k = (stepAt i early k).2 := by
    unfold excessQ
    rw [ite_eq_left h]
    cases early
    · exact (late_rest j i k).symm
    · rfl

theorem initial_empty (j : Child (r248Arity o)) (i early : Bool) :
    starts i early o = false ∧ excessQ i early o = zz := by
    have he := (Substep.startup j).2.1
    have hl := (Substep.startup j).2.2.1
    have h : starts i early o = false := by
      cases i <;> cases early
      · rw [starts,stepAt,ite_eq_right (by decide : ¬ false = true),feed,ite_eq_right (by decide : ¬ false = true)]
        exact congrArg GateLedger.mark (TreeN.eq_zero_of_add_eq_zero_left hl)
      · rw [starts,stepAt,ite_eq_left (rfl : true = true),feed,ite_eq_right (by decide : ¬ false = true)]
        exact congrArg GateLedger.mark (TreeN.eq_zero_of_add_eq_zero_left he)
      · rw [starts,stepAt,ite_eq_right (by decide : ¬ false = true),feed,ite_eq_left (rfl : true = true)]
        exact congrArg GateLedger.mark (TreeN.eq_zero_of_add_eq_zero_right hl)
      · rw [starts,stepAt,ite_eq_left (rfl : true = true),feed,ite_eq_left (rfl : true = true)]
        exact congrArg GateLedger.mark (TreeN.eq_zero_of_add_eq_zero_right he)
    exact ⟨h,by unfold excessQ; rw [ite_eq_right (by rw [h]; decide)]⟩

private theorem eqZero (a : Quad) : eval a = 𝟘 ↔ a.1 = 𝟘 ∧ a.2 = 𝟘 := by
    constructor
    · exact eval_injective_zero a.1 a.2
    · rintro ⟨h,k⟩
      change ofQ a.1 + ofQ a.2 * r162SqrtSevenReal = 𝟘
      rw [h,k,ofQ_zero,zero_mul,zero_add]

def decidePos (a : Quad) : Decidable (𝟘 < eval a) := by
    letI := decideNonneg a
    letI : DecidableEq QStar := decEqK
    letI : Decidable (eval a = 𝟘) := decidable_of_iff _ (eqZero a).symm
    by_cases hn : 𝟘 ≤ eval a
    · by_cases hz : eval a = 𝟘
      · exact isFalse (by rw [hz]; exact TreeR.lt_irrefl _)
      · exact isTrue (eval_strict_pos a hn hz)
    · exact isFalse (fun h => hn (TreeR.le_of_lt h))

private theorem diff_pos (a b : Quad) :
    𝟘 < eval (qadd b (qneg a)) ↔ eval a < eval b := by
    rw [eval_add,eval_neg]
    constructor
    · intro h
      have t := TreeR.add_lt_add_right (eval a) h
      rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at t
    · intro h
      have t := TreeR.add_lt_add_right (-eval a) h
      rwa [add_neg_cancel] at t

def decideLt (a b : Quad) : Decidable (eval a < eval b) :=
    letI := decidePos (qadd b (qneg a))
    decidable_of_iff _ (diff_pos a b)

def complement (a : Quad) : Quad := qadd uu (qneg a)

theorem complement_eval (a : Quad) : eval (complement a) = 𝟙 + -eval a := by
    rw [complement,eval_add,eval_one,eval_neg]

def qRenew (K x : Quad) : Quad :=
    let a := complement (clip (product K x))
    complement (product (complement x) (product a a))

theorem renew_eval (K x : Quad) :
    eval (qRenew K x) =
      𝟙 + -((𝟙 + -eval x) * (reserve (eval K * eval x) * reserve (eval K * eval x))) := by
    unfold qRenew
    rw [complement_eval, product_eval, complement_eval, product_eval,
      complement_eval,clip_eval,product_eval,reserve]

def qOrbit (K G v : Quad) : TreeN → Quad
    | [] => CNNA.PaperEAlgorithm.fraction (product G v)
    | _::n => qRenew K (qOrbit K G v n)

variable (p : N) (g : FFLateralSite)

theorem orbit_eval (K G v : Quad) (m : TreeN) :
    eval (qOrbit K G v m) =
    lamp p g (orbit p g (eval K) (start_cell p g (eval G * eval v)) m) := by
    induction m with
    | nil =>
      rw [qOrbit,fraction_eval,product_eval,orbit,start_cell,lamp_fresh,one_mul,yield]
    | cons h m ih =>
      cases h
      have hv : Live p g (orbit p g (eval K) (start_cell p g (eval G * eval v)) m) :=
        live_orbit p g (eval K) (live_contact p g 𝟙 (eval G * eval v) (ready_live p g)) m
      rw [qOrbit, renew_eval,ih,← renew_gap p g (eval K) hv]
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
      rfl

def qFactor (K : Quad) := qadd uu (product (qconst (𝟙+𝟙)) K)

theorem factor_eval (K : Quad) : eval (qFactor K) = factor (eval K) := by
    rw [qFactor,eval_add,eval_one,product_eval,eval_const,ofQ_add,ofQ_one,factor]

def qPower (a : Quad) : TreeN → Quad
    | [] => uu
    | _::m => product a (qPower a m)

theorem power_eval (a : Quad) (m : TreeN) : eval (qPower a m) = amplifier (eval a) m := by
    induction m with
    | nil => rw [qPower,eval_one,amplifier]
    | cons h m ih => rw [qPower,product_eval,ih,amplifier]

def qBound (K : Quad) : TreeN → Quad
    | [] => qconst (𝟙+𝟙)
    | _::m => product (qFactor K) (qBound K m)

theorem bound_eval (K : Quad) (m : TreeN) : eval (qBound K m) = bound (eval K) m := by
    induction m with
    | nil => rw [qBound,eval_const,ofQ_add,ofQ_one,bound]
    | cons h m ih => rw [qBound,product_eval,ih,factor_eval,bound]

def code (P : Prop) [Decidable P] : F := if P then 𝟙 else 𝟘

theorem code_spec (P : Prop) [Decidable P] :
    (code P = 𝟘 ∧ ¬ P) ∨ (code P = 𝟙 ∧ P) := by
    by_cases h : P
    · exact Or.inr ⟨by rw [code,ite_eq_left h],h⟩
    · exact Or.inl ⟨by rw [code,ite_eq_right h],h⟩

theorem code_spec_iff (P Q : Prop) [Decidable P] (h : P ↔ Q) :
    (code P = 𝟘 ∧ ¬ Q) ∨ (code P = 𝟙 ∧ Q) := by
    rcases code_spec P with l|r
    · exact Or.inl ⟨l.1,fun t => l.2 (h.mpr t)⟩
    · exact Or.inr ⟨r.1,h.mp r.2⟩

def smallCode (K G : Quad) (i early : Bool) (m k : TreeN) : F :=
    let v := excessQ i early k
    let a := product (qBound K m) (product G v)
    letI := decidePos v
    letI := decideLt a uu
    code (𝟘 < eval v ∧ eval a < eval uu)

theorem small_codes (K G : Quad) (i early : Bool) (m : TreeN) :
    Codes (smallCode K G i early m) (smallStart (eval K) (eval G) (excess i early) m) := by
    intro k
    unfold smallCode
    letI := decidePos (excessQ i early k)
    letI := decideLt (product (qBound K m) (product G (excessQ i early k))) uu
    apply code_spec_iff
    unfold smallStart excess
    rw [product_eval,product_eval,bound_eval,eval_one]

def waitCode (K G : Quad) (i early : Bool) (m k : TreeN) : F :=
    let v := excessQ i early k
    let a := qOrbit K G v m
    letI := decidePos v
    letI := decideLt a uu
    code (𝟘 < eval v ∧ eval a < eval uu)

theorem wait_codes (K G : Quad) (i early : Bool) (m : TreeN) :
    Codes (waitCode K G i early m) (waiting p g (eval K) (eval G) (excess i early) m) := by
    intro k
    unfold waitCode
    letI := decidePos (excessQ i early k)
    letI := decideLt (qOrbit K G (excessQ i early k) m) uu
    apply code_spec_iff
    unfold waiting excess
    rw [orbit_eval p g,eval_one]

def largeCode (K : Quad) (i early : Bool) (m k : TreeN) : F :=
    let v := excessQ i early k
    let a := product (qadd K (qneg uu)) (product (qPower (qFactor K) m) v)
    letI := decidePos v
    letI := decideLt a (qFactor K)
    code (𝟘 < eval v ∧ eval a < eval (qFactor K))

theorem large_codes (K : Quad) (i early : Bool) (m : TreeN) :
    Codes (largeCode K i early m) (largeWindow (eval K) (excess i early) m) := by
    intro k
    unfold largeCode
    letI := decidePos (excessQ i early k)
    letI := decideLt (product (qadd K (qneg uu)) (product (qPower (qFactor K) m) (excessQ i early k))) (qFactor K)
    apply code_spec_iff
    unfold largeWindow excess
    rw [product_eval,product_eval,eval_add,eval_neg,eval_one,power_eval,factor_eval]

end CNNA.PaperEWaiting.ActualCode
