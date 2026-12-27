import Phase3_0271.TrackingScalar
import Phase3_0271.ActiveTape
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperFNativeBinary
namespace CNNA.PaperEAlgorithm
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "S" => r162SqrtSevenReal

def product (a b : Quad) : Quad :=
    (a.1*b.1 + (a.2*b.2)*r162SevenQ, a.1*b.2+a.2*b.1)

theorem product_eval (a b : Quad) : eval (product a b) = eval a * eval b := by
    change ofQ (a.1*b.1 + (a.2*b.2)*r162SevenQ) + ofQ (a.1*b.2+a.2*b.1)*S =
        (ofQ a.1 + ofQ a.2*S)*(ofQ b.1+ofQ b.2*S)
    rw [ofQ_add,ofQ_add,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_mul,← r162SqrtSevenReal_square]
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let D := PE.var (s (s (s o)))
    let R := PE.var (s (s (s (s o))))
    exact polyCheck_sound (lookup [ofQ a.1,ofQ a.2,ofQ b.1,ofQ b.2,S])
        (show polyCheck ((A*C+(B*D)*(R*R)) + (A*D+B*C)*R) ((A+B*R)*(C+D*R)) = true
            from by decide +kernel)

def clip (a : Quad) : Quad :=
    letI := decideNonneg a
    letI := decideGEOne a
    if 𝟘 ≤ eval a then (if 𝟙 ≤ eval a then qconst 𝟙 else a) else qconst 𝟘

theorem clip_eval (a : Quad) : eval (clip a) = response (eval a) := by
    letI := decideNonneg a
    letI := decideGEOne a
    unfold clip
    by_cases hz : 𝟘 ≤ eval a
    · rw [ite_eq_left hz]
      by_cases ho : 𝟙 ≤ eval a
      · rw [ite_eq_left ho,eval_const,ofQ_one,response_one ho]
      · have ht := TreeR.le_of_not_lt (fun he => ho (TreeR.le_of_lt he))
        rw [ite_eq_right ho]
        exact (r84C_clampR_fixed 𝟙 TOField.zero_le_one (eval a) hz ht).symm
    · have ht := TreeR.le_of_not_lt (fun he => hz (TreeR.le_of_lt he))
      rw [ite_eq_right hz,eval_const,ofQ_zero,response_zero ht]

def fraction (a : Quad) : Quad :=
    let b := clip a
    product b (qadd (qconst (𝟙+𝟙)) (qneg b))

theorem fraction_eval (a : Quad) : eval (fraction a) = yield (eval a) := by
    rw [fraction,product_eval,eval_add,eval_const,ofQ_add,ofQ_one,eval_neg,clip_eval,yield]

theorem strict_low (a : Quad) (hu : eval a ≤ 𝟙) (h : ¬𝟙 ≤ eval a) : eval a < 𝟙 := by
    let b := qadd (qconst 𝟙) (qneg a)
    have he : eval b = 𝟙 + -eval a := by rw [eval_add,eval_const,ofQ_one,eval_neg]
    have hn : eval b ≠ 𝟘 := by
        intro hz
        rw [he] at hz
        have e := congrArg (fun x : F => x + eval a) hz
        rw [add_assoc,neg_add_cancel,add_zero,zero_add] at e
        exact h (by rw [e]; exact TreeR.le_refl _)
    have hp := TreeR.add_le_add_right (-eval a) hu
    rw [add_neg_cancel,← he] at hp
    have hh := TreeR.add_lt_add_right (eval a) (eval_strict_pos b hp hn)
    rwa [he,zero_add,add_assoc,neg_add_cancel,add_zero] at hh

end CNNA.PaperEAlgorithm
