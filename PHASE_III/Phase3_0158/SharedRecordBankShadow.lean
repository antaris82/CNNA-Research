import Phase3_0145.ChannelStep
import Phase3_0158.SharedRecordBankScalarQ

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "ss" => TreeN.succ
local notation "n0" => TreeN.zero
local notation "n1" => TreeN.one
local notation "n2" => TreeN.two
local notation "n3" => TreeN.succ TreeN.two
local notation "n4" => TreeN.succ n3
local notation "e" => p3daBinaryMode
local macro "F" o:term:max w:term:max n:term:max x:term:max : term =>
    `(p3frontGlobal $o $o TreeN.two $x $n $w)
local macro "V" o:term:max w:term:max n:term:max x:term:max : term =>
    `(p3pfWord $o $o TreeN.two $n $w $x)
local macro "D" o:term:max w:term:max n:term:max : term =>
    `(p3frontGlobal $o $o TreeN.two (p3daBinaryMode $o $w) $n $w)
local macro "q" n:term:max : term => `((natCast $n : QStar))
local macro "C" a:term:max b:term:max : term =>
    `(TreeR.ofQ (bankRatQ $a $b))
local notation "of" => TreeR.ofQ

set_option maxHeartbeats 120000
set_option maxRecDepth 8000

private theorem ew (o : N) (w : W) (m : TreeN) (x : H o) :
    B o (e o w) (V o w (ss m) x) =
      B o (e o w) x + -(omegaRealTwo * B o (D o w (ss m)) x) := by
    have hm : B o (e o w) (F o w (ss m) x) = B o (D o w (ss m)) x :=
      (p3pf_symm o o n2 (ss m) w (e o w) x).symm
    rw [p3pf_word_step o o n2 m w x,p3pfFlip,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,hm]

private theorem fw_le (o : N) (w : W) (n m : TreeN) (h : TreeN.PathLE n (ss m)) (x : H o) :
    B o (D o w n) (V o w (ss m) x) =
      B o (D o w n) x + -(omegaRealTwo * B o (D o w (ss m)) x) := by
    have hF : F o w (ss m) (D o w n) = D o w (ss m) :=
      p3pf_nested_reverse o o n2 n (ss m) w (e o w) h
    have hm : B o (D o w n) (F o w (ss m) x) = B o (D o w (ss m)) x :=
      (p3pf_symm o o n2 (ss m) w (D o w n) x).symm.trans
        (congrArg (fun y => B o y x) hF)
    rw [p3pf_word_step o o n2 m w x,p3pfFlip,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,hm]

private theorem fw_ge (o : N) (w : W) (n m : TreeN) (h : TreeN.PathLE (ss m) n) (x : H o) :
    B o (D o w n) (V o w (ss m) x) =
      B o (D o w n) x + -(omegaRealTwo * B o (D o w n) x) := by
    have hF : F o w (ss m) (D o w n) = D o w n :=
      p3pf_nested o o n2 (ss m) n w (e o w) h
    have hm : B o (D o w n) (F o w (ss m) x) = B o (D o w n) x :=
      (p3pf_symm o o n2 (ss m) w (D o w n) x).symm.trans
        (congrArg (fun y => B o y x) hF)
    rw [p3pf_word_step o o n2 m w x,p3pfFlip,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_right,hm]

private theorem fe (o : N) (w : W) (n : TreeN) :
    B o (D o w (ss n)) (e o w) =
        omegaRealTwo * (p3frontDecay n * of (r248CEnergy n0 n2)) := by
    rw [omegaHaarCompletion_pair_comm o (D o w (ss n)) (e o w)]
    calc
        B o (e o w) (D o w (ss n)) =
            B o (P o (r249Base o n0) (e o w)) (D o w (ss n)) :=
          congrArg (fun x => B o x (D o w (ss n))) (p3da_binary_mode_fixed o w).symm
        _ = _ := by
          have hF : D o w (ss n) = p3frontSum o n2 (e o w) (ss n) w :=
            p3pp_front_same o n2 (ss n) w (e o w)
          rw [omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o n0) (e o w) (D o w (ss n)),
            hF,p3front_node_shadow o n2 (TreeN.zero_le n2) n w,
            omegaHaarCompletion_pair_scale_right,p3da_binary_mode_unit,mul_one]

private theorem two_of : omegaRealTwo = of (q n2) := by
    change (𝟙+𝟙 : TreeR QStar) = of (𝟙+𝟙 : QStar)
    rw [TreeR.ofQ_add,TreeR.ofQ_one]

private theorem two_brat : omegaRealTwo = of (bankRatQ ((TreeN.succ (TreeN.one))) ((TreeN.one))) := by
    rw [bankRat_two,TreeR.ofQ_add,TreeR.ofQ_one]
    rfl

private def qDecay : TreeN → QStar
    | [] => 𝟙
    | _::n => qDecay n * inv (r249P n0)

private theorem decay_of (n : TreeN) : p3frontDecay n = of (qDecay n) := by
    induction n with
    | nil => exact TreeR.ofQ_one.symm
    | cons a n ih =>
      rw [p3frontDecay,qDecay,ih,TreeR.ofQ_mul]

private theorem feq (o : N) (w : W) (n : TreeN) :
    B o (D o w (ss n)) (e o w) =
        of (q n2 * (qDecay n * r248CEnergy n0 n2)) := by
    rw [fe,two_of,decay_of,TreeR.ofQ_mul,TreeR.ofQ_mul]

private theorem f1 (o : N) (w : W) : B o (D o w n1) (e o w) = C n1 n3 := by
    change B o (D o w (ss n0)) (e o w) = _
    rw [feq o w n0]
    apply congrArg TreeR.ofQ
    have hq : r248CEnergy n0 n2 = inv (q ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) := p3front_quaternary_energy
    rw [hq]
    change q n2 * ((𝟙 : QStar) * inv (q ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) = _
    rw [one_mul]
    exact (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) rfl).symm

private theorem fnext (o : N) (w : W) (n : TreeN) :
    B o (D o w (ss (ss n))) (e o w) =
        B o (D o w (ss n)) (e o w) * of (inv (r249P n0)) := by
    rw [fe o w (ss n),fe o w n]
    let h := of (inv (r249P n0))
    let c := of (r248CEnergy n0 n2)
    let d := p3frontDecay n
    change omegaRealTwo * ((d*h)*c) = (omegaRealTwo*(d*c))*h
    rw [mul_assoc d h c,mul_comm h c,← mul_assoc d c h,← mul_assoc omegaRealTwo (d*c) h]

private theorem f2 (o : N) (w : W) : B o (D o w n2) (e o w) = C n1 (n3+n3) := by
    change B o (D o w (ss (ss n0))) (e o w) = _
    rw [fnext o w n0]
    change B o (D o w n1) (e o w) * of (inv (r249P n0)) = _
    rw [f1,← TreeR.ofQ_mul]
    apply congrArg TreeR.ofQ
    rw [← one_mul (inv (r249P n0))]
    exact bankQ_front2

private theorem f3 (o : N) (w : W) : B o (D o w n3) (e o w) = C n1 (n4+n4+n4) := by
    change B o (D o w (ss (ss n1))) (e o w) = _
    rw [fnext o w n1]
    change B o (D o w n2) (e o w) * of (inv (r249P n0)) = _
    rw [f2,← TreeR.ofQ_mul]
    apply congrArg TreeR.ofQ
    rw [← one_mul (inv (r249P n0))]
    exact bankQ_front3

private theorem f4_scaled (o : N) (w : W) :
    omegaRealTwo * B o (D o w n4) (e o w) = C n1 (n4+n4+n4) := by
    let x := B o (D o w n3) (e o w)
    let h := of (inv (r249P n0))
    have hh : omegaRealTwo * h = (𝟙 : TreeR QStar) := r165Two_half
    calc
      _ = omegaRealTwo * (x*h) := congrArg (fun y => omegaRealTwo*y) (fnext o w n2)
      _ = (omegaRealTwo*h)*x := by rw [mul_comm x h,← mul_assoc]
      _ = _ := by rw [hh,one_mul]; exact f3 o w

local notation "n6" => n3+n3
local notation "n8" => n4+n4
local notation "n12" => n4+n4+n4
local notation "n5" => ss n4
local notation "n11" => n4+n4+n3

private theorem scalar4e : (𝟙 : TreeR QStar) + -(C n1 n12) = C n11 n12 := by
    simp only [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    rw [← bankRat_one]
    exact bankQ_scalar4e

private theorem scalar4two : C n1 n6 + -(C n1 n12) = C n1 n12 := by
    simp only [← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact bankQ_scalar4two

private theorem scalar4three : C n1 n12 + -(C n1 n12) = 𝟘 := add_neg_cancel _

private theorem scalar4one : C n1 n3 + -(C n1 n12) = C n1 n4 := by
    simp only [← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact bankQ_scalar4one

private theorem scalar1e : (𝟙 : TreeR QStar) + -(omegaRealTwo*C n1 n3) = C n1 n3 := by
    simp only [two_brat,← TreeR.ofQ_one,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    rw [← bankRat_one]
    exact bankQ_scalar1e

private theorem twice_same (x : TreeR QStar) : x + -(omegaRealTwo*x) = -x := by
    unfold omegaRealTwo
    rw [right_distrib,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]

private theorem alpha (o : N) (w : W) :
    B o (e o w) (p3cvA o w (e o w)) = C n3 n4 := by
    change B o (e o w) (V o w n3 (V o w n2 (V o w n4 (e o w)))) = _
    rw [ew o w n2,ew o w n1,ew o w n3,fw_le o w n2 n3 (by decide),
        fw_ge o w n3 n1 (by decide)]
    simp only [fw_le o w n3 n3 (by decide),p3da_binary_mode_unit,f2,f3,f4_scaled,
        scalar4e,scalar4two,scalar4three,neg_zero,mul_zero,add_zero]
    simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact bankQ_alpha

private theorem beta (o : N) (w : W) :
    B o (e o w) (p3cvB o w (e o w)) = C n1 n2 := by
    change B o (e o w) (V o w n3 (V o w (ss n1) (V o w (ss n0) (e o w)))) = _
    rw [ew o w n2,ew o w n1,ew o w n0,fw_ge o w n2 n0 (by decide),
        fw_ge o w n3 n1 (by decide)]
    have hu : B o (D o w (ss n0)) (e o w) = C n1 n3 := f1 o w
    simp only [twice_same,fw_ge o w n3 n0 (by decide),p3da_binary_mode_unit,hu,f2,f3,scalar1e]
    have hs : C n1 n3 + -(omegaRealTwo * -C n1 n6) = C n2 n3 := by
      rw [mul_neg,neg_neg]
      simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_add]
      apply congrArg TreeR.ofQ
      exact bankQ_betaPrep
    rw [hs,neg_neg]
    simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact bankQ_beta

private theorem gamma (o : N) (w : W) :
    B o (p3cvB o w (e o w)) (p3cvA o w (e o w)) = C n5 n12 := by
    change B o (V o w n3 (V o w n2 (V o w n1 (e o w))))
      (V o w n3 (V o w n2 (V o w n4 (e o w)))) = _
    rw [p3pf_word_pair o o n2 n3 w,p3pf_word_pair o o n2 n2 w,p3pf_word_symm o o n2 n1 w]
    change B o (e o w) (V o w (ss n0) (V o w n4 (e o w))) = _
    rw [ew o w n0,ew o w n3,fw_le o w (ss n0) n3 (by decide)]
    have hu : B o (D o w (ss n0)) (e o w) = C n1 n3 := f1 o w
    simp only [hu,f4_scaled,p3da_binary_mode_unit,scalar4e,scalar4one]
    simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    exact bankQ_gamma

theorem ff_bank_converter_self_shadow (o : N) (w : W) :
    B o (e o w) (p3cvT o w (e o w)) = 𝟘 := by
    let a := p3cvA o w (e o w)
    let b := p3cvB o w (e o w)
    rw [p3cv_word_identified]
    change B o (e o w) (p3cvLine o b (p3cvLine o a (e o w))) = _
    rw [p3cv_line_pair,p3cv_line_pair o a (e o w) b,p3cv_line_pair o a (e o w) (e o w)]
    rw [omegaHaarCompletion_pair_comm o a (e o w),omegaHaarCompletion_pair_comm o b (e o w)]
    unfold a b
    rw [alpha,beta,gamma,p3da_binary_mode_unit]
    have h₁ : ((omegaRealTwo*C n3 n4)*C n5 n12) + -C n1 n2 = C n1 n8 := by
      simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
      apply congrArg TreeR.ofQ
      exact bankQ_innerB
    have h₂ : ((omegaRealTwo*C n3 n4)*C n3 n4) + -(𝟙 : TreeR QStar) = C n1 n8 := by
      simp only [two_brat,← TreeR.ofQ_one,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
      apply congrArg TreeR.ofQ
      rw [← bankRat_one]
      exact bankQ_innerE
    rw [h₁,h₂]
    simp only [two_brat,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_zero]
    apply congrArg TreeR.ofQ
    rw [← bankRat_zero]
    exact bankQ_endpoint

theorem ff_bank_converter_binary_dark (o : N) (w : W) :
    P o (r249Base o n0) (p3cvT o w (e o w)) = Z o := by
    let x := p3cvT o w (e o w)
    obtain ⟨k,hk⟩ := p3cs_packet_shadow o n2 w x (p3pp_emission_packet o w)
    have h : B o (e o w) x = k := by
      calc
        _ = B o (P o (r249Base o n0) (e o w)) x :=
          congrArg (fun t => B o t x) (p3da_binary_mode_fixed o w).symm
        _ = _ := by
          rw [omegaHaarCompletion_reminimize_selfAdjoint,hk,omegaHaarCompletion_pair_scale_right,
            p3da_binary_mode_unit,mul_one]
    rw [show P o (r249Base o n0) (p3cvT o w (e o w)) = S o k (e o w) from hk,
      ← h,show B o (e o w) x = 𝟘 from ff_bank_converter_self_shadow o w,
      omegaHaarCompletion_scale_zero]

theorem ff_bank_converter_coefficients (o : N) (w : W) :
    B o (e o w) (p3cvA o w (e o w)) = C n3 n4 ∧
    B o (e o w) (p3cvB o w (e o w)) = C n1 n2 ∧
    B o (p3cvB o w (e o w)) (p3cvA o w (e o w)) = C n5 n12 :=
    ⟨alpha o w,beta o w,gamma o w⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_bank_converter_self_shadow
#print axioms LocalStar.Rootless.ff_bank_converter_binary_dark


#print axioms LocalStar.Rootless.ff_bank_converter_coefficients
