import Phase3_0186.GenesisDRPHomometric
import TreeAnalysis.DyadicPrecision
-- CL-70 (claim d44ba8a321ad4735ba38270c9b0709ca): accepted candidate PulseHomometry.lean, body verbatim.
open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "R" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "i1" => TreeN.one

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def cl70QSign : Bool → QStar
  | true => 𝟙
  | false => -𝟙

def cl70Signed (w : List Bool) : List R := w.map (fun b => ofQ (cl70QSign b))

def cl70x9 : List Bool := [true,false,false,false,true,true,false,true,true]

def cl70y9 : List Bool := [true,false,false,true,false,false,false,true,true]

def cl70x12 : List Bool := [true,false,false,false,true,true,true,false,true,true,false,true]

def cl70y12 : List Bool := [true,false,false,true,true,false,false,false,false,true,false,true]

theorem cl70_nine_not_sign_or_reversal :
    cl70y9 ≠ cl70x9 ∧ cl70y9 ≠ cl70x9.map Bool.not ∧
    cl70y9 ≠ cl70x9.reverse ∧ cl70y9 ≠ cl70x9.reverse.map Bool.not := by decide +kernel

theorem cl70_twelve_not_cyclic_up_to_sign_or_reversal :
    ¬ cl70y12 <:+: (cl70x12 ++ cl70x12) ∧
    ¬ cl70y12 <:+: ((cl70x12 ++ cl70x12).map Bool.not) ∧
    ¬ cl70y12 <:+: (cl70x12.reverse ++ cl70x12.reverse) ∧
    ¬ cl70y12 <:+: ((cl70x12.reverse ++ cl70x12.reverse).map Bool.not) := by decide +kernel

theorem cl70_twelve_no_cyclic_split (a b : List Bool)
    (hx : cl70x12 = a ++ b) : cl70y12 ≠ b ++ a := by
  intro hy
  apply cl70_twelve_not_cyclic_up_to_sign_or_reversal.1
  refine ⟨a,b,?_⟩
  rw [hx,hy]
  simp only [List.append_assoc]

theorem cl70_slot_energies_nine :
    (cl70Signed cl70x9).map (fun r => r*r) = (cl70Signed cl70y9).map (fun r => r*r) := by
  simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,cl70QSign,
    ofQ_one,ofQ_neg,neg_mul_neg,mul_one]

theorem cl70_slot_energies_twelve :
    (cl70Signed cl70x12).map (fun r => r*r) = (cl70Signed cl70y12).map (fun r => r*r) := by
  simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,cl70QSign,
    ofQ_one,ofQ_neg,neg_mul_neg,mul_one]

private theorem cl70_pair_nil (xs : List R) : ffDRPTrainPair xs [] = 𝟘 := by cases xs <;> rfl

local instance : DecidableEq QStar := fun x y => LocalStar.decEqK x y


theorem cl70_nine_signed_cyclic_positive_control :
    ∃ a b : List Bool, cl70x9 = a ++ b ∧ cl70y9 = (b ++ a).map Bool.not :=
  ⟨[true,false,false],[false,true,true,false,true,true],rfl,rfl⟩

private theorem cl70_sign_injective (b c : Bool)
    (h : ofQ (cl70QSign b) = ofQ (cl70QSign c)) : b = c := by
  have hn : cl70QSign true ≠ cl70QSign false := by decide +kernel
  cases b <;> cases c
  · rfl
  · exact (hn (ofQ_injective h.symm)).elim
  · exact (hn (ofQ_injective h)).elim
  · rfl

theorem cl70_signed_infix_reflects {x y : List Bool}
    (h : cl70Signed y <:+: cl70Signed x) : y <:+: x := by
  obtain ⟨w,hw,he⟩ := List.infix_map_iff.mp h
  have he' : y = w := (List.map_inj_right cl70_sign_injective).mp he
  exact he'.symm ▸ hw

theorem cl70_twelve_signed_no_cyclic_split (a b : List R)
    (hx : cl70Signed cl70x12 = a ++ b) : cl70Signed cl70y12 ≠ b ++ a := by
  intro hy
  apply cl70_twelve_not_cyclic_up_to_sign_or_reversal.1
  apply cl70_signed_infix_reflects
  unfold cl70Signed
  rw [List.map_append]
  change cl70Signed cl70y12 <:+: (cl70Signed cl70x12 ++ cl70Signed cl70x12)
  refine ⟨a,b,?_⟩
  rw [hx,hy]
  simp only [List.append_assoc]

theorem cl70_nine_no_positive_delay (n : TreeN) (xs : List R) :
    ffDRPZeroPad (s n) xs ≠ cl70Signed cl70x9 ∧
    ffDRPZeroPad (s n) xs ≠ cl70Signed cl70y9 := by
  constructor <;> intro h
  · exact TreeR.zero_ne_one (List.cons.inj h).1
  · exact TreeR.zero_ne_one (List.cons.inj h).1

private theorem cl70_pair_9 (n : TreeN) :
    ffDRPTrainPair (ffDRPZeroPad n (cl70Signed cl70x9)) (cl70Signed cl70x9) =
      ffDRPTrainPair (ffDRPZeroPad n (cl70Signed cl70y9)) (cl70Signed cl70y9) := by
  cases n with
  | nil =>
    simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
      ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
      apply congrArg (ofQ (K := QStar)) <;> decide +kernel
  | cons k n =>
    cases k
    cases n with
    | nil =>
      simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
        ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
        apply congrArg (ofQ (K := QStar)) <;> decide +kernel
    | cons k n =>
      cases k
      cases n with
      | nil =>
        simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
          ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
          apply congrArg (ofQ (K := QStar)) <;> decide +kernel
      | cons k n =>
        cases k
        cases n with
        | nil =>
          simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
            ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
            apply congrArg (ofQ (K := QStar)) <;> decide +kernel
        | cons k n =>
          cases k
          cases n with
          | nil =>
            simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
              ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
              apply congrArg (ofQ (K := QStar)) <;> decide +kernel
          | cons k n =>
            cases k
            cases n with
            | nil =>
              simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
                ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                apply congrArg (ofQ (K := QStar)) <;> decide +kernel
            | cons k n =>
              cases k
              cases n with
              | nil =>
                simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
                  ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                  apply congrArg (ofQ (K := QStar)) <;> decide +kernel
              | cons k n =>
                cases k
                cases n with
                | nil =>
                  simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
                    ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                    apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                | cons k n =>
                  cases k
                  cases n with
                  | nil =>
                    simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
                      ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                      apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                  | cons k n =>
                    cases k
                    simp only [cl70Signed,cl70x9,cl70y9,List.map_cons,List.map_nil,ffDRPZeroPad,
                      ffDRPTrainPair,zero_mul,zero_add,cl70_pair_nil]

theorem cl70_actual_all_lags_9 (p : N) (g : FFLateralSite) (f n : TreeN) :
    ffDRPLagAll p g f n (ffDRPTrain p g o (cl70Signed cl70x9)) =
      ffDRPLagAll p g f n (ffDRPTrain p g o (cl70Signed cl70y9)) := by
  rw [ff_drp_lag_all_train,ff_drp_lag_all_train,cl70_pair_9]

private theorem cl70_pair_12 (n : TreeN) :
    ffDRPTrainPair (ffDRPZeroPad n (cl70Signed cl70x12)) (cl70Signed cl70x12) =
      ffDRPTrainPair (ffDRPZeroPad n (cl70Signed cl70y12)) (cl70Signed cl70y12) := by
  cases n with
  | nil =>
    simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
      ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
      apply congrArg (ofQ (K := QStar)) <;> decide +kernel
  | cons k n =>
    cases k
    cases n with
    | nil =>
      simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
        ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
        apply congrArg (ofQ (K := QStar)) <;> decide +kernel
    | cons k n =>
      cases k
      cases n with
      | nil =>
        simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
          ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
          apply congrArg (ofQ (K := QStar)) <;> decide +kernel
      | cons k n =>
        cases k
        cases n with
        | nil =>
          simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
            ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
            apply congrArg (ofQ (K := QStar)) <;> decide +kernel
        | cons k n =>
          cases k
          cases n with
          | nil =>
            simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
              ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
              apply congrArg (ofQ (K := QStar)) <;> decide +kernel
          | cons k n =>
            cases k
            cases n with
            | nil =>
              simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                apply congrArg (ofQ (K := QStar)) <;> decide +kernel
            | cons k n =>
              cases k
              cases n with
              | nil =>
                simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                  ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                  apply congrArg (ofQ (K := QStar)) <;> decide +kernel
              | cons k n =>
                cases k
                cases n with
                | nil =>
                  simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                    ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                    apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                | cons k n =>
                  cases k
                  cases n with
                  | nil =>
                    simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                      ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                      apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                  | cons k n =>
                    cases k
                    cases n with
                    | nil =>
                      simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                        ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                        apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                    | cons k n =>
                      cases k
                      cases n with
                      | nil =>
                        simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                          ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                          apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                      | cons k n =>
                        cases k
                        cases n with
                        | nil =>
                          simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                            ffDRPTrainPair,← ofQ_zero,← ofQ_mul,← ofQ_add] <;>
                            apply congrArg (ofQ (K := QStar)) <;> decide +kernel
                        | cons k n =>
                          cases k
                          simp only [cl70Signed,cl70x12,cl70y12,List.map_cons,List.map_nil,ffDRPZeroPad,
                            ffDRPTrainPair,zero_mul,zero_add,cl70_pair_nil]

theorem cl70_actual_all_lags_12 (p : N) (g : FFLateralSite) (f n : TreeN) :
    ffDRPLagAll p g f n (ffDRPTrain p g o (cl70Signed cl70x12)) =
      ffDRPLagAll p g f n (ffDRPTrain p g o (cl70Signed cl70y12)) := by
  rw [ff_drp_lag_all_train,ff_drp_lag_all_train,cl70_pair_12]

def cl70ReadFive (p : N) (g : FFLateralSite) (f : TreeN) (xs : List R) : R :=
  omegaHaarCompletion_pair p (ffLateralOut p g i1)
    (ffDRPRun p g f (s (s (s (s i1)))) (ffDRPTrain p g o xs))

private theorem cl70_mouth (p : N) (g : FFLateralSite) (f : TreeN)
    (a : R) (xs : List R) :
    omegaHaarCompletion_add p (omegaHaarCompletion_scale p a (ffLateralOut p g o)) (ffDRPTrain p g o xs) =
      ffDRPState p g f a 𝟘 xs [] := by
  simp only [ffDRPState,ffDRPBank,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_add_zero]

theorem cl70_read_fourth (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a b c d e : R) (xs : List R) :
    cl70ReadFive p g f (a :: b :: c :: d :: e :: xs) =
      ffDRPEmit g f d (ffDRPNext g f c (ffDRPNext g f b (ffDRPNext g f a 𝟘))) := by
  let u := ffRecordMixedStep p g f
  change omegaHaarCompletion_pair p (ffLateralOut p g (s o))
    (u (u (u (u (u (ffDRPTrain p g o (a :: b :: c :: d :: e :: xs))))))) = _
  dsimp only [u]
  rw [ff_drp_train_at_mouth,cl70_mouth p g f,
    ff_drp_autonomous_round p g f hf,ff_drp_autonomous_round p g f hf,
    ff_drp_autonomous_round p g f hf,ff_drp_fixed_readout p g f hf]


private theorem cl70_next_ofQ (g : FFLateralSite) (hg : g.arity = o) (a t : QStar) :
    ffDRPNext g i1 (ofQ a) (ofQ t) = ofQ (a * (-(𝟙 + 𝟙)) + t * ffDRPCQ) := by
  rw [ffDRPNext,(ff_drp_binary_ternary_coeffs g hg).1]
  change ofQ a * (-(ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar))) + ofQ t * ofQ ffDRPCQ = _
  rw [← ofQ_add,← ofQ_neg,← ofQ_mul,← ofQ_mul,← ofQ_add]

private theorem cl70_emit_ofQ (g : FFLateralSite) (hg : g.arity = o) (a t : QStar) :
    ffDRPEmit g i1 (ofQ a) (ofQ t) = ofQ (a * ffDRPCQ + t * ffDRPDQ) := by
  rw [ffDRPEmit,(ff_drp_binary_ternary_coeffs g hg).1,(ff_drp_binary_ternary_coeffs g hg).2,
    ← ofQ_mul,← ofQ_mul,← ofQ_add]

private theorem cl70_x9_prefix (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70x9) =
      ffDRPEmit g i1 (ofQ (-𝟙 : QStar))
        (ffDRPNext g i1 (ofQ (-𝟙 : QStar))
          (ffDRPNext g i1 (ofQ (-𝟙 : QStar)) (ffDRPNext g i1 (ofQ (𝟙 : QStar)) 𝟘))) :=
  cl70_read_fourth p g i1 (hg ▸ TreeN.zero_le i1) _ _ _ _ _ _

private theorem cl70_y9_prefix (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70y9) =
      ffDRPEmit g i1 (ofQ (𝟙 : QStar))
        (ffDRPNext g i1 (ofQ (-𝟙 : QStar))
          (ffDRPNext g i1 (ofQ (-𝟙 : QStar)) (ffDRPNext g i1 (ofQ (𝟙 : QStar)) 𝟘))) :=
  cl70_read_fourth p g i1 (hg ▸ TreeN.zero_le i1) _ _ _ _ _ _

private theorem cl70_x12_prefix (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70x12) = cl70ReadFive p g i1 (cl70Signed cl70x9) := by
  rw [cl70_x9_prefix p g hg]
  exact cl70_read_fourth p g i1 (hg ▸ TreeN.zero_le i1) _ _ _ _ _ _

private theorem cl70_y12_prefix (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70y12) = cl70ReadFive p g i1 (cl70Signed cl70y9) := by
  rw [cl70_y9_prefix p g hg]
  exact cl70_read_fourth p g i1 (hg ▸ TreeN.zero_le i1) _ _ _ _ _ _

local notation "i2" => TreeN.two
local notation "i3" => s i2
local notation "i4" => s i3
local notation "i5" => s i4
local notation "i6" => s i5
local notation "i7" => s i6
local notation "i8" => s i7

private def q3 : QStar := natCast i3
private def q5 : QStar := natCast i5
private def q7 : QStar := natCast i7
private def q35 : QStar := q5*q7
private def q192 : QStar := q3*natCast (twoPow i6)
private def q157 : QStar := q192 + -q35
private def q227 : QStar := q192 + q35

private theorem cl70_C_small : ffDRPCQ = -(q3 * eps i2) := by decide +kernel
private theorem cl70_D_small : ffDRPDQ = q7 * eps i5 := by
  have h2 : (𝟙+𝟙 : QStar)*eps i3 = eps i2 := by
    rw [LocalStar.two_mul']
    exact eps_succ_add i2
  change (𝟙+𝟙 : QStar)*((𝟙 + -eps i3)*eps i3) = _
  rw [mul_left_comm,h2,right_distrib,one_mul,neg_mul,← eps_add]
  change eps i2 + -(eps i5) = _
  have hn : -(eps (K := QStar) i5) = (-𝟙) * eps i5 := by rw [neg_mul,one_mul]
  rw [← natCast_twoPow_mul_eps_add (K := QStar) i2 i3,hn]
  change natCast (twoPow i3) * eps i5 + (-𝟙) * eps i5 = q7 * eps i5
  rw [← right_distrib]
  exact congrArg (fun a : QStar => a*eps i5) (by decide +kernel)

private theorem cl70_t3 :
    let c := ffDRPCQ
    let u : QStar := -(𝟙+𝟙)
    (-𝟙)*u + ((-𝟙)*u + (𝟙*u + 𝟘*c)*c)*c = -(q5*eps i3) := by
  dsimp only
  simp only [one_mul,zero_mul,add_zero,neg_mul_neg]
  have h : (𝟙+𝟙 : QStar) + (-(𝟙+𝟙))*ffDRPCQ = q7*eps i1 := by
    rw [cl70_C_small]
    decide +kernel
  rw [h,cl70_C_small]
  decide +kernel

private theorem cl70_C_scale : ffDRPCQ = -(q192 * eps i8) := by
  rw [cl70_C_small, q192,mul_assoc]
  exact congrArg (fun x : QStar => -(q3*x)) (natCast_twoPow_mul_eps_add i2 i6).symm

private theorem cl70_hidden_emit : (-(q5*eps i3) : QStar) * ffDRPDQ = -(q35*eps i8) := by
  rw [cl70_D_small,neg_mul,mul_mul_mul_comm,← eps_add] <;> rfl

theorem cl70_read_nine_exact (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70x9) = ofQ (q157*eps i8) ∧
    cl70ReadFive p g i1 (cl70Signed cl70y9) = ofQ (-(q227*eps i8)) := by
  have hm : ffDRPNext g i1 (ofQ (-𝟙 : QStar))
      (ffDRPNext g i1 (ofQ (-𝟙 : QStar)) (ffDRPNext g i1 (ofQ (𝟙 : QStar)) 𝟘)) =
        ofQ (-(q5*eps i3)) := by
    simp only [← ofQ_zero (K := QStar),cl70_next_ofQ g hg]
    exact congrArg (ofQ (K := QStar)) cl70_t3
  rw [cl70_x9_prefix p g hg,cl70_y9_prefix p g hg,hm]
  simp only [cl70_emit_ofQ g hg,cl70_hidden_emit,cl70_C_scale,neg_mul_neg,one_mul]
  constructor
  · rw [q157,right_distrib,neg_mul]
  · rw [q227,right_distrib,neg_add]

theorem cl70_read_twelve_exact (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadFive p g i1 (cl70Signed cl70x12) = ofQ (q157*eps i8) ∧
    cl70ReadFive p g i1 (cl70Signed cl70y12) = ofQ (-(q227*eps i8)) := by
  rw [cl70_x12_prefix p g hg,cl70_y12_prefix p g hg]
  exact cl70_read_nine_exact p g hg


private theorem cl70_square_diff (a b : QStar) :
    (a+b)*(a+b) + -((a+-b)*(a+-b)) = ((𝟙+𝟙)+(𝟙+𝟙))*(a*b) := by
  rw [LocalStar.add_mul_self a b,LocalStar.add_mul_self a (-b),mul_neg a b,
    mul_neg (𝟙+𝟙) (a*b),neg_mul_neg,neg_add,neg_add,neg_neg]
  let x := a*a
  let z := b*b
  let t := (𝟙+𝟙)*(a*b)
  change (x+t+z)+((-x+t)+-z) = _
  rw [add_add_add_comm (x+t) z (-x+t) (-z),add_neg_cancel,add_zero,
    add_add_add_comm x t (-x) t,add_neg_cancel,zero_add,right_distrib]

def cl70EnergyGapQ : QStar := (q3*q35)*eps i8

private theorem cl70_q_energy_gap :
    (-(q227*eps i8)) * (-(q227*eps i8)) + -((q157*eps i8)*(q157*eps i8)) =
      cl70EnergyGapQ := by
  have ha : q227 * eps i8 = q192 * eps i8 + q35 * eps i8 := right_distrib _ _ _
  have hb : q157 * eps i8 = q192 * eps i8 + -(q35 * eps i8) := by
    rw [q157,right_distrib,neg_mul]
  rw [neg_mul_neg,ha,hb,cl70_square_diff]
  have hc : q192*eps i8 = q3*eps i2 := by
    rw [q192,mul_assoc]
    exact congrArg (fun x : QStar => q3*x) (natCast_twoPow_mul_eps_add i2 i6)
  have hfour : ((𝟙+𝟙)+(𝟙+𝟙) : QStar) = natCast (twoPow i2) := by decide +kernel
  rw [hc,hfour]
  calc
    _ = (q3*q35)*((natCast (twoPow i2)*eps i2)*eps i8) := by
      simp only [mul_assoc,mul_left_comm]
    _ = cl70EnergyGapQ := by rw [natCast_twoPow_mul_eps,one_mul]; rfl

theorem cl70_energy_gap_positive : (𝟘 : QStar) < cl70EnergyGapQ := by
  have hn : (𝟘 : QStar) < q3*q35 := by decide +kernel
  exact mul_pos hn (eps_pos i8)


def cl70ReadEnergy (p : N) (g : FFLateralSite) (f : TreeN) (xs : List R) : R :=
  cl70ReadFive p g f xs * cl70ReadFive p g f xs

theorem cl70_actual_energy_gap_nine (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadEnergy p g i1 (cl70Signed cl70y9) + -cl70ReadEnergy p g i1 (cl70Signed cl70x9) =
      ofQ cl70EnergyGapQ := by
  obtain ⟨hx,hy⟩ := cl70_read_nine_exact p g hg
  rw [cl70ReadEnergy,cl70ReadEnergy,hx,hy,← ofQ_mul,← ofQ_mul,← ofQ_neg,← ofQ_add,cl70_q_energy_gap]

theorem cl70_actual_energy_gap_twelve (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    cl70ReadEnergy p g i1 (cl70Signed cl70y12) + -cl70ReadEnergy p g i1 (cl70Signed cl70x12) =
      ofQ cl70EnergyGapQ := by
  obtain ⟨hx,hy⟩ := cl70_read_twelve_exact p g hg
  rw [cl70ReadEnergy,cl70ReadEnergy,hx,hy,← ofQ_mul,← ofQ_mul,← ofQ_neg,← ofQ_add,cl70_q_energy_gap]

theorem cl70_no_lag_and_slot_energy_predictor (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (predict : (TreeN → R) → List R → R) :
    ¬ (∀ w : List Bool,
      predict (fun n => ffDRPLagAll p g i1 n (ffDRPTrain p g o (cl70Signed w)))
        ((cl70Signed w).map (fun r => r*r)) =
          cl70ReadEnergy p g i1 (cl70Signed w)) := by
  intro h
  have he := funext (cl70_actual_all_lags_12 p g i1)
  have hc := h cl70x12
  rw [he,cl70_slot_energies_twelve,h cl70y12] at hc
  have hgap := cl70_actual_energy_gap_twelve p g hg
  rw [hc,add_neg_cancel] at hgap
  exact (ne_of_lt cl70_energy_gap_positive) (ofQ_injective hgap)

end LocalStar.Rootless
