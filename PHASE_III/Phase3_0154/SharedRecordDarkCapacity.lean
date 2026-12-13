import Phase3_0154.SharedRecordDarkRows

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "V" => ffDarkRow
local notation "S" => omegaHaarCompletion_scale
local notation "J" => omegaHaarCompletion_add
local notation "C" => ffDarkRate

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def ffDarkRateInvQ : QStar := ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * inv ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))
def ffDarkRateInv : TreeR QStar := TreeR.ofQ ffDarkRateInvQ

theorem ff_dark_rate_mul_inv : C * ffDarkRateInv = 𝟙 := by
    unfold ffDarkRate ffDarkRateInv ffDarkRateQ ffDarkRateInvQ
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_one]
    apply congrArg TreeR.ofQ
    rw [mul_comm ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) (inv ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))),mul_mul_mul_comm,
        mul_comm (inv ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))]
    have h5 : (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) ≠ 𝟘 := TField.natCast_succ_ne_zero _
    have h9 : (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) ≠ 𝟘 := TField.natCast_succ_ne_zero _
    rw [mul_inv_cancel' h5,mul_inv_cancel' h9,mul_one]

theorem ff_dark_rate_nonneg : 𝟘 ≤ C := by
    unfold ffDarkRate ffDarkRateQ
    rw [← TreeR.ofQ_zero]
    apply TreeR.ofQ_le_ofQ
    exact TOField.mul_nonneg (TOField.natCast_nonneg (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
        (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))

def ffDarkWeight (o : N) (b : Bool) (x : H o) : TreeR QStar :=
    let a := B o (V o b) x
    a*a

def ffDarkTotal (o : N) (x : H o) : TreeR QStar :=
    ffDarkWeight o false x + ffDarkWeight o true x

theorem ff_dark_coeff_capacity (o : N) (x : H o) :
    ffDarkTotal o x ≤ C * B o x x := by
    let a := B o (V o false) x
    let b := B o (V o true) x
    let p := J o (S o a (V o false)) (S o b (V o true))
    let l := ffDarkRateInv
    let y := S o l p
    have Hc : l * C = 𝟙 := by rw [mul_comm]; exact ff_dark_rate_mul_inv
    have ha : B o (V o false) p = a*C := by
        unfold p
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,ff_dark_row_gram,ff_dark_row_gram,
            ite_eq_left rfl,ite_eq_right Bool.false_ne_true,mul_zero,add_zero]
    have hb : B o (V o true) p = b*C := by
        unfold p
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_right,ff_dark_row_gram,ff_dark_row_gram,
            ite_eq_right (Ne.symm Bool.false_ne_true),ite_eq_left rfl,mul_zero,zero_add]
    have hpx : B o p x = ffDarkTotal o x := by
        unfold p ffDarkTotal ffDarkWeight
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left]
    have hpp : B o p p = C * ffDarkTotal o x := by
        change B o (J o (S o a (V o false)) (S o b (V o true))) p = _
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,ha,hb]
        change a*(a*C)+b*(b*C) = C*(a*a+b*b)
        rw [left_distrib,← mul_assoc,← mul_assoc,mul_comm (a*a),mul_comm (b*b)]
    have hyx : B o y x = l * ffDarkTotal o x := by
        unfold y
        rw [omegaHaarCompletion_pair_scale_left,hpx]
    have hyy : B o y y = l * ffDarkTotal o x := by
        unfold y
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hpp,
            ← mul_assoc l C,Hc,one_mul]
    have hres : B o (D o x y) (D o x y) = B o x x + -(l * ffDarkTotal o x) := by
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm o x y,
            hyx,hyy,add_neg_cancel,neg_zero,add_zero]
    have hpos : 𝟘 ≤ B o (D o x y) (D o x y) := by
        rw [omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg o _
    rw [hres] at hpos
    have h := TreeR.add_le_add_right (l * ffDarkTotal o x) hpos
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at h
    have hh := TreeR.mul_le_mul_of_nonneg_left ff_dark_rate_nonneg h
    rw [← mul_assoc C l,show C*l = 𝟙 from ff_dark_rate_mul_inv,one_mul] at hh
    exact hh

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))

theorem ff_dark_native_capacity (z : TreeZ) (x : H (oZ z)) (hx : ffBothCutDark (oZ z) x) :
    ffDualWeight z false TreeN.one (ffAutoDual z x) +
      ffDualWeight z true TreeN.one (ffAutoDual z x) ≤ C * B (oZ z) x x := by
    rw [ff_aut_dual_entry,ff_aut_dual_entry,← ff_dark_row_adjoint (oZ z) false x hx,
        ← ff_dark_row_adjoint (oZ z) true x hx]
    exact ff_dark_coeff_capacity _ _

theorem ff_dark_coeff_attains (o : N) (b : Bool) :
    ffDarkTotal o (V o b) = C * B o (V o b) (V o b) := by
    unfold ffDarkTotal ffDarkWeight
    rw [ff_dark_row_gram,ff_dark_row_gram,ff_dark_row_gram,ite_eq_left rfl]
    cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,mul_zero,zero_add,add_zero]

theorem ff_dark_native_attains (z : TreeZ) (b : Bool) :
    let x := V (oZ z) b
    ffBothCutDark (oZ z) x ∧
    ffDualWeight z false TreeN.one (ffAutoDual z x) +
      ffDualWeight z true TreeN.one (ffAutoDual z x) = C * B (oZ z) x x := by
    dsimp only
    have h := ff_dark_row_cut_dark (oZ z) b
    refine ⟨h,?_⟩
    rw [ff_aut_dual_entry,ff_aut_dual_entry,← ff_dark_row_adjoint (oZ z) false _ h,
        ← ff_dark_row_adjoint (oZ z) true _ h]
    exact ff_dark_coeff_attains (oZ z) b

def ffDarkPairInput (o : N) (a b : TreeR QStar) : H o :=
    S o ffDarkRateInv (J o (S o a (V o false)) (S o b (V o true)))

theorem ff_dark_pair_input_dark (o : N) (a b : TreeR QStar) :
    ffBothCutDark o (ffDarkPairInput o a b) := by
    intro t
    rw [ffDarkPairInput,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        ff_dark_row_cut_dark o false t,ff_dark_row_cut_dark o true t,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_zeroVector]

theorem ff_dark_pair_input_coeff (o : N) (a b : TreeR QStar) (t : Bool) :
    B o (V o t) (ffDarkPairInput o a b) = if t then b else a := by
    have hl : ffDarkRateInv * C = 𝟙 := by
        rw [mul_comm]
        exact ff_dark_rate_mul_inv
    unfold ffDarkPairInput
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
    cases t
    · rw [ff_dark_row_gram o false false,ff_dark_row_gram o false true,
          ite_eq_left rfl,ite_eq_right Bool.false_ne_true,mul_zero,add_zero,
          mul_left_comm ffDarkRateInv a,hl,mul_one] <;> rfl
    · rw [ff_dark_row_gram o true false,ff_dark_row_gram o true true,
          ite_eq_right (Ne.symm Bool.false_ne_true),ite_eq_left rfl,mul_zero,zero_add,
          mul_left_comm ffDarkRateInv b,hl,mul_one] <;> rfl

theorem ff_dark_pair_input_energy (o : N) (a b : TreeR QStar) :
    B o (ffDarkPairInput o a b) (ffDarkPairInput o a b) = ffDarkRateInv * (a*a+b*b) := by
    change B o (S o ffDarkRateInv (J o (S o a (V o false)) (S o b (V o true))))
        (ffDarkPairInput o a b) = _
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
        ff_dark_pair_input_coeff o a b false,ff_dark_pair_input_coeff o a b true] <;> rfl

theorem ff_dark_pair_input_response (o : N) (a b : TreeR QStar) (t : Bool) :
    B o (ffSharedMode o t) (p3exActualWord o ffSharedWord (ffDarkPairInput o a b)) =
        if t then b else a := by
    rw [← ff_dark_row_adjoint o t _ (ff_dark_pair_input_dark o a b),ff_dark_pair_input_coeff]


end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_dark_native_capacity
#print axioms LocalStar.Rootless.ff_dark_native_attains

#print axioms LocalStar.Rootless.ff_dark_pair_input_dark
#print axioms LocalStar.Rootless.ff_dark_pair_input_coeff
#print axioms LocalStar.Rootless.ff_dark_pair_input_energy
#print axioms LocalStar.Rootless.ff_dark_pair_input_response
