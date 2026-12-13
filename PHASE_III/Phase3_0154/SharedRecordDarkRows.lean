import Phase3_0154.SharedRecordAutonomousDualInlet

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "e" => ffSharedMode
local notation "q" => ffSharedCut
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)
local notation "U" => p3exRunCuts

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def ffDarkSeed (b : Bool) : CNNAExterior.X :=
    if b then (𝟘,𝟘,𝟙,𝟘,𝟘) else (𝟘,𝟙,𝟘,𝟘,𝟘)

def ffDarkBack (o : N) (x : H o) : H o :=
    U o (ffSharedWord.map (p3exCut o)).reverse x

def ffBackRow (o : N) (b : Bool) : H o := ffDarkBack o (e o b)

def ffDarkRhoQ : QStar := (natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two))) * inv sixQ
def ffDarkRho : TreeR QStar := TreeR.ofQ ffDarkRhoQ
def ffDarkRateQ : QStar := (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) * inv ((natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))
def ffDarkRate : TreeR QStar := TreeR.ofQ ffDarkRateQ

def ffDarkRow (o : N) (b : Bool) : H o := D o (ffBackRow o b) (S o ffDarkRho (e o b))

def ffBothCutDark (o : N) (x : H o) : Prop := ∀ b : Bool, P o (q o b) x = Z o

theorem ff_back_row_actual_inverse (o : N) (b : Bool) :
    p3exActualWord o ffSharedWord (ffBackRow o b) = e o b := by
    rw [p3ex_actual_word_existing,ffBackRow,ffDarkBack]
    have h := ff_run_inverse o ((ffSharedWord.map (p3exCut o)).reverse) (e o b)
    rwa [List.reverse_reverse] at h

theorem ff_back_row_pair (o : N) (b : Bool) (x : H o) :
    B o (ffBackRow o b) x = B o (e o b) (p3exActualWord o ffSharedWord x) := by
    rw [p3ex_actual_word_existing o ffSharedWord x,← ff_capture_run_pair o
      (ffSharedWord.map (p3exCut o)) (ffBackRow o b) x]
    have h := ff_back_row_actual_inverse o b
    rw [p3ex_actual_word_existing] at h
    unfold p3exRunCuts; rw [h]

theorem ff_back_row_input (o : N) (b : Bool) : p3exEvalQ o (ffLift (ffDarkSeed b)) = e o b := by
    have hu : (TreeQ.ofZ (𝟙 : TreeZ) : QStar) = 𝟙 := rfl
    have hz : (TreeQ.ofZ (𝟘 : TreeZ) : QStar) = 𝟘 := rfl
    cases b <;> simp only [ffDarkSeed,ffLift,p3exEvalQ,ffSharedMode,Bool.false_eq_true,
      ite_true,ite_false,hu,hz,TreeR.ofQ_one,TreeR.ofQ_zero,omegaHaarCompletion_scale_one,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

private def ffDarkTraceL : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [(.base,(𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,𝟘,𝟘)),
     (.outerR,(𝟘,(-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))),𝟘,𝟘,𝟘)),
     (.outerL,(𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,(-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),𝟘))]

private def ffDarkTraceR : List (CNNAExterior.Letter × CNNAExterior.X) :=
    [(.base,(𝟘,𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,𝟘)),
     (.outerR,(𝟘,𝟘,(-(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))),𝟘,(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))),
     (.outerL,(𝟘,𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,(-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))]

private theorem ff_dark_trace_l : CNNAExterior.TraceOK (𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,𝟘,𝟘) ffDarkTraceL (𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,(-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),𝟘) := by
    unfold ffDarkTraceL
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

private theorem ff_dark_trace_r : CNNAExterior.TraceOK (𝟘,𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,𝟘) ffDarkTraceR (𝟘,𝟘,(TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))),𝟘,(-(TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := by
    unfold ffDarkTraceR
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    refine CNNAExterior.TraceOK.cons (by decide +kernel) ?_
    exact CNNAExterior.TraceOK.nil _

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => (TreeQ.ofZ (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) : QStar)
local notation "zQ" => (TreeQ.ofZ : TreeZ → QStar)

private theorem ff_dark_scale_row (a b : Bool) :
    sixQ * (nineQ * ffSharedCoordinate a ffSharedWord.reverse (ffDarkSeed b)) =
        if a = b then zQ (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) else 𝟘 := by
    cases b
    · have h := ff_trace_sound ff_dark_trace_l (ffLift (ffDarkSeed false)) nineQ ff_nine_ne_zero
          (by simp only [ffDarkSeed,ffScale,ffLift] <;> rfl)
      have hr := ff_shared_read_scaled a _ nineQ _ h
      cases a <;> exact hr
    · have h := ff_trace_sound ff_dark_trace_r (ffLift (ffDarkSeed true)) nineQ ff_nine_ne_zero
          (by simp only [ffDarkSeed,ite_true,ffScale,ffLift] <;> rfl)
      have hr := ff_shared_read_scaled a _ nineQ _ h
      cases a <;> exact hr

private theorem ff_dark_rho_scaled : sixQ * (nineQ * ffDarkRhoQ) = zQ (TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) := by
    unfold ffDarkRhoQ
    rw [← mul_assoc nineQ, mul_left_comm sixQ (nineQ * natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two))),
        mul_inv_cancel' ffSix_ne_zero, mul_one]
    exact of_decide_eq_true (inst := decEqK _ _) rfl

private theorem ff_dark_rho_read (a b : Bool) :
    ffSharedCoordinate a ffSharedWord.reverse (ffDarkSeed b) = if a = b then ffDarkRhoQ else 𝟘 := by
    apply mul_left_cancel' ff_nine_ne_zero
    apply mul_left_cancel' ffSix_ne_zero
    change sixQ * (nineQ * ffSharedCoordinate a ffSharedWord.reverse (ffDarkSeed b)) = _
    rw [ff_dark_scale_row]
    by_cases h : a = b
    · rw [ite_eq_left h,ite_eq_left h,ff_dark_rho_scaled]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

theorem ff_back_row_proj (o : N) (a b : Bool) :
    P o (q o a) (ffBackRow o b) = if a = b then S o ffDarkRho (e o b) else Z o := by
    have he : ffBackRow o b = p3exActualWord o ffSharedWord.reverse (p3exEvalQ o (ffLift (ffDarkSeed b))) := by
      rw [ff_back_row_input,p3ex_actual_word_existing,ffBackRow,ffDarkBack,List.map_reverse]
    rw [he]
    change ffSharedProbe o a ffSharedWord.reverse (ffDarkSeed b) = _
    rw [ff_shared_scalar_native]
    rw [ff_dark_rho_read]
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl] <;> rfl
    · rw [ite_eq_right h,ite_eq_right h,TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]

theorem ff_dark_mode_proj (o : N) (a b : Bool) :
    P o (q o a) (e o b) = if a = b then e o b else Z o := by
    have hn : p3daBinaryChild ≠ cnnaBinaryOne := by intro h; cases congrArg Child.idx h
    cases a <;> cases b
    · exact p3ex_binary_subcut_child_fixed o _
    · exact p3ex_binary_subcut_other_child o _ _ hn
    · exact p3ex_binary_subcut_other_child o _ _ (Ne.symm hn)
    · exact p3ex_binary_subcut_child_fixed o _

private theorem ff_dark_diff_self (o : N) (x : H o) : D o x x = Z o := by
    apply omegaHaarCompletion_pair_ext o
    intro w
    rw [omegaHaarCompletion_pair_difference_right,add_neg_cancel,omegaHaarCompletion_pair_zero_right]

theorem ff_dark_row_cut_dark (o : N) (b : Bool) : ffBothCutDark o (ffDarkRow o b) := by
    intro a
    unfold ffDarkRow
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        ff_back_row_proj,ff_dark_mode_proj]
    by_cases h : a = b
    · rw [ite_eq_left h,ite_eq_left h,ff_dark_diff_self]
    · rw [ite_eq_right h,ite_eq_right h,omegaHaarCompletion_scale_zeroVector,
        ff_dark_diff_self]

theorem ff_dark_row_adjoint (o : N) (b : Bool) (x : H o) (hx : ffBothCutDark o x) :
    B o (ffDarkRow o b) x = B o (e o b) (p3exActualWord o ffSharedWord x) := by
    have hm : B o (e o b) x = 𝟘 := by
      have h := omegaHaarCompletion_reminimize_selfAdjoint o (q o b) (e o b) x
      rw [ff_dark_mode_proj,ite_eq_left rfl,hx b,omegaHaarCompletion_pair_zero_right] at h
      exact h
    rw [ffDarkRow,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      hm,mul_zero,neg_zero,add_zero,ff_back_row_pair]

theorem ff_dark_rho_squareQ : ffDarkRhoQ * ffDarkRhoQ = (natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two))) * inv (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) := by
    let four : QStar := (natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two)))
    let nine : QStar := (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
    have hn : nine ≠ 𝟘 := TField.natCast_succ_ne_zero _
    have hs : sixQ*sixQ = nine*four := by exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hfour : four ≠ 𝟘 := TField.natCast_succ_ne_zero _
    have hi : inv sixQ * inv sixQ = inv nine * inv four := by
        rw [← TOField.inv_mul_distrib ffSix_ne_zero ffSix_ne_zero,hs,TOField.inv_mul_distrib hn hfour]
    change (four*inv sixQ)*(four*inv sixQ) = four*inv nine
    rw [mul_mul_mul_comm,hi, mul_comm (inv nine) (inv four),← mul_assoc,
        mul_assoc four four (inv four),mul_inv_cancel' hfour,mul_one]

private theorem ff_dark_sigmaQ : (𝟙 : QStar) + -(ffDarkRhoQ * ffDarkRhoQ) = ffDarkRateQ := by
    unfold ffDarkRateQ
    rw [ff_dark_rho_squareQ]
    let nine : QStar := (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
    have hn : nine ≠ 𝟘 := TField.natCast_succ_ne_zero _
    apply mul_left_cancel' hn
    rw [left_distrib,mul_one,mul_neg]
    rw [mul_left_comm nine (natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.two))),mul_inv_cancel' hn,mul_one]
    rw [mul_left_comm nine (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))),mul_inv_cancel' hn,mul_one]
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem ff_dark_sigma : (𝟙 : TreeR QStar) + -(ffDarkRho * ffDarkRho) = ffDarkRate := by
    unfold ffDarkRho ffDarkRate
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_one,← TreeR.ofQ_add,ff_dark_sigmaQ]

theorem ff_dark_mode_gram (o : N) (a b : Bool) :
    B o (e o a) (e o b) = if a = b then 𝟙 else 𝟘 := by
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl,omegaHaarCompletion_pair_self,ff_shared_target_unit]
    · rw [ite_eq_right h]
      have hp := omegaHaarCompletion_reminimize_selfAdjoint o (q o a) (e o a) (e o b)
      rwa [ff_dark_mode_proj,ite_eq_left rfl,ff_dark_mode_proj,ite_eq_right h,
        omegaHaarCompletion_pair_zero_right] at hp

theorem ff_back_row_gram (o : N) (a b : Bool) :
    B o (ffBackRow o a) (ffBackRow o b) = if a = b then 𝟙 else 𝟘 := by
    rw [ffBackRow,ffBackRow,ffDarkBack,ffDarkBack,ff_capture_run_pair,ff_dark_mode_gram]

theorem ff_back_mode_gram (o : N) (a b : Bool) :
    B o (e o a) (ffBackRow o b) = if a = b then ffDarkRho else 𝟘 := by
    have h := omegaHaarCompletion_reminimize_selfAdjoint o (q o a) (e o a) (ffBackRow o b)
    rw [ff_dark_mode_proj,ite_eq_left rfl,ff_back_row_proj] at h
    by_cases hn : a = b
    · rw [ite_eq_left hn] at h ⊢
      rw [h,omegaHaarCompletion_pair_scale_right,ff_dark_mode_gram,ite_eq_left hn,mul_one]
    · rw [ite_eq_right hn] at h ⊢
      rw [h,omegaHaarCompletion_pair_zero_right]

theorem ff_dark_row_gram (o : N) (a b : Bool) :
    B o (ffDarkRow o a) (ffDarkRow o b) = if a = b then ffDarkRate else 𝟘 := by
    rw [ff_dark_row_adjoint o a (ffDarkRow o b) (ff_dark_row_cut_dark o b),← ff_back_row_pair]
    rw [ffDarkRow,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      ff_back_row_gram,omegaHaarCompletion_pair_comm o (ffBackRow o a) (e o b),ff_back_mode_gram]
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ff_dark_sigma]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,neg_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_back_row_proj
#print axioms LocalStar.Rootless.ff_dark_row_cut_dark
#print axioms LocalStar.Rootless.ff_dark_row_adjoint
#print axioms LocalStar.Rootless.ff_dark_row_gram
