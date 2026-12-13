import Phase3_0154.SharedRecordDetector

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "L" => fun o => r249Profile o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₀]
local notation "R" => fun o => r249Profile o TreeN.zero TreeN.two (TreeN.zero_le _) [c₀,c₁]
local notation "kQ" => r248CEnergy TreeN.zero TreeN.two
local notation "halfQ" => (inv (𝟙+𝟙) : QStar)

def ffSharedCommon (o : N) : H o := S o (TreeR.ofQ ((TreeQ.ofZ (TreeZ.ofN (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two)))) : QStar))) (e o [])

def ffSharedConcealed (o : N) : H o :=
    A o (e o [c₀]) (A o (e o [c₁])
      (A o (S o (-TreeR.ofQ ((TreeQ.ofZ ((((𝟙+𝟙)+𝟙)*(𝟙+𝟙)):TreeZ) : QStar))) (L o)) (S o (-TreeR.ofQ ((TreeQ.ofZ ((((𝟙+𝟙)+𝟙)*(𝟙+𝟙)):TreeZ) : QStar))) (R o))))

theorem ff_shared_preparation_split (o : N) (phase : Bool) :
    p3exEvalQ o (ffLift (ffSharedDark phase)) =
        A o (ffSharedCommon o) (if phase then ffSharedConcealed o else G o (ffSharedConcealed o)) := by
    have hu : (TreeQ.ofZ 𝟙 : QStar) = 𝟙 := rfl; have h6 : (TreeZ.ofN (TreeN.two * TreeN.succ TreeN.two) : TreeZ) = (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : TreeZ) := rfl
    cases phase
    · simp only [ffSharedDark,ffSharedPlus,ffSharedMinus,Bool.false_eq_true,ite_false,ffLift,p3exEvalQ,ffSharedCommon,ffSharedConcealed,
          ff_ofZ_neg,hu,TreeR.ofQ_neg,TreeR.ofQ_one,h6]
      apply omegaHaarCompletion_pair_ext o
      intro z
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_neg_right,neg_add,neg_mul,one_mul,neg_neg]
    · simp only [ffSharedDark,ffSharedPlus,ffSharedMinus,ite_true,ffLift,p3exEvalQ,ffSharedCommon,ffSharedConcealed,
          ff_ofZ_neg,hu,TreeR.ofQ_neg,TreeR.ofQ_one,omegaHaarCompletion_scale_one,h6]

theorem ff_shared_common_hidden_orth (o : N) : B o (ffSharedCommon o) (ffSharedConcealed o) = 𝟘 := by
    have hz (x : Child (r248Arity TreeN.zero)) : B o (e o []) (e o [x]) = 𝟘 := by
        have h0 := p3ex_binary_subcut_root_zero o x
        have h1 := p3ex_binary_subcut_child_fixed o x
        have he := omegaHaarCompletion_reminimize_selfAdjoint o (r249Deep o TreeN.zero TreeN.zero [x]) (e o []) (e o [x])
        rw [h0,h1,omegaHaarCompletion_pair_zero_left] at he
        exact he.symm
    have hu : B o (e o []) (e o []) = 𝟙 := r249_eval_unit _ _ _ _
    obtain ⟨hl,hr⟩ := p3ex_base_rows o
    have hL : B o (e o []) (L o) = TreeR.ofQ (kQ*halfQ) := by
        have h := omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o TreeN.zero) (e o []) (L o)
        rw [p3da_binary_mode_fixed,hl,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            hu,hz,mul_one,mul_zero,add_zero] at h
        exact h
    have hR : B o (e o []) (R o) = -TreeR.ofQ (kQ*halfQ) := by
        have h := omegaHaarCompletion_reminimize_selfAdjoint o (r249Base o TreeN.zero) (e o []) (R o)
        rw [p3da_binary_mode_fixed,hr,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            hu,hz,mul_one,mul_zero,add_zero,mul_neg,TreeR.ofQ_neg] at h
        exact h
    unfold ffSharedCommon ffSharedConcealed
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        hz,hz,hL,hR,mul_neg,add_neg_cancel,zero_add,zero_add,mul_zero]

theorem ff_shared_phase_same_initial_energy (o : N) :
    E o (p3exEvalQ o (ffLift (ffSharedDark false))) =
      E o (p3exEvalQ o (ffLift (ffSharedDark true))) := by
    rw [ff_shared_preparation_split,ff_shared_preparation_split]
    change E o (A o (ffSharedCommon o) (G o (ffSharedConcealed o))) =
      E o (A o (ffSharedCommon o) (ffSharedConcealed o))
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    have h := ff_shared_common_hidden_orth o
    have hv := (omegaHaarCompletion_pair_comm o (ffSharedConcealed o) (ffSharedCommon o)).trans h
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,
        neg_neg,h,hv,neg_zero,add_zero,zero_add]

theorem ff_shared_concealed_is_regionally_dark (o : N) (b : Bool) :
    P o (ffSharedCut o b) (ffSharedConcealed o) = omegaHaarCompletion_zero o := by
    have hn : c₀ ≠ c₁ := by intro h; cases congrArg Child.idx h
    obtain ⟨hl,hr,hl',hr'⟩ := p3ex_subcut_profiles o
    have ht : (-TreeR.ofQ ((TreeQ.ofZ ((((𝟙+𝟙)+𝟙)*(𝟙+𝟙)):TreeZ) : QStar)))*TreeR.ofQ kQ = -𝟙 := by
        rw [neg_mul,← TreeR.ofQ_mul,ff_cast_six,ff_shared_k_inv,mul_inv_cancel' ffSix_ne_zero,TreeR.ofQ_one]
    have hz (v : H o) : A o v (S o (-𝟙 : TreeR QStar) v) = omegaHaarCompletion_zero o := by
        calc
          _ = A o (S o 𝟙 v) (S o (-𝟙 : TreeR QStar) v) := by rw [omegaHaarCompletion_scale_one]
          _ = _ := by rw [← omegaHaarCompletion_scale_add_scalar,
          add_neg_cancel,omegaHaarCompletion_scale_zero]
    cases b
    · change P o (r249Deep o TreeN.zero TreeN.zero [c₀]) (ffSharedConcealed o) = _
      simp only [ffSharedConcealed,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        p3ex_binary_subcut_child_fixed,p3ex_binary_subcut_other_child o c₀ c₁ hn,hl,hr,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_scale_mul,ht,hz]
    · change P o (r249Deep o TreeN.zero TreeN.zero [c₁]) (ffSharedConcealed o) = _
      simp only [ffSharedConcealed,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        p3ex_binary_subcut_child_fixed,p3ex_binary_subcut_other_child o c₁ c₀ (Ne.symm hn),hl',hr',
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_scale_mul,ht,hz]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shared_preparation_split
#print axioms LocalStar.Rootless.ff_shared_common_hidden_orth
#print axioms LocalStar.Rootless.ff_shared_phase_same_initial_energy

#print axioms LocalStar.Rootless.ff_shared_concealed_is_regionally_dark
