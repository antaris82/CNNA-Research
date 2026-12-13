import Phase3_0161.GenesisStoredPhaseMouth
import Phase3_0154.ExteriorPackets

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "J" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "R" => omegaHaarCompletion_reflection
local notation "L" => (fun z => ffAutoDualMark z false TreeN.zero)
local notation "V" => (fun z => ffAutoDualMark z true TreeN.zero)
local notation "F" => TreeR.ofQ
local notation "sq" => (fun x : TreeR QStar => x*x)
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem pair_signed (z : TreeZ) :
    B (O z) (L z) (V z) = 𝟘 := by
    unfold ffAutoDualMark
    exact ff_dual_mark_cross z false true (by decide) _ _

private theorem mark_unit (z : TreeZ) (b : Bool) :
    B (O z) (ffAutoDualMark z b TreeN.zero) (ffAutoDualMark z b TreeN.zero) = 𝟙 :=
    ff_aut_dual_precursor_unit z b TreeN.zero

theorem ff_stored_signed_inputs (z : TreeZ) :
    let l := L z
    let r := V z
    let x := J (O z) l r
    let y := D (O z) l r
    B (O z) x x = omegaRealTwo ∧ B (O z) y y = omegaRealTwo ∧
    B (O z) x y = 𝟘 ∧ B (O z) l x = 𝟙 ∧ B (O z) l y = 𝟙 := by
    dsimp only
    have hl := mark_unit z false
    have hr := mark_unit z true
    have h := pair_signed z
    have h' : B (O z) (V z) (L z) = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h]
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        hl,hr,h,h',add_zero,zero_add,neg_zero,neg_neg,add_neg_cancel,omegaRealTwo, and_self]

theorem ff_stored_signed_initial_right_scores (z : TreeZ) :
    let l := L z
    let r := V z
    let x := J (O z) l r
    let y := D (O z) l r
    sq (B (O z) r x) = 𝟙 ∧ sq (B (O z) r y) = 𝟙 := by
    dsimp only
    have hu := mark_unit z true
    have h : B (O z) (V z) (L z) = 𝟘 := by rw [omegaHaarCompletion_pair_comm,pair_signed]
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      hu,h,zero_add,zero_add,one_mul,neg_mul_neg,mul_one]
    exact ⟨rfl,rfl⟩

private theorem pair_cut_add (z : TreeZ) (c : OmegaHaarAnchorIndex) (x y : H (O z)) :
    B (O z) (L z) (R (O z) c (J (O z) x y)) =
      B (O z) (L z) (R (O z) c x) + B (O z) (L z) (R (O z) c y) := by
    rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reflection_selfAdjoint]

private theorem pair_cut_difference (z : TreeZ) (c : OmegaHaarAnchorIndex) (x y : H (O z)) :
    B (O z) (L z) (R (O z) c (D (O z) x y)) =
      B (O z) (L z) (R (O z) c x) + -B (O z) (L z) (R (O z) c y) := by
    rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reflection_selfAdjoint]

private theorem sq_gap (a b : TreeR QStar) :
    sq (a + b) + -sq (a + -b) = omegaRealTwo * (omegaRealTwo * (a*b)) := by
    change (a+b)*(a+b) + -((a + -b)*(a + -b)) = _
    have h : (a+b) + -(a + -b) = b+b := by
      rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
    have h₀ (x y u v : TreeR QStar) : x*y + -(u*v) = x*(y + -v) + (x + -u)*v := by
      rw [CRing.mul_sub,CRing.sub_mul,CRing.sub_add_sub]
    rw [h₀,h,mul_comm (b+b) (a + -b),← right_distrib,add_add_add_comm,add_neg_cancel,add_zero]
    simp only [omegaRealTwo_mul_eq_add,left_distrib,right_distrib]

def ffStoredPhaseContrast (z : TreeZ) (c : OmegaHaarAnchorIndex) : TreeR QStar :=
    F (bankRatQ TreeN.one TreeN.two) *
      (sq (B (O z) (L z) (R (O z) c (J (O z) (L z) (V z)))) +
       -sq (B (O z) (L z) (R (O z) c (D (O z) (L z) (V z)))))

theorem ff_stored_phase_existing_weight (z : TreeZ) (c : OmegaHaarAnchorIndex) :
    let k := ffAutAge true TreeN.zero
    let x := J (O z) (L z) (V z)
    let y := D (O z) (L z) (V z)
    ffStoredPhaseContrast z c = F (bankRatQ TreeN.one TreeN.two) *
      (ffDualWeight z false k (R (O z) c x) + -ffDualWeight z false k (R (O z) c y)) := rfl

theorem ff_stored_phase_contrast_product (z : TreeZ) (c : OmegaHaarAnchorIndex) :
    ffStoredPhaseContrast z c =
      omegaRealTwo *
        (B (O z) (L z) (R (O z) c (L z)) * B (O z) (L z) (R (O z) c (V z))) := by
    rw [ffStoredPhaseContrast,pair_cut_add,pair_cut_difference,sq_gap,← mul_assoc]
    have h : F (bankRatQ TreeN.one TreeN.two) * omegaRealTwo = 𝟙 := by
      have ht : omegaRealTwo = F (natCast TreeN.two : QStar) := by
        change (𝟙 + 𝟙 : TreeR QStar) = F (natCast (TreeN.one + TreeN.one) : QStar)
        rw [natCast_add,natCast_one,TreeR.ofQ_add,TreeR.ofQ_one]
      rw [ht,← TreeR.ofQ_mul,bankRat_times, natCast_one,TreeR.ofQ_one]
    rw [h,one_mul]

theorem ff_stored_phase_right_preserving (z : TreeZ) (c : OmegaHaarAnchorIndex)
    (k : TreeR QStar) (hk : R (O z) c (V z) = S (O z) k (V z)) :
    ffStoredPhaseContrast z c = 𝟘 := by
    rw [ff_stored_phase_contrast_product,hk,omegaHaarCompletion_pair_scale_right,
      pair_signed,mul_zero,mul_zero,mul_zero]

theorem ff_stored_phase_left_preserving (z : TreeZ) (c : OmegaHaarAnchorIndex)
    (k : TreeR QStar) (hk : R (O z) c (L z) = S (O z) k (L z)) :
    ffStoredPhaseContrast z c = 𝟘 := by
    have h : B (O z) (L z) (R (O z) c (V z)) = 𝟘 := by
      rw [← omegaHaarCompletion_reflection_selfAdjoint,hk,omegaHaarCompletion_pair_scale_left,
        pair_signed,mul_zero]
    rw [ff_stored_phase_contrast_product,h,mul_zero,mul_zero]

theorem ff_stored_reflection_preserves_energy (z : TreeZ) (c : OmegaHaarAnchorIndex)
    (x : H (O z)) : B (O z) (R (O z) c x) (R (O z) c x) = B (O z) x x :=
    omegaHaarCompletion_reflection_pair (O z) c x x

private theorem bankRat_posNumerator_ne_zero (a b : TreeN) :
    bankRatQ (TreeN.succ a) (TreeN.succ b) ≠ 𝟘 := by
    intro hz
    have hc := bankRat_times (TreeN.succ a) b
    rw [hz,zero_mul] at hc
    exact natCast_succ_ne_zero a hc.symm

theorem ff_stored_deep_cross_nonzero (z : TreeZ) :
    B (O z) (L z) (ffStoredMouthReflect z (V z)) ≠ 𝟘 := by
    rw [(ff_stored_mouth_read z).2,ffStoredCrossReadScalar]
    intro h
    have hq := congrArg (fun x : TreeR QStar => -x) h
    rw [neg_neg,neg_zero] at hq
    have hb := TreeR.ofQ_injective (hq.trans TreeR.ofQ_zero.symm)
    exact bankRat_posNumerator_ne_zero TreeN.two _ hb

theorem ff_stored_deep_disturbs_right_line (z : TreeZ) (k : TreeR QStar) :
    ffStoredMouthReflect z (V z) ≠ S (O z) k (V z) := by
    intro hk
    apply ff_stored_deep_cross_nonzero z
    rw [hk,omegaHaarCompletion_pair_scale_right,pair_signed,mul_zero]

private theorem stored_rescale_product (a b k : TreeN) :
    bankRatQ a (TreeN.succ b) =
      bankRatQ (a * TreeN.succ k) (TreeN.succ b * TreeN.succ k) := by
    have h : bankRatQ (TreeN.succ k) (TreeN.succ k) = 𝟙 := by
      unfold bankRatQ
      rw [mul_inv_cancel' (natCast_succ_ne_zero k)]
    calc
      _ = bankRatQ a (TreeN.succ b) * bankRatQ (TreeN.succ k) (TreeN.succ k) := by rw [h,mul_one]
      _ = _ := bankRat_mul a b (TreeN.succ k) k

theorem ff_stored_deep_exact_contrast (z : TreeZ) :
    ffStoredPhaseContrast z (ffStoredPhaseCut (O z) ffStoredMouthRoot) =
      F (bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))) := by
    rw [ff_stored_phase_contrast_product]
    change omegaRealTwo * (B (O z) (L z) (ffStoredMouthReflect z (L z)) *
      B (O z) (L z) (ffStoredMouthReflect z (V z))) = _
    rw [(ff_stored_mouth_read z).1,(ff_stored_mouth_read z).2]
    change omegaRealTwo * (-F (bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * -F (bankRatQ ((TreeN.succ TreeN.two)) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = _
    have ht : omegaRealTwo = F (natCast (TreeN.two) : QStar) := by
      change (𝟙 + 𝟙 : TreeR QStar) = F (natCast (TreeN.one + TreeN.one) : QStar)
      rw [natCast_add,natCast_one,TreeR.ofQ_add,TreeR.ofQ_one]
    rw [neg_mul_neg,ht,← TreeR.ofQ_mul,← TreeR.ofQ_mul]
    apply congrArg F
    have h₁ : bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))) * bankRatQ ((TreeN.succ TreeN.two)) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) =
      bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * (TreeN.succ TreeN.two)) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := bankRat_mul ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.succ TreeN.two)) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))
    rw [h₁,bankRat_mulInt]
    have hd : (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) = (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) := by
      change ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))
      decide +kernel
    have h₂ : bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))) =
      bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := by
      have hs := stored_rescale_product ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
      change bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))) =
        bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))) at hs
      rw [hd] at hs
      exact hs
    rw [h₂]
    have hn : TreeN.two * ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * (TreeN.succ TreeN.two)) = (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) := by
      rw [← TreeN.mul_assoc,TreeN.mul_comm (TreeN.two) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))),TreeN.mul_assoc,show TreeN.two * (TreeN.succ TreeN.two) = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) from rfl]
    rw [hn]

theorem ff_stored_deep_exact_crosstalk (z : TreeZ) :
    sq (B (O z) (L z) (ffStoredMouthReflect z (V z))) =
      F (bankRatQ ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ TreeN.two))))) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))) * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))) := by
    rw [(ff_stored_mouth_read z).2]
    change (-F (bankRatQ ((TreeN.succ TreeN.two)) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (-F (bankRatQ ((TreeN.succ TreeN.two)) ((TreeN.two * (TreeN.two * (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) = _
    rw [neg_mul_neg,← TreeR.ofQ_mul]
    exact congrArg F (bankRat_mul ((TreeN.succ TreeN.two)) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))) ((TreeN.succ TreeN.two)) ((TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))

local notation "U" => p3exRunCuts
set_option maxHeartbeats 30000

def ffStoredWordContrast (z : TreeZ) (cs : List OmegaHaarAnchorIndex) : TreeR QStar :=
    F (bankRatQ TreeN.one TreeN.two) *
      (sq (B (O z) (L z) (U (O z) cs (J (O z) (L z) (V z)))) +
       -sq (B (O z) (L z) (U (O z) cs (D (O z) (L z) (V z)))))

theorem ff_stored_word_single (z : TreeZ) (c : OmegaHaarAnchorIndex) :
    ffStoredWordContrast z [c] = ffStoredPhaseContrast z c := by
    simp only [ffStoredWordContrast,ffStoredPhaseContrast,p3exRunCuts,p3psWord,List.foldl_cons,List.foldl_nil]

theorem ff_stored_word_right_preserving (z : TreeZ) (cs : List OmegaHaarAnchorIndex)
    (k : TreeR QStar) (hk : U (O z) cs (V z) = S (O z) k (V z)) :
    ffStoredWordContrast z cs = 𝟘 := by
    have hz : B (O z) (L z) (U (O z) cs (V z)) = 𝟘 := by
      rw [hk,omegaHaarCompletion_pair_scale_right,pair_signed,mul_zero]
    unfold ffStoredWordContrast omegaHaarCompletion_difference
    rw [ff_run_add,ff_run_add,ffRunNeg,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
      hz,add_zero,neg_zero,add_zero,add_neg_cancel,mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_stored_signed_inputs
#print axioms LocalStar.Rootless.ff_stored_phase_contrast_product
#print axioms LocalStar.Rootless.ff_stored_phase_right_preserving
#print axioms LocalStar.Rootless.ff_stored_reflection_preserves_energy
#print axioms LocalStar.Rootless.ff_stored_deep_cross_nonzero
#print axioms LocalStar.Rootless.ff_stored_deep_disturbs_right_line

#print axioms LocalStar.Rootless.ff_stored_phase_left_preserving
#print axioms LocalStar.Rootless.ff_stored_deep_exact_contrast

#print axioms LocalStar.Rootless.ff_stored_signed_initial_right_scores

#print axioms LocalStar.Rootless.ff_stored_deep_exact_crosstalk

#print axioms LocalStar.Rootless.ff_stored_phase_existing_weight

#print axioms LocalStar.Rootless.ff_stored_word_single
#print axioms LocalStar.Rootless.ff_stored_word_right_preserving
