import Rootless_Global.G441ShiftedHaarBoundaryData

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderCodePot_sq_difference_at {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) (k l : TreeN) (h : k+C.depth = l+D.depth) :
    (omegaHaarWeightedForm q hq).sq ((omegaCylinderCodePot hq C).sub (omegaCylinderCodePot hq D)) =
      omegaCylinderPair q (k+C.depth) (fun w => omegaFiniteCylinderAt C k w + -omegaFiniteCylinderAt D l w)
        (fun w => omegaFiniteCylinderAt C k w + -omegaFiniteCylinderAt D l w) := by
  let Q := omegaHaarWeightedForm q hq
  let f := omegaFiniteCylinderAt C k
  let g := omegaFiniteCylinderAt D l
  change Q.sq ((omegaCylinderCodePot hq C).sub (omegaCylinderCodePot hq D)) = _
  rw [Q.sq_sub]
  change omegaHaarWeightedPair _ _ + -omegaHaarWeightedPair _ _ + -omegaHaarWeightedPair _ _ + omegaHaarWeightedPair _ _ = _
  rw [omegaCylinderCodePot_pair hq C C,omegaCylinderCodePot_pair hq C D,omegaCylinderCodePot_pair hq D D]
  have hCC : omegaFiniteCylinderPair C C = omegaCylinderPair q (k+C.depth) f f := omegaFiniteCylinderPair_common hq C C k k rfl
  have hCD : omegaFiniteCylinderPair C D = omegaCylinderPair q (k+C.depth) f g := omegaFiniteCylinderPair_common hq C D k l h
  have hDD : omegaFiniteCylinderPair D D = omegaCylinderPair q (k+C.depth) g g := by
    calc
      _ = omegaCylinderPair q (l+D.depth) g g := omegaFiniteCylinderPair_common hq D D l l rfl
      _ = omegaCylinderPair q (k+C.depth) g g := congrArg (fun n => omegaCylinderPair q n g g) h.symm
  rw [hCC,hCD,hDD,← omegaCylinderPair_sub_self q (k+C.depth) f g]

theorem omegaCylinderPair_scale (q n : TreeN) (a b : QStar) (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n (fun w => a * f w) (fun w => b * g w) = (a*b) * omegaCylinderPair q n f g := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_congr q n _ (fun w => (a*b)*(f w*g w)) (fun w => mul_mul_mul_comm a (f w) b (g w)),
    omegaWordLevelSum_mul_left q n (a*b),mul_left_comm (omegaSectorCylinderWeight q n) (a*b)]

theorem omegaShiftedHaarMode_boundary_error_sq (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ b))) (A : TreeN → QStar) (k : TreeN)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ b)) :
    (omegaHaarWeightedForm (TreeN.succ b) hq).sq
      ((omegaCylinderCodePot hq (omegaPotentialCylinderCode (TreeN.succ b) (k+TreeN.succ (Word.depth u)) TreeN.zero root
        (omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A))).sub
        (omegaCylinderCodePot hq (omegaHaarBlockCode u A))) =
      (omegaNoteDecay b (TreeN.succ k) * omegaNoteDecay b (TreeN.succ k)) *
        omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode u A) := by
  let q := TreeN.succ b
  let C := omegaHaarBlockCode u A
  let U := omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root u) A
  let n := k+C.depth
  let D := omegaPotentialCylinderCode q n TreeN.zero root U
  let f := omegaFiniteCylinderAt C k
  let r := omegaNoteDecay b (TreeN.succ k)
  change (omegaHaarWeightedForm q hq).sq ((omegaCylinderCodePot hq D).sub (omegaCylinderCodePot hq C)) = _
  rw [omegaCylinderCodePot_sq_difference_at hq D C TreeN.zero k rfl]
  change omegaCylinderPair q n (fun w => omegaFiniteCylinderAt D TreeN.zero w + -f w)
    (fun w => omegaFiniteCylinderAt D TreeN.zero w + -f w) = _
  have he : ∀ w, Word.depth w = n → omegaFiniteCylinderAt D TreeN.zero w + -f w = (-r)*f w := by
    intro w hw
    change omegaCylinderLevelExtend q n (omegaCylinderLevelRestrict q n (fun w => U (omegaSelectedWordNode TreeN.zero root w))) w + -f w = _
    rw [omegaCylinderLevelExtend_restrict_at q n _ w hw]
    have hu : U (omegaSelectedWordNode TreeN.zero root w) = f w * (𝟙 + -r) :=
      omegaShiftedHaarMode_boundary_level b root u A k w hw
    rw [hu,left_distrib,mul_one,add_comm (f w) (f w * -r),add_assoc (f w * -r) (f w) (-f w),add_neg_cancel,add_zero,mul_comm (f w) (-r)]
  rw [omegaCylinderPair_eq_of_level q n _ _ _ _ he he,omegaCylinderPair_scale q n (-r) (-r) f f,neg_mul_neg]
  rw [omegaFiniteCylinderPair_common hq C C k k rfl] <;> rfl

theorem omegaShiftedHaarMode_trace_block (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A) M)
    (h0 : 𝟘 ≤ M) (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b TreeN.zero root (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A) M hM h0 hp =
      omegaFiniteCylinderEmbed _ (natCast_pos (TreeN.zero_lt_succ _)) (Quot.mk _ (omegaHaarBlockCode u A)) := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let Q := omegaHaarWeightedForm q hq
  let C := omegaHaarBlockCode u A
  let U := omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A
  let X := omegaPotentialCylinderTraceMC b TreeN.zero root U M hM h0 hp
  let Y := MC.const Q (omegaCylinderCodePot hq C)
  let P := omegaFiniteCylinderPair C C
  have hP : 𝟘 ≤ P := by
    change 𝟘 ≤ omegaFiniteCylinderPair C C
    rw [omegaFiniteCylinderPair_self hq]
    exact omegaCylinderLevelPair_nonneg q C.depth hq C.data
  change cls X = cls Y
  apply (cls_eq_iff X Y).mpr
  intro k
  let m := omegaCylinderTraceModulus P k
  refine ⟨C.depth+m,?_⟩
  intro n hn
  obtain ⟨l,hl⟩ := TreeN.exists_of_le hn
  have he : n = (m+l)+C.depth := by
    rw [hl,TreeN.add_assoc C.depth m l,TreeN.add_comm C.depth (m+l)]
  subst he
  change Q.sq ((omegaCylinderCodePot hq (omegaPotentialCylinderCode q ((m+l)+C.depth) TreeN.zero root U)).sub (omegaCylinderCodePot hq C)) ≤ eps k * eps k
  rw [show Q.sq ((omegaCylinderCodePot hq (omegaPotentialCylinderCode q ((m+l)+C.depth) TreeN.zero root U)).sub (omegaCylinderCodePot hq C)) =
    (omegaNoteDecay (TreeN.succ b) (TreeN.succ (m+l)) * omegaNoteDecay (TreeN.succ b) (TreeN.succ (m+l))) * P from
    omegaShiftedHaarMode_boundary_error_sq (TreeN.succ b) root u A (m+l) hq]
  let r := omegaNoteDecay (TreeN.succ b) (TreeN.succ (m+l))
  have hr : 𝟘 ≤ r := omegaNoteDecay_nonneg _ _
  have hrε : r ≤ eps (m+l) := le_trans (omegaNoteBranching_decay_le_eps b (TreeN.succ (m+l)))
    (eps_le_eps (TreeN.le_of_lt (TreeN.lt_succ_self (m+l))))
  have hr1 : r ≤ 𝟙 := le_trans hrε (eps_le_one (m+l))
  have hrsq : r*r ≤ eps (m+l) := by
    have h := mul_le_mul_of_nonneg_left hr hr1
    rw [mul_one] at h
    exact le_trans h hrε
  refine le_trans (mul_le_mul_of_nonneg_right hP hrsq) ?_
  rw [mul_comm (eps (m+l)) P]
  exact omegaCylinderTraceModulus_bound P hP k (m+l) (TreeN.le_add m l)

theorem omegaShiftedHaarMode_trace_norm (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A) M)
    (h0 : 𝟘 ≤ M) (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    cnorm2 (omegaPotentialCylinderTrace b TreeN.zero root (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A) M hM h0 hp) =
      TreeR.ofQ (omegaSectorCylinderWeight (TreeN.succ (TreeN.succ b)) (TreeN.succ (Word.depth u)) * omegaBalancedAmplitudeNorm (TreeN.succ b) A) := by
  rw [omegaShiftedHaarMode_trace_block b root u A M hM h0 hp]
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let C : OmegaFiniteCylinderQuotient q := Quot.mk _ (omegaHaarBlockCode u A)
  change cpair (omegaFiniteCylinderEmbed q hq C) (omegaFiniteCylinderEmbed q hq C) = _
  rw [omegaFiniteCylinderEmbed_pair q hq C C]
  change TreeR.ofQ (omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode u A)) = _
  rw [omegaHaarBlockCode_pair_same hq u A A] <;> rfl

end Rootless
end LocalStar
