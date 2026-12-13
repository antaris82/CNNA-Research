import Rootless_Global.G425CylinderCompletionEmbedding
import Rootless_Global.G269SectorTailBound

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderPair_neg_left (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n (fun w => -f w) g = -omegaCylinderPair q n f g := by
  unfold omegaCylinderPair
  rw [← omegaSectorWords_sum, ← omegaSectorWords_sum]
  have h : sumL (omegaSectorWords q n) (fun w => -f w * g w) = -sumL (omegaSectorWords q n) (fun w => f w * g w) := by
    rw [← sumL_neg]
    apply sumL_congr
    intro w _
    exact neg_mul _ _
  rw [h,mul_neg]

theorem omegaCylinderPair_neg_right (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n f (fun w => -g w) = -omegaCylinderPair q n f g := by
  rw [omegaCylinderPair_comm q n f _,omegaCylinderPair_neg_left,omegaCylinderPair_comm q n g f]

theorem omegaCylinderPair_sub_self (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n (fun w => f w + -g w) (fun w => f w + -g w) =
      omegaCylinderPair q n f f + -omegaCylinderPair q n f g + -omegaCylinderPair q n f g + omegaCylinderPair q n g g := by
  rw [omegaCylinderPair_add_left,omegaCylinderPair_add_right q n f f (fun w => -g w),
    omegaCylinderPair_neg_left q n g (fun w => f w + -g w),omegaCylinderPair_add_right q n g f (fun w => -g w),
    omegaCylinderPair_neg_right q n f g,omegaCylinderPair_neg_right q n g g,omegaCylinderPair_comm q n g f,
    neg_add,neg_neg,← add_assoc]

theorem omegaCylinderOldWord_empty {α : Type} (k : TreeN) :
    omegaCylinderOldWord k ([] : Word α) = [] := by
  cases k <;> rfl

theorem omegaCylinderOldWord_exactDepth {α : Type} (n k : TreeN) (w : Word α)
    (h : Word.depth w = k+n) : Word.depth (omegaCylinderOldWord k w) = n := by
  induction k generalizing w with
  | nil => exact h
  | cons c k ih =>
    cases c
    cases w with
    | nil => cases h
    | cons d w =>
      apply ih w
      exact congrArg (fun t : TreeN => match t with | [] => [] | _ :: s => s) h

theorem omegaCylinderLiftMany_oldWord {q : TreeN} (k : TreeN) (f : Word (Child q) → QStar) (w : Word (Child q)) :
    omegaCylinderLiftMany k f w = f (omegaCylinderOldWord k w) := by
  induction k generalizing w with
  | nil => rfl
  | cons c k ih =>
    cases c
    cases w with
    | nil =>
      change omegaCylinderLiftMany k f [] = f []
      rw [ih,omegaCylinderOldWord_empty]
    | cons d w => exact ih w

def omegaPotentialCylinderCode (q n : TreeN) (axis : TreeN) (root : OmegaNode axis) (U : OmegaNode axis → QStar) : OmegaFiniteCylinderCode q :=
  ⟨n,fun w => U (omegaSelectedWordNode axis root w.val)⟩

theorem omegaPotentialCylinderPair_difference (q n k : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (axis : TreeN) (root : OmegaNode axis) (U : OmegaNode axis → QStar) :
    (omegaHaarWeightedForm q hq).sq ((omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root U)).sub
      (omegaCylinderCodePot hq (omegaPotentialCylinderCode q (k+n) axis root U))) =
      omegaSectorCylinderTraceDifferenceEnergy q axis root U n k := by
  let C := omegaPotentialCylinderCode q n axis root U
  let D := omegaPotentialCylinderCode q (k+n) axis root U
  let f := omegaFiniteCylinderAt C k
  let g := omegaFiniteCylinderAt D TreeN.zero
  let Q := omegaHaarWeightedForm q hq
  change Q.sq ((omegaCylinderCodePot hq C).sub (omegaCylinderCodePot hq D)) = _
  rw [Q.sq_sub]
  change omegaHaarWeightedPair _ _ + -omegaHaarWeightedPair _ _ + -omegaHaarWeightedPair _ _ + omegaHaarWeightedPair _ _ = _
  rw [omegaCylinderCodePot_pair hq C C,omegaCylinderCodePot_pair hq C D,omegaCylinderCodePot_pair hq D D]
  have hCC : omegaFiniteCylinderPair C C = omegaCylinderPair q (k+n) f f := omegaFiniteCylinderPair_common hq C C k k rfl
  have hCD : omegaFiniteCylinderPair C D = omegaCylinderPair q (k+n) f g := omegaFiniteCylinderPair_common hq C D k TreeN.zero rfl
  have hDD : omegaFiniteCylinderPair D D = omegaCylinderPair q (k+n) g g := omegaFiniteCylinderPair_common hq D D TreeN.zero TreeN.zero rfl
  rw [hCC,hCD,hDD,← omegaCylinderPair_sub_self]
  unfold omegaSectorCylinderTraceDifferenceEnergy omegaCylinderPair
  congr 1
  rw [← omegaSectorWords_sum, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w hw
  have hd := omegaSectorWords_depth q (k+n) w hw
  have hf : f w = U (omegaSelectedWordNode axis root (omegaCylinderOldWord k w)) := by
    change omegaCylinderLiftMany k (omegaCylinderLevelExtend q n C.data) w = _
    rw [omegaCylinderLiftMany_oldWord]
    have hdOld := omegaCylinderOldWord_exactDepth n k w hd
    unfold omegaCylinderLevelExtend
    rw [dite_eq_left hdOld] <;> rfl
  have hg : g w = U (omegaSelectedWordNode axis root w) := by
    change omegaCylinderLevelExtend q (k+n) D.data w = _
    unfold omegaCylinderLevelExtend
    rw [dite_eq_left hd] <;> rfl
  show (f w + -g w) * (f w + -g w) = _
  rw [hf,hg] <;> rfl

theorem omegaSectorCylinderWeight_decay (b n : TreeN) :
    omegaSectorCylinderWeight (TreeN.succ b) n = omegaNoteDecay b n := by
  induction n with
  | nil => exact inv_one
  | cons c n ih =>
    cases c
    change inv (natCast (TreeN.succ b) * omegaWordLevelCount (TreeN.succ b) n) = inv (omegaNoteArity b) * omegaNoteDecay b n
    rw [inv_mul_distrib (ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ b)))
      (ne_zero_of_pos (omegaCylinderLevelCount_pos (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b))))]
    change inv (omegaNoteArity b) * omegaSectorCylinderWeight (TreeN.succ b) n = _
    rw [ih]

def omegaCylinderTraceModulus (C : QStar) (k : TreeN) : TreeN :=
  epsIndex (eps (K := QStar) (k+k) * inv (C + 𝟙))

theorem omegaCylinderTraceModulus_bound (C : QStar) (hC : 𝟘 ≤ C) (k n : TreeN)
    (hn : TreeN.PathLE (omegaCylinderTraceModulus C k) n) :
    C * eps n ≤ eps k * eps k := by
  have hp : (𝟘 : QStar) < C + 𝟙 := TOField.lt_of_lt_of_le zero_lt_one (by
    have h := add_le_add_right (𝟙 : QStar) hC
    rw [zero_add] at h
    exact h)
  have hδ := mul_pos (eps_pos (K := QStar) (k+k)) (inv_pos hp)
  have h := le_trans (eps_le_eps (K := QStar) hn) (le_of_lt (eps_epsIndex_lt hδ))
  have hh := mul_le_mul_of_nonneg_left (le_of_lt hp) h
  rw [mul_left_comm (C+𝟙),mul_inv_self (ne_zero_of_pos hp),mul_one,eps_add k k] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (eps_nonneg n) (le_add_of_nonneg_right (x := C) zero_le_one)) hh

def omegaPotentialCylinderTraceMC (b : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    MC (omegaHaarWeightedForm (TreeN.succ (TreeN.succ b)) (natCast_pos (TreeN.zero_lt_succ _))) := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let C := inv (natCast q + -(𝟙 : QStar)) * M
  have hC : 𝟘 ≤ C := mul_nonneg (le_of_lt (inv_pos hp)) h0
  refine ⟨fun n => omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root U),omegaCylinderTraceModulus C,?_⟩
  intro k i j hi hj
  have aux : ∀ n m, TreeN.PathLE (omegaCylinderTraceModulus C k) n →
      (omegaHaarWeightedForm q hq).sq ((omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root U)).sub
        (omegaCylinderCodePot hq (omegaPotentialCylinderCode q (m+n) axis root U))) ≤ eps k * eps k := by
    intro n m hn
    rw [omegaPotentialCylinderPair_difference q n m hq]
    apply le_trans (omegaSectorCylinderTraceDifference_geometric_bound q hq hp axis root U M hM h0 n m)
    change (omegaSectorCylinderWeight q n * inv (natCast q + -𝟙)) * M ≤ _
    rw [mul_assoc, mul_comm (omegaSectorCylinderWeight q n) (inv (natCast q + -𝟙) * M), show omegaSectorCylinderWeight q n = omegaNoteDecay (TreeN.succ b) n from omegaSectorCylinderWeight_decay _ _]
    exact le_trans (mul_le_mul_of_nonneg_left hC (omegaNoteBranching_decay_le_eps b n)) (omegaCylinderTraceModulus_bound C hC k n hn)
  cases TreeN.le_or_lt i j with
  | inl hij =>
    obtain ⟨m,hm⟩ := TreeN.exists_of_le hij
    subst j
    rw [TreeN.add_comm i m]
    exact aux i m hi
  | inr hji =>
    obtain ⟨m,hm⟩ := TreeN.exists_of_le (TreeN.le_of_lt hji)
    subst i
    rw [TreeN.add_comm j m, (omegaHaarWeightedForm q hq).sq_sub_comm]
    exact aux j m hj

def omegaPotentialCylinderTrace (b : TreeN) (axis : TreeN) (root : OmegaNode axis)
    (U : OmegaNode axis → QStar) (M : QStar) (hM : omegaEnergyBound axis U M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    OmegaHaarCompletion (TreeN.succ (TreeN.succ b)) (natCast_pos (TreeN.zero_lt_succ _)) :=
  cls (omegaPotentialCylinderTraceMC b axis root U M hM h0 hp)

end Rootless
end LocalStar
