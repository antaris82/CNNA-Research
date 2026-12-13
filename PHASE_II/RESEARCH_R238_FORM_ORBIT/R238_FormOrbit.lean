import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R236_RESPONSE_ORBIT.R236_ResponseOrbit
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r238ReverseIter (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_responseIterate o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o)

theorem r238_reflection_step_reverse (o : OmegaNode TreeN.zero) (X : R174Vector o) :
    r237L o (r234T o X) = r234Reverse o (r237L o X) := by
  unfold r234T r234Reverse r237L omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_involution,omegaHaarCompletion_reflection_involution]

theorem r238_reflection_iter_reverse (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) :
    r237L o (r235Iter o n X) = r238ReverseIter o n (r237L o X) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change r237L o (r234T o (r235Iter o n X)) = r234Reverse o (r238ReverseIter o n (r237L o X))
    exact (r238_reflection_step_reverse o _).trans (congrArg (r234Reverse o) ih)

def r238Form (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) : TreeR QStar :=
  r237g o (r235Iter o n X) (r235Iter o n Y)

def r238FormReflection (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) : R174Vector o :=
  r238ReverseIter o n (r237L o (r235Iter o n X))

theorem r238_form_pair (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) :
    r238Form o n X Y = omegaHaarCompletion_pair o X (r238FormReflection o n Y) := by
  unfold r238Form r238FormReflection r237g r161TwistedPair
  have h := omegaHaarCompletion_responseIterate_pair o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) n X (r238ReverseIter o n (r237L o (r235Iter o n Y)))
  have he : r235Iter o n (r238ReverseIter o n (r237L o (r235Iter o n Y))) = r237L o (r235Iter o n Y) :=
    omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
      (omegaHaarWitnessBinaryIndex o) n _
  change omegaHaarCompletion_pair o (r235Iter o n X)
    (r235Iter o n (r238ReverseIter o n (r237L o (r235Iter o n Y)))) = _ at h
  rw [he] at h
  exact h

theorem r238_form_reflection_involution (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) :
    r238FormReflection o n (r238FormReflection o n X) = X := by
  unfold r238FormReflection
  have h := omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
    (omegaHaarWitnessBinaryIndex o) n (r237L o (r235Iter o n X))
  change r235Iter o n (r238ReverseIter o n (r237L o (r235Iter o n X))) = _ at h
  rw [h]
  have hl : r237L o (r237L o (r235Iter o n X)) = r235Iter o n X :=
    omegaHaarCompletion_reflection_involution o (omegaHaarWitnessBinaryIndex o) _
  rw [hl]
  exact omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) n X

theorem r238_iter_zero (o : OmegaNode TreeN.zero) (n : TreeN) :
    r235Iter o n (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change r234T o (r235Iter o n (omegaHaarCompletion_zero o)) = _
    rw [ih,r234_T_zero]

theorem r238_form_nondegenerate (o : OmegaNode TreeN.zero) (n : TreeN) (Y : R174Vector o)
    (h : ∀ X, r238Form o n X Y = 𝟘) : Y = omegaHaarCompletion_zero o := by
  have hz : r235Iter o n Y = omegaHaarCompletion_zero o := by
    apply r161TwistedPair_nondegenerate o (omegaHaarWitnessBinaryIndex o)
    intro X
    have he := h (r238ReverseIter o n X)
    unfold r238Form at he
    have hx : r235Iter o n (r238ReverseIter o n X) = X :=
      omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
        (omegaHaarWitnessBinaryIndex o) n X
    rw [hx] at he
    exact he
  have hzero := r238_iter_zero o n
  exact r236_iter_injective o n Y _ (hz.trans hzero.symm)

theorem r238_form_no_return (o : OmegaNode TreeN.zero) (n : TreeN) :
    ¬ (∀ X Y, r238Form o (TreeN.succ n) X Y = r238Form o TreeN.zero X Y) := by
  intro h
  let k := TreeN.succ n
  let W := r230Plane o 𝟙 𝟘
  have hw : r237L o W = W := by
    unfold W
    rw [r237_L_plane,neg_zero]
  have hm : r238FormReflection o k W = W := by
    apply omegaHaarCompletion_pair_ext o
    intro X
    refine (r238_form_pair o k X W).symm.trans ?_
    refine (h X W).trans ?_
    change omegaHaarCompletion_pair o X (r237L o W) = _
    rw [hw]
  have hr : r238ReverseIter o k (r238ReverseIter o k W) = W := by
    unfold r238FormReflection at hm
    rw [r238_reflection_iter_reverse,hw] at hm
    exact hm
  have h1 := congrArg (r235Iter o k) hr
  have hi := omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
    (omegaHaarWitnessBinaryIndex o) k (r238ReverseIter o k W)
  have hi' : r235Iter o k (r238ReverseIter o k W) = W :=
    omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) k W
  change r235Iter o k (r238ReverseIter o k (r238ReverseIter o k W)) = _ at hi
  have he : r238ReverseIter o k W = r235Iter o k W := hi.symm.trans h1
  have hd : r235Iter o (k+k) W = W :=
    (omegaHaarCompletion_responseIterate_add o _ _ k k W).trans
      ((congrArg (r235Iter o k) he.symm).trans hi')
  exact r235_response_witness_no_return o (n+k) hd

theorem r238_form_shift (o : OmegaNode TreeN.zero) (m k : TreeN) (X Y : R174Vector o) :
    r238Form o (k+m) X Y = r238Form o k (r235Iter o m X) (r235Iter o m Y) := by
  unfold r238Form
  have hx : r235Iter o (k+m) X = r235Iter o k (r235Iter o m X) :=
    omegaHaarCompletion_responseIterate_add o _ _ k m X
  have hy : r235Iter o (k+m) Y = r235Iter o k (r235Iter o m Y) :=
    omegaHaarCompletion_responseIterate_add o _ _ k m Y
  rw [hx,hy]

theorem r238_form_cancel_prefix (o : OmegaNode TreeN.zero) (m k : TreeN)
    (h : ∀ X Y, r238Form o m X Y = r238Form o (m+k) X Y) : k = TreeN.zero := by
  cases k with
  | nil => rfl
  | cons u k =>
    cases u
    exfalso
    apply r238_form_no_return o k
    intro X Y
    have he := h (r238ReverseIter o m X) (r238ReverseIter o m Y)
    have hc : m + (UnitChild.only :: k) = TreeN.succ k + m := TreeN.add_comm _ _
    rw [hc,r238_form_shift] at he
    have hx : r235Iter o m (r238ReverseIter o m X) = X := omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) m X
    have hy : r235Iter o m (r238ReverseIter o m Y) = Y := omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) m Y
    unfold r238Form at he
    rw [hx,hy] at he
    exact he.symm

theorem r238_form_orbit_injective (o : OmegaNode TreeN.zero) (m n : TreeN)
    (h : ∀ X Y, r238Form o m X Y = r238Form o n X Y) : m = n := by
  cases TreeN.le_total m n with
  | inl hle =>
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
    have hz := r238_form_cancel_prefix o m k (fun X Y => (h X Y).trans (congrArg (fun j => r238Form o j X Y) hk))
    exact ((hk.trans (congrArg (fun j : TreeN => m+j) hz)).trans (TreeN.add_zero m)).symm
  | inr hle =>
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
    have hz := r238_form_cancel_prefix o n k (fun X Y => (h X Y).symm.trans (congrArg (fun j => r238Form o j X Y) hk))
    exact (hk.trans (congrArg (fun j : TreeN => n+j) hz)).trans (TreeN.add_zero n)

theorem r238_power_add (m n : TreeN) :
    r235Powers (m+n) = r173RotationMul (r235Powers m) (r235Powers n) := by
  induction m with
  | nil =>
    change r235Powers n = r173RotationMul r173RotationOne (r235Powers n)
    rw [r173Rotation_mul_comm r173RotationOne (r235Powers n),r173Rotation_mul_one]
  | cons u m ih =>
    cases u
    change r235Powers (TreeN.succ (m+n)) = r173RotationMul (r235Powers (TreeN.succ m)) (r235Powers n)
    rw [r235_power_succ (m+n),r235_power_succ m,ih,r173Rotation_mul_assoc]

theorem r238_form_witness_double_cos (o : OmegaNode TreeN.zero) (n : TreeN) :
    r238Form o n (r230Plane o 𝟙 𝟘) (r230Plane o 𝟙 𝟘) = (r235Powers (n+n)).1 := by
  unfold r238Form
  rw [r235_iter_plane_witness,r237_twisted_plane]
  exact (congrArg Prod.fst (r238_power_add n n)).symm

theorem r238_form_witness_no_return (o : OmegaNode TreeN.zero) (n : TreeN) :
    r238Form o (TreeN.succ n) (r230Plane o 𝟙 𝟘) (r230Plane o 𝟙 𝟘) ≠ 𝟙 := by
  intro h
  have he := (r238_form_witness_double_cos o (TreeN.succ n)).symm.trans h
  exact r235_positive_power_cos_ne_one (n+TreeN.succ n) he

end LocalStar.Rootless
