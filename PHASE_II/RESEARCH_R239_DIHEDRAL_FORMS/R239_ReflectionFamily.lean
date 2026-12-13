import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R236_RESPONSE_ORBIT.R236_ResponseOrbit
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion
import RESEARCH_R238_FORM_ORBIT.R238_FormOrbit
import RESEARCH_R238_FORM_ORBIT.R238C_TernaryForm

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def r239Reflection (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) : R174Vector o :=
  r237L o (r235Iter o n X)

def r239Form (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) : TreeR QStar :=
  omegaHaarCompletion_pair o X (r239Reflection o n Y)

theorem r239_reflection_involution (o : OmegaNode TreeN.zero) (n : TreeN) (X : R174Vector o) :
    r239Reflection o n (r239Reflection o n X) = X := by
  unfold r239Reflection
  rw [r238_reflection_iter_reverse o n (r237L o (r235Iter o n X))]
  have hl : r237L o (r237L o (r235Iter o n X)) = r235Iter o n X :=
    omegaHaarCompletion_reflection_involution o (omegaHaarWitnessBinaryIndex o) _
  rw [hl]
  exact omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) n X

theorem r239_reflection_pair (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r239Reflection o n X) (r239Reflection o n Y) = omegaHaarCompletion_pair o X Y := by
  unfold r239Reflection
  refine (omegaHaarCompletion_reflection_pair o (omegaHaarWitnessBinaryIndex o) _ _).trans ?_
  exact omegaHaarCompletion_responseIterate_pair o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) n X Y

theorem r239_form_nondegenerate (o : OmegaNode TreeN.zero) (n : TreeN) (Y : R174Vector o)
    (h : ∀ X, r239Form o n X Y = 𝟘) : Y = omegaHaarCompletion_zero o := by
  have hz : r239Reflection o n Y = omegaHaarCompletion_zero o := by
    apply omegaHaarCompletion_pair_ext o
    intro X
    exact (h X).trans (omegaHaarCompletion_pair_zero_right o X).symm
  apply omegaHaarCompletion_pair_ext o
  intro X
  have hpair := r239_reflection_pair o n X Y
  rw [hz,omegaHaarCompletion_pair_zero_right] at hpair
  exact hpair.symm.trans (omegaHaarCompletion_pair_zero_right o X).symm

theorem r239_form_injective (o : OmegaNode TreeN.zero) (m n : TreeN)
    (h : ∀ X Y, r239Form o m X Y = r239Form o n X Y) : m = n := by
  let W := r230Plane o 𝟙 𝟘
  have he : r239Reflection o m W = r239Reflection o n W := by
    apply omegaHaarCompletion_pair_ext o
    intro X
    exact h X W
  have hh := congrArg (r237L o) he
  change r237L o (r237L o (r235Iter o m W)) = r237L o (r237L o (r235Iter o n W)) at hh
  have hm : r237L o (r237L o (r235Iter o m W)) = r235Iter o m W :=
    omegaHaarCompletion_reflection_involution o (omegaHaarWitnessBinaryIndex o) _
  have hn : r237L o (r237L o (r235Iter o n W)) = r235Iter o n W :=
    omegaHaarCompletion_reflection_involution o (omegaHaarWitnessBinaryIndex o) _
  exact r236_witness_orbit_injective o m n (hm.symm.trans (hh.trans hn))

theorem r239_form_shift (o : OmegaNode TreeN.zero) (n k : TreeN) (X Y : R174Vector o) :
    r239Form o (n+(k+n)) X Y = r239Form o k (r235Iter o n X) (r235Iter o n Y) := by
  have h1 : r235Iter o (n+(k+n)) Y = r235Iter o n (r235Iter o (k+n) Y) :=
    omegaHaarCompletion_responseIterate_add o _ _ n (k+n) Y
  have h2 : r235Iter o (k+n) Y = r235Iter o k (r235Iter o n Y) :=
    omegaHaarCompletion_responseIterate_add o _ _ k n Y
  unfold r239Form r239Reflection
  rw [h1,h2,r238_reflection_iter_reverse o n (r235Iter o k (r235Iter o n Y))]
  let Z := r237L o (r235Iter o k (r235Iter o n Y))
  have hp := omegaHaarCompletion_responseIterate_pair o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) n X (r238ReverseIter o n Z)
  have hi : r235Iter o n (r238ReverseIter o n Z) = Z :=
    omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
      (omegaHaarWitnessBinaryIndex o) n Z
  change omegaHaarCompletion_pair o (r235Iter o n X) (r235Iter o n (r238ReverseIter o n Z)) = _ at hp
  rw [hi] at hp
  exact hp.symm

theorem r239_form_even (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) :
    r239Form o (n+n) X Y = r238Form o n X Y :=
  r239_form_shift o n TreeN.zero X Y

theorem r239_form_one (o : OmegaNode TreeN.zero) (X Y : R174Vector o) :
    r239Form o TreeN.one X Y = r161TwistedPair o (omegaHaarWitnessTernaryIndex o) X Y :=
  (r238C_ternary_form o X Y).symm

theorem r239_form_odd (o : OmegaNode TreeN.zero) (n : TreeN) (X Y : R174Vector o) :
    r239Form o (TreeN.succ (n+n)) X Y = r161TwistedPair o (omegaHaarWitnessTernaryIndex o)
      (r235Iter o n X) (r235Iter o n Y) := by
  have he : n+(TreeN.one+n) = TreeN.succ (n+n) := by
    change n+TreeN.succ n = TreeN.succ (n+n)
    exact TreeN.add_succ n n
  refine (congrArg (fun k => r239Form o k X Y) he.symm).trans ?_
  exact (r239_form_shift o n TreeN.one X Y).trans (r239_form_one o _ _)

theorem r239_even_ne_odd (m n : TreeN) : m+m ≠ TreeN.succ (n+n) := by
  intro h
  exact FiveSq.z_even_ne_odd (TreeZ.ofN m) (TreeZ.ofN n)
    ((FiveSq.ofN_double m).symm.trans ((congrArg TreeZ.ofN h).trans (FiveSq.ofN_double_succ n)))

theorem r239_form_classes_disjoint (o : OmegaNode TreeN.zero) (m n : TreeN) :
    ¬ (∀ X Y, r238Form o m X Y = r161TwistedPair o (omegaHaarWitnessTernaryIndex o)
      (r235Iter o n X) (r235Iter o n Y)) := by
  intro h
  apply r239_even_ne_odd m n
  apply r239_form_injective o (m+m) (TreeN.succ (n+n))
  intro X Y
  exact (r239_form_even o m X Y).trans ((h X Y).trans (r239_form_odd o n X Y).symm)

theorem r239_ternary_not_binary_orbit (o : OmegaNode TreeN.zero) (m : TreeN) :
    ¬ (∀ X Y, r238Form o m X Y = r161TwistedPair o (omegaHaarWitnessTernaryIndex o) X Y) :=
  r239_form_classes_disjoint o m TreeN.zero

theorem r239_parity_exhausts (o : OmegaNode TreeN.zero) (k : TreeN) :
    (∃ n : TreeN, ∀ X Y, r239Form o k X Y = r238Form o n X Y) ∨
    (∃ n : TreeN, ∀ X Y, r239Form o k X Y = r161TwistedPair o (omegaHaarWitnessTernaryIndex o)
      (r235Iter o n X) (r235Iter o n Y)) := by
  obtain ⟨n,h⟩ := FiveSq.tn_parity k
  cases h with
  | inl he =>
    exact Or.inl ⟨n,fun X Y => (congrArg (fun j => r239Form o j X Y) he).trans (r239_form_even o n X Y)⟩
  | inr ho =>
    exact Or.inr ⟨n,fun X Y => (congrArg (fun j => r239Form o j X Y) ho).trans (r239_form_odd o n X Y)⟩

end LocalStar.Rootless
