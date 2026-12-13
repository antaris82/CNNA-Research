import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R236_RESPONSE_ORBIT.R236_ResponseOrbit
import RESEARCH_R237_GENESIS_DYNAMICS.R237_SplitMotion
import RESEARCH_R238_FORM_ORBIT.R238_FormOrbit
import RESEARCH_R239_DIHEDRAL_FORMS.R239_ReflectionFamily

set_option maxHeartbeats 10000000

-- R239C: no reflection L T^m of the family equals a response rotation T^n
-- (nonnegative-exponent part of the dihedral normal-form uniqueness).
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r239C_neg_one_ne_one : (-𝟙 : TreeR QStar) ≠ 𝟙 := by
  intro hc
  have h2 : (𝟙 : TreeR QStar) + 𝟙 = 𝟘 := by
    have e := congrArg (fun z : TreeR QStar => z + 𝟙) hc
    change -𝟙 + 𝟙 = 𝟙 + 𝟙 at e
    rw [neg_add_cancel] at e
    exact e.symm
  have h3 := r166Half_double (𝟙 : TreeR QStar)
  rw [h2, mul_zero] at h3
  exact zero_ne_one h3

theorem r239C_reflection_not_rotation (o : OmegaNode TreeN.zero) (k : TreeN) :
    ¬ (∀ X : R174Vector o, r237L o X = r235Iter o k X) := by
  intro h
  have hW : r235Iter o k (r230Plane o 𝟙 𝟘) = r230Plane o 𝟙 𝟘 := by
    rw [← h, r237_L_plane, neg_zero]
  have hk : k = TreeN.zero := r236_witness_cancel_prefix o TreeN.zero k (by exact hW.symm)
  subst hk
  have hV : r230Plane o 𝟘 (-𝟙) = r230Plane o 𝟘 𝟙 := by
    have e := h (r230Plane o 𝟘 𝟙)
    rw [r237_L_plane] at e
    exact e
  exact r239C_neg_one_ne_one (r230_plane_injective o _ _ _ _ hV).2

theorem r239C_family_not_rotation (o : OmegaNode TreeN.zero) (m n : TreeN) :
    ¬ (∀ X : R174Vector o, r239Reflection o m X = r235Iter o n X) := by
  intro h
  have hW := h (r230Plane o 𝟙 𝟘)
  unfold r239Reflection at hW
  rw [r238_reflection_iter_reverse, r237_L_plane, neg_zero] at hW
  have hinv : r235Iter o m (r238ReverseIter o m (r230Plane o 𝟙 𝟘)) = r230Plane o 𝟙 𝟘 :=
    omegaHaarCompletion_responseIterate_inverse o (omegaHaarWitnessTernaryIndex o)
      (omegaHaarWitnessBinaryIndex o) m _
  rw [hW] at hinv
  have ha := omegaHaarCompletion_responseIterate_add o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) m n (r230Plane o 𝟙 𝟘)
  have hmn' : r235Iter o (m+n) (r230Plane o 𝟙 𝟘) = r230Plane o 𝟙 𝟘 := ha.trans hinv
  have hmn : m + n = TreeN.zero := r236_witness_cancel_prefix o TreeN.zero (m+n) (by exact hmn'.symm)
  have hm := TreeN.eq_zero_of_add_eq_zero_left hmn
  have hn := TreeN.eq_zero_of_add_eq_zero_right hmn
  subst hm
  subst hn
  apply r239C_reflection_not_rotation o TreeN.zero
  intro X
  exact h X

end LocalStar.Rootless
