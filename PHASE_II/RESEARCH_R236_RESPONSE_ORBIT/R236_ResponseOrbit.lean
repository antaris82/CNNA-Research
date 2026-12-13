import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r236_iter_injective (o : OmegaNode TreeN.zero) (n : TreeN)
    (X Y : R174Vector o) (h : r235Iter o n X = r235Iter o n Y) : X = Y := by
  let a := omegaHaarWitnessBinaryIndex o
  let d := omegaHaarWitnessTernaryIndex o
  have hx := omegaHaarCompletion_responseIterate_inverse o a d n X
  have hy := omegaHaarCompletion_responseIterate_inverse o a d n Y
  exact hx.symm.trans ((congrArg (omegaHaarCompletion_responseIterate o d a n) h).trans hy)

theorem r236_witness_cancel_prefix (o : OmegaNode TreeN.zero) (m k : TreeN)
    (h : r235Iter o m (r230Plane o 𝟙 𝟘) = r235Iter o (m+k) (r230Plane o 𝟙 𝟘)) :
    k = TreeN.zero := by
  have ha := omegaHaarCompletion_responseIterate_add o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) m k (r230Plane o 𝟙 𝟘)
  have he := r236_iter_injective o m _ _ (h.trans ha)
  cases k with
  | nil => rfl
  | cons u k =>
    cases u
    exact False.elim (r235_response_witness_no_return o k he.symm)

theorem r236_witness_orbit_injective (o : OmegaNode TreeN.zero) (m n : TreeN)
    (h : r235Iter o m (r230Plane o 𝟙 𝟘) = r235Iter o n (r230Plane o 𝟙 𝟘)) : m = n := by
  cases TreeN.le_total m n with
  | inl hle =>
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
    have he := h.trans (congrArg (fun j => r235Iter o j (r230Plane o 𝟙 𝟘)) hk)
    have hz := r236_witness_cancel_prefix o m k he
    exact ((hk.trans (congrArg (fun j : TreeN => m+j) hz)).trans (TreeN.add_zero m)).symm
  | inr hle =>
    obtain ⟨k,hk⟩ := TreeN.exists_of_le hle
    have he := h.symm.trans (congrArg (fun j => r235Iter o j (r230Plane o 𝟙 𝟘)) hk)
    have hz := r236_witness_cancel_prefix o n k he
    exact (hk.trans (congrArg (fun j : TreeN => n+j) hz)).trans (TreeN.add_zero n)

theorem r236_iter_pair_lag (o : OmegaNode TreeN.zero) (m k : TreeN) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r235Iter o m X) (r235Iter o (m+k) Y) =
      omegaHaarCompletion_pair o X (r235Iter o k Y) := by
  have he := omegaHaarCompletion_responseIterate_add o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) m k Y
  exact (congrArg (omegaHaarCompletion_pair o (r235Iter o m X)) he).trans
    (omegaHaarCompletion_responseIterate_pair o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) m X (r235Iter o k Y))

end LocalStar.Rootless
