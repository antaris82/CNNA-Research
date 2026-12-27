import Phase3_0239.CL237ProspectiveConflict

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.JoinedStar
open LocalStar.Rootless.ContrastMemory LocalStar.Rootless.StrictChoice

namespace CNNA.SignedResponseRead

variable (p : OmegaNode TreeN.zero) (i : Child (r248Arity TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "M" => keep p i
local notation "C" => ContrastMemory.C p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "J" => ConflictDynamics.cost p i

theorem parent_read (x : H) : M (U (A (M x) (C x))) = M (U x) := by
    rw [(outputs p i x).1]
    exact first_mean p i (U x)

theorem child_read (x : H) : M (V (D (M x) (C x))) = M (V x) := by
    rw [(outputs p i x).2]
    exact second_mean p i (V x)

theorem same_budget (x : H) : E (M (U x)) + J (U x) = E (M (V x)) + J (V x) := by
    unfold ConflictDynamics.cost
    rw [split_energy,split_energy,← omegaHaarCompletion_pair_self p (U x),
        ← omegaHaarCompletion_pair_self p (V x),upper_pair,lower_pair]

def score (u v : H) := E (M (U (A u v))) + -E (M (V (D u v)))

theorem score_eq (x : H) : score p i (M x) (C x) = J (V x) + -J (U x) := by
    rw [score,parent_read,child_read]
    have h : E (M (V x)) + (J (V x) + -J (U x)) =
        E (M (V x)) + (E (M (U x)) + -E (M (V x))) := by
        rw [← add_assoc,← same_budget,add_assoc,add_neg_cancel,add_zero,
            add_left_comm,add_neg_cancel,add_zero]
    exact (add_left_cancel h).symm

theorem equal_visible_opposite :
    ∃ x z : H, M x = M z ∧ E x = E z ∧ J x = J z ∧
        𝟘 < score p i (M x) (C x) ∧ score p i (M z) (C z) < 𝟘 := by
    obtain ⟨x,z,hx,hz,he,hj,hu,hv⟩ := ProspectiveConflict.same_present_opposite_strict p i
    refine ⟨x,z,hx.trans hz.symm,he,hj,?_,?_⟩
    · rw [score_eq]
      have h := TreeR.add_lt_add_right (-J (U x)) hu
      rw [add_neg_cancel] at h
      exact h
    · rw [score_eq]
      have h := TreeR.add_lt_add_right (-J (U z)) hv
      rw [add_neg_cancel] at h
      exact h

theorem prefer_parent (x : H) :
    𝟘 < score p i (M x) (C x) ↔ J (U x) < J (V x) := by
    rw [score_eq]
    constructor
    · intro h
      have hh := TreeR.add_lt_add_right (J (U x)) h
      rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
      exact hh
    · intro h
      have hh := TreeR.add_lt_add_right (-J (U x)) h
      rw [add_neg_cancel] at hh
      exact hh

theorem prefer_child (x : H) :
    score p i (M x) (C x) < 𝟘 ↔ J (V x) < J (U x) := by
    rw [score_eq]
    constructor
    · intro h
      have hh := TreeR.add_lt_add_right (J (U x)) h
      rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
      exact hh
    · intro h
      have hh := TreeR.add_lt_add_right (-J (U x)) h
      rw [add_neg_cancel] at hh
      exact hh

theorem no_budget_score :
    ¬ ∃ decode : H → TreeR QStar → TreeR QStar → TreeR QStar, ∀ x : H,
        decode (M x) (E x) (J x) = score p i (M x) (C x) := by
    rintro ⟨decode,h⟩
    obtain ⟨x,z,hm,he,hj,hx,hz⟩ := equal_visible_opposite p i
    rw [← h,hm,he,hj,h] at hx
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hx hz)

end CNNA.SignedResponseRead
