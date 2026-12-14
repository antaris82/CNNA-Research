import BoundaryTopology.BinaryEncoding

open TreeN ListOps Word CSR CRing TOField TreeR

namespace Ray

variable {α K : Type} [DecidableEq α] [TwoLetters α] [TOField K]

theorem ew_loc_ray_first_not_factor :
    ¬ ∃ f : TreeR K → α, ∀ r : Ray α, f (encode (K := K) r) = r TreeN.zero := by
    intro h
    obtain ⟨f,hf⟩ := h
    obtain ⟨hn,he⟩ := encode_not_injective (α := α) (K := K)
    exact hn ((hf rayA).symm.trans ((congrArg f he).trans (hf rayB)))

theorem ew_loc_ray_cylinder_overlap :
    ∃ r s : Ray α,
      Cyl [TwoLetters.l0] r ∧ Cyl [TwoLetters.l1] s ∧
      ¬ Cyl [TwoLetters.l0] s ∧ encode (K := K) r = encode s := by
    obtain ⟨hn,he⟩ := encode_not_injective (α := α) (K := K)
    refine ⟨rayA,rayB,?_,?_,?_,he⟩
    · change [rayA (α := α) TreeN.zero] = [TwoLetters.l0]
      rw [rayA_zero]
    · change [rayB (α := α) TreeN.zero] = [TwoLetters.l1]
      rw [rayB_zero]
    · intro h
      change [rayB (α := α) TreeN.zero] = [TwoLetters.l0] at h
      rw [rayB_zero] at h
      injection h with h'
      exact TwoLetters.ne h'.symm

theorem ew_loc_ray_cylinder_not_pullback :
    ¬ ∃ R : TreeR K → Prop,
      ∀ r : Ray α, Cyl [TwoLetters.l0] r ↔ R (encode (K := K) r) := by
    intro h
    obtain ⟨R,hR⟩ := h
    obtain ⟨r,s,hr,_,hs,he⟩ := ew_loc_ray_cylinder_overlap (α := α) (K := K)
    have h' := (hR r).mp hr
    rw [he] at h'
    exact hs ((hR s).mpr h')

end Ray
