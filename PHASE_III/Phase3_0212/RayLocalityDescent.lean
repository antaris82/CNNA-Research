import BoundaryTopology.BinaryEncoding
-- CL-97 (claim 3ae70f3a29d54e1f84b0315e8a21f7f4): accepted candidate RayLocalityDescent.lean, body verbatim.

/-!
# CL-97 (Paper E, EW-L2): native disjoint cylinders need not descend through `Ray.encode`

`Ray.encode : Ray α → TreeR K` is the existing *explicitly labelled extra* binary encoding (two
chosen letters `l0 ≠ l1`, ordered field `K`); it is not a derived physical geometry. The two
first-letter cylinders are clopen and disjoint in the prefix topology, yet their encoded images
meet (the existing two-expansion witness `encode_not_injective`). Hence:

* `ew_loc_ray_first_not_factor`: no function `TreeR K → α` recovers the first letter;
* `ew_loc_ray_cylinder_overlap`: explicit rays in the two disjoint cylinders with equal codes;
* `ew_loc_ray_cylinder_not_pullback`: no predicate on `TreeR K` (arbitrary, not necessarily
  continuous or decidable) has `Cyl [l0]` as its pullback;
* `ew_loc_ray_cylinders_disjoint_clopen`: the two first-letter cylinders are disjoint and both
  `Cyl [l0]` and its complement are prefix-open (reuse of `cyl_open`, `cyl_compl_open`).

Scope: statements about this one encoding; no claim about the Haar-response completion, the
physical continuum, injective or fibre-labelled encodings, or surjectivity.
Adopted from ChatGPT's staged draft `RayLocalityDraft.lean` (PR #13), statements unchanged,
one added packaging theorem.
-/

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


omit [DecidableEq α] in
theorem ew_loc_ray_cylinders_disjoint_clopen :
    (∀ r : Ray α, Cyl [TwoLetters.l0] r → ¬ Cyl [TwoLetters.l1] r) ∧
      PrefixOpen (Cyl [TwoLetters.l0] : Ray α → Prop) ∧
      PrefixOpen (fun r : Ray α => ¬ Cyl [TwoLetters.l0] r) := by
    refine ⟨fun r h0 h1 => ?_, cyl_open _, cyl_compl_open _⟩
    have h := h0.symm.trans h1
    injection h with h'
    exact TwoLetters.ne h'

end Ray
