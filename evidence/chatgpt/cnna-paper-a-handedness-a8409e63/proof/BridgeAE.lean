import Phase3_0261.CL288NativeBinaryPhaseCounter
import Phase3_0163.ComplementInteraction
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary
/-- Claude, check lemma for the A–E bridge. For the two sectors of Theorem 5 with q = 2, r = 3 and
one child step, the product of the two sector reflections (2P-I)(2Q-I), iterated n times, acts on
the image plane of the commutator [P,Q] exactly by the Paper E counter phase. -/
theorem bridge_A_to_E (p : OmegaNode TreeN.zero) (c : Child (r248Arity TreeN.zero)) :
    ∃ D : R252RankData p (r249Base p TreeN.zero) (r249Deep p TreeN.zero TreeN.one [c]),
      (∀ z, (∃ x, omegaHaarCompletion_commutator p (r249Base p TreeN.zero)
          (r249Deep p TreeN.zero TreeN.one [c]) x = z) ↔ ∃ x y, z = r252Plane D x y) ∧
      ∀ (n : TreeN) (x y : TreeR QStar),
        let w := r173RotationMul (phasePoint (phaseOrbit n)) (x,y)
        omegaHaarCompletion_responseIterate p (r249Base p TreeN.zero)
          (r249Deep p TreeN.zero TreeN.one [c]) n (r252Plane D x y) = r252Plane D w.1 w.2 := by
  refine ⟨r252PathData p TreeN.zero TreeN.one (TreeN.zero_lt_succ _) c [], fun z => r252_C_image _ z, ?_⟩
  intro n x y
  rw [phase_power c]
  exact ff_foil_adjacent_actual_iterate p TreeN.zero c n x y
#print axioms bridge_A_to_E
