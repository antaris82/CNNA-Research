import Rootless_Global.G681HaarExternalPhaseInverse

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless.Run3

open PolyId Zorn

/-- Hermitian form on the doubled carrier, conjugate-linear in the first argument. -/
abbrev Hext (p : OmegaNode TreeN.zero) (X Y : R180ComplexVector p) : r173RotationCoord :=
  r179ExternalComplexPair p (X.1, omegaHaarCompletion_neg p X.2) Y

theorem projectorPhase_adjoint (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (q : r173RotationCoord) (U V : R180ComplexVector p) :
    Hext p (r180ExternalPhase p P q U) V =
      Hext p U (r180ExternalPhase p P (r173RotationInv q) V) := by
  have coords (X Y : R180ComplexVector p) :
      Hext p X Y =
        (omegaHaarCompletion_pair p X.1 Y.1 + omegaHaarCompletion_pair p X.2 Y.2,
         omegaHaarCompletion_pair p X.1 Y.2 + -omegaHaarCompletion_pair p X.2 Y.1) := by
    unfold Hext r179ExternalComplexPair
    simp only [omegaHaarCompletion_pair_neg_left, neg_neg]
  have flip (X Y : R174Vector p) :
      omegaHaarCompletion_pair p Y (P X) = omegaHaarCompletion_pair p X (P Y) :=
    (omegaHaarCompletion_pair_comm p Y (P X)).trans (hP X Y)
  have leftReal (Y : R174Vector p) :
      omegaHaarCompletion_pair p (r180ExternalPhase p P q U).1 Y =
      omegaHaarCompletion_pair p U.1 Y + -omegaHaarCompletion_pair p U.1 (P Y) +
        (q.1 * omegaHaarCompletion_pair p U.1 (P Y) + (-q.2) * omegaHaarCompletion_pair p U.2 (P Y)) := by
    rw [omegaHaarCompletion_pair_comm p (r180ExternalPhase p P q U).1 Y,
      r180ExternalPhase_real_pair, omegaHaarCompletion_pair_comm p Y U.1, flip U.1 Y, flip U.2 Y]
  have leftImag (Y : R174Vector p) :
      omegaHaarCompletion_pair p (r180ExternalPhase p P q U).2 Y =
      omegaHaarCompletion_pair p U.2 Y + -omegaHaarCompletion_pair p U.2 (P Y) +
        (q.2 * omegaHaarCompletion_pair p U.1 (P Y) + q.1 * omegaHaarCompletion_pair p U.2 (P Y)) := by
    rw [omegaHaarCompletion_pair_comm p (r180ExternalPhase p P q U).2 Y,
      r180ExternalPhase_imag_pair, omegaHaarCompletion_pair_comm p Y U.2, flip U.1 Y, flip U.2 Y]
  simp only [coords, leftReal, leftImag, r180ExternalPhase_real_pair, r180ExternalPhase_imag_pair,
    r173RotationInv, neg_neg]
  apply Prod.ext
  · let rho := lookup [q.1, q.2, omegaHaarCompletion_pair p U.1 V.1, omegaHaarCompletion_pair p U.2 V.2,
        omegaHaarCompletion_pair p U.1 (P V.1), omegaHaarCompletion_pair p U.1 (P V.2),
        omegaHaarCompletion_pair p U.2 (P V.1), omegaHaarCompletion_pair p U.2 (P V.2)]
    exact polyCheck_sound rho (show polyCheck
      ((vv i2 + -vv i4 + (vv i0*vv i4 + (-vv i1)*vv i6)) +
       (vv i3 + -vv i7 + (vv i1*vv i5 + vv i0*vv i7)))
      ((vv i2 + -vv i4 + (vv i0*vv i4 + vv i1*vv i5)) +
       (vv i3 + -vv i7 + ((-vv i1)*vv i6 + vv i0*vv i7))) = true from by decide +kernel)
  · let rho := lookup [q.1, q.2, omegaHaarCompletion_pair p U.1 V.2, omegaHaarCompletion_pair p U.2 V.1,
        omegaHaarCompletion_pair p U.1 (P V.1), omegaHaarCompletion_pair p U.1 (P V.2),
        omegaHaarCompletion_pair p U.2 (P V.1), omegaHaarCompletion_pair p U.2 (P V.2)]
    exact polyCheck_sound rho (show polyCheck
      ((vv i2 + -vv i5 + (vv i0*vv i5 + (-vv i1)*vv i7)) +
       -(vv i3 + -vv i6 + (vv i1*vv i4 + vv i0*vv i6)))
      ((vv i2 + -vv i5 + ((-vv i1)*vv i4 + vv i0*vv i5)) +
       -(vv i3 + -vv i6 + (vv i0*vv i6 + vv i1*vv i7))) = true from by decide +kernel)

theorem projectorPhase_preservesHermitian (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ X, P (P X) = P X)
    (q : r173RotationCoord) (hq : r173RotationUnit q) (U V : R180ComplexVector p) :
    Hext p (r180ExternalPhase p P q U) (r180ExternalPhase p P q V) = Hext p U V := by
  rw [projectorPhase_adjoint p P hP q U (r180ExternalPhase p P q V),
    (r180ExternalPhase_inverse p P hP hi q hq V).2]

end LocalStar.Rootless.Run3

#check @LocalStar.Rootless.Run3.projectorPhase_adjoint
#check @LocalStar.Rootless.Run3.projectorPhase_preservesHermitian
#print axioms LocalStar.Rootless.Run3.projectorPhase_adjoint
#print axioms LocalStar.Rootless.Run3.projectorPhase_preservesHermitian
