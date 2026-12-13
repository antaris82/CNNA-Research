import LocalStar.PolyIdentity
import Rootless_Global.G604MarkedShellRationalRotor
import RESEARCH_R224_P55_COMPLEX_SPECTRUM.R224_P55ComplexFrame
import RESEARCH_R225_P55_SPECTRAL_IDEMPOTENTS.R225_P55SpectralCoordinates

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open PolyId Zorn

private theorem r226_cert_frame : polyCheck (((vv i0*((vv i2*vv i6)+(vv i3*vv i7)))+(vv i1*((vv i4*vv i6)+(vv i5*vv i7))))) (((((vv i0*vv i2)+(vv i1*vv i4))*vv i6)+(((vv i0*vv i3)+(vv i1*vv i5))*vv i7))) = true := by decide +kernel

private theorem r226_plus_idempotent_cert0 : polyCheck ((vv i0*((vv i0*(vv i1+(-vv i4)))+(-(vv i0*(vv i4+(-vv i1))))))) ((vv i0*((vv i0*(vv i1+(-vv i4)))+(vv i0*(vv i1+(-vv i4)))))) = true := by decide +kernel

private theorem r226_plus_idempotent_cert1 : polyCheck ((vv i0*((vv i0*(vv i2+vv i3))+(vv i0*(vv i3+vv i2))))) ((vv i0*((vv i0*(vv i2+vv i3))+(vv i0*(vv i2+vv i3))))) = true := by decide +kernel

private theorem r226_plus_idempotent_cert2 : polyCheck ((vv i0*((vv i0*(vv i3+vv i2))+(vv i0*(vv i2+vv i3))))) ((vv i0*((vv i0*(vv i3+vv i2))+(vv i0*(vv i3+vv i2))))) = true := by decide +kernel

private theorem r226_plus_idempotent_cert3 : polyCheck ((vv i0*((vv i0*(vv i4+(-vv i1)))+(-(vv i0*(vv i1+(-vv i4))))))) ((vv i0*((vv i0*(vv i4+(-vv i1)))+(vv i0*(vv i4+(-vv i1)))))) = true := by decide +kernel

private theorem r226_minus_idempotent_cert0 : polyCheck ((vv i0*((vv i0*(vv i1+vv i4))+(vv i0*(vv i4+vv i1))))) ((vv i0*((vv i0*(vv i1+vv i4))+(vv i0*(vv i1+vv i4))))) = true := by decide +kernel

private theorem r226_minus_idempotent_cert1 : polyCheck ((vv i0*((vv i0*(vv i2+(-vv i3)))+(-(vv i0*(vv i3+(-vv i2))))))) ((vv i0*((vv i0*(vv i2+(-vv i3)))+(vv i0*(vv i2+(-vv i3)))))) = true := by decide +kernel

private theorem r226_minus_idempotent_cert2 : polyCheck ((vv i0*((vv i0*(vv i3+(-vv i2)))+(-(vv i0*(vv i2+(-vv i3))))))) ((vv i0*((vv i0*(vv i3+(-vv i2)))+(vv i0*(vv i3+(-vv i2)))))) = true := by decide +kernel

private theorem r226_minus_idempotent_cert3 : polyCheck ((vv i0*((vv i0*(vv i4+vv i1))+(vv i0*(vv i1+vv i4))))) ((vv i0*((vv i0*(vv i4+vv i1))+(vv i0*(vv i4+vv i1))))) = true := by decide +kernel

private theorem r226_plus_minus_zero_cert0 : polyCheck ((vv i0*((vv i0*(vv i1+vv i4))+(-(vv i0*(vv i4+vv i1)))))) (PE.zero) = true := by decide +kernel

private theorem r226_plus_minus_zero_cert1 : polyCheck ((vv i0*((vv i0*(vv i2+(-vv i3)))+(vv i0*(vv i3+(-vv i2)))))) (PE.zero) = true := by decide +kernel

private theorem r226_plus_minus_zero_cert2 : polyCheck ((vv i0*((vv i0*(vv i3+(-vv i2)))+(vv i0*(vv i2+(-vv i3)))))) (PE.zero) = true := by decide +kernel

private theorem r226_plus_minus_zero_cert3 : polyCheck ((vv i0*((vv i0*(vv i4+vv i1))+(-(vv i0*(vv i1+vv i4)))))) (PE.zero) = true := by decide +kernel

private theorem r226_minus_plus_zero_cert0 : polyCheck ((vv i0*((vv i0*(vv i1+(-vv i4)))+(vv i0*(vv i4+(-vv i1)))))) (PE.zero) = true := by decide +kernel

private theorem r226_minus_plus_zero_cert1 : polyCheck ((vv i0*((vv i0*(vv i2+vv i3))+(-(vv i0*(vv i3+vv i2)))))) (PE.zero) = true := by decide +kernel

private theorem r226_minus_plus_zero_cert2 : polyCheck ((vv i0*((vv i0*(vv i3+vv i2))+(-(vv i0*(vv i2+vv i3)))))) (PE.zero) = true := by decide +kernel

private theorem r226_minus_plus_zero_cert3 : polyCheck ((vv i0*((vv i0*(vv i4+(-vv i1)))+(vv i0*(vv i1+(-vv i4)))))) (PE.zero) = true := by decide +kernel

private theorem r226_projectors_sum_cert0 : polyCheck (((vv i0*(vv i1+(-vv i4)))+(vv i0*(vv i1+vv i4)))) ((vv i0*(vv i1+vv i1))) = true := by decide +kernel

private theorem r226_projectors_sum_cert1 : polyCheck (((vv i0*(vv i2+vv i3))+(vv i0*(vv i2+(-vv i3))))) ((vv i0*(vv i2+vv i2))) = true := by decide +kernel

private theorem r226_projectors_sum_cert2 : polyCheck (((vv i0*(vv i3+vv i2))+(vv i0*(vv i3+(-vv i2))))) ((vv i0*(vv i3+vv i3))) = true := by decide +kernel

private theorem r226_projectors_sum_cert3 : polyCheck (((vv i0*(vv i4+(-vv i1)))+(vv i0*(vv i4+vv i1)))) ((vv i0*(vv i4+vv i4))) = true := by decide +kernel

private theorem r226_plus_image_eigen_cert0 : polyCheck ((-(vv i0*(vv i2+vv i3)))) ((-(vv i0*(vv i3+vv i2)))) = true := by decide +kernel

private theorem r226_plus_image_eigen_cert1 : polyCheck ((vv i0*(vv i1+(-vv i4)))) ((-(vv i0*(vv i4+(-vv i1))))) = true := by decide +kernel

private theorem r226_plus_image_eigen_cert2 : polyCheck ((-(vv i0*(vv i4+(-vv i1))))) ((vv i0*(vv i1+(-vv i4)))) = true := by decide +kernel

private theorem r226_plus_image_eigen_cert3 : polyCheck ((vv i0*(vv i3+vv i2))) ((vv i0*(vv i2+vv i3))) = true := by decide +kernel

private theorem r226_minus_image_eigen_cert0 : polyCheck ((-(vv i0*(vv i2+(-vv i3))))) ((vv i0*(vv i3+(-vv i2)))) = true := by decide +kernel

private theorem r226_minus_image_eigen_cert1 : polyCheck ((vv i0*(vv i1+vv i4))) ((vv i0*(vv i4+vv i1))) = true := by decide +kernel

private theorem r226_minus_image_eigen_cert2 : polyCheck ((-(vv i0*(vv i4+vv i1)))) ((-(vv i0*(vv i1+vv i4)))) = true := by decide +kernel

private theorem r226_minus_image_eigen_cert3 : polyCheck ((vv i0*(vv i3+(-vv i2)))) ((-(vv i0*(vv i2+(-vv i3))))) = true := by decide +kernel

private theorem r226_plus_hermitian_selfadjoint_cert0 : polyCheck ((((vv i1*((vv i0*(vv i2+(-vv i5)))*vv i6))+(vv i1*((vv i0*(vv i3+vv i4))*vv i7)))+((vv i1*((vv i0*(vv i4+vv i3))*vv i8))+(vv i1*((vv i0*(vv i5+(-vv i2)))*vv i9))))) ((((vv i1*(vv i2*(vv i0*(vv i6+(-vv i9)))))+(vv i1*(vv i3*(vv i0*(vv i7+vv i8)))))+((vv i1*(vv i4*(vv i0*(vv i8+vv i7))))+(vv i1*(vv i5*(vv i0*(vv i9+(-vv i6)))))))) = true := by decide +kernel

private theorem r226_plus_hermitian_selfadjoint_cert1 : polyCheck ((((vv i1*((vv i0*(vv i2+(-vv i5)))*vv i8))+(vv i1*((vv i0*(vv i3+vv i4))*vv i9)))+(-((vv i1*((vv i0*(vv i4+vv i3))*vv i6))+(vv i1*((vv i0*(vv i5+(-vv i2)))*vv i7)))))) ((((vv i1*(vv i2*(vv i0*(vv i8+vv i7))))+(vv i1*(vv i3*(vv i0*(vv i9+(-vv i6))))))+(-((vv i1*(vv i4*(vv i0*(vv i6+(-vv i9)))))+(vv i1*(vv i5*(vv i0*(vv i7+vv i8)))))))) = true := by decide +kernel

private theorem r226_minus_hermitian_selfadjoint_cert0 : polyCheck ((((vv i1*((vv i0*(vv i2+vv i5))*vv i6))+(vv i1*((vv i0*(vv i3+(-vv i4)))*vv i7)))+((vv i1*((vv i0*(vv i4+(-vv i3)))*vv i8))+(vv i1*((vv i0*(vv i5+vv i2))*vv i9))))) ((((vv i1*(vv i2*(vv i0*(vv i6+vv i9))))+(vv i1*(vv i3*(vv i0*(vv i7+(-vv i8))))))+((vv i1*(vv i4*(vv i0*(vv i8+(-vv i7)))))+(vv i1*(vv i5*(vv i0*(vv i9+vv i6))))))) = true := by decide +kernel

private theorem r226_minus_hermitian_selfadjoint_cert1 : polyCheck ((((vv i1*((vv i0*(vv i2+vv i5))*vv i8))+(vv i1*((vv i0*(vv i3+(-vv i4)))*vv i9)))+(-((vv i1*((vv i0*(vv i4+(-vv i3)))*vv i6))+(vv i1*((vv i0*(vv i5+vv i2))*vv i7)))))) ((((vv i1*(vv i2*(vv i0*(vv i8+(-vv i7)))))+(vv i1*(vv i3*(vv i0*(vv i9+vv i6)))))+(-((vv i1*(vv i4*(vv i0*(vv i6+vv i9))))+(vv i1*(vv i5*(vv i0*(vv i7+(-vv i8))))))))) = true := by decide +kernel

private theorem r226_projectors_hermitian_orthogonal_cert0 : polyCheck ((((vv i1*((vv i0*(vv i2+(-vv i5)))*(vv i0*(vv i6+vv i9))))+(vv i1*((vv i0*(vv i3+vv i4))*(vv i0*(vv i7+(-vv i8))))))+((vv i1*((vv i0*(vv i4+vv i3))*(vv i0*(vv i8+(-vv i7)))))+(vv i1*((vv i0*(vv i5+(-vv i2)))*(vv i0*(vv i9+vv i6))))))) (PE.zero) = true := by decide +kernel

private theorem r226_projectors_hermitian_orthogonal_cert1 : polyCheck ((((vv i1*((vv i0*(vv i2+(-vv i5)))*(vv i0*(vv i8+(-vv i7)))))+(vv i1*((vv i0*(vv i3+vv i4))*(vv i0*(vv i9+vv i6)))))+(-((vv i1*((vv i0*(vv i4+vv i3))*(vv i0*(vv i6+vv i9))))+(vv i1*((vv i0*(vv i5+(-vv i2)))*(vv i0*(vv i7+(-vv i8))))))))) (PE.zero) = true := by decide +kernel

private theorem r226_plus_witness_fixed_cert0 : polyCheck ((vv i0*(PE.one+(-(-PE.one))))) ((vv i0*(PE.one+PE.one))) = true := by decide +kernel

private theorem r226_plus_witness_fixed_cert1 : polyCheck ((vv i0*(PE.zero+PE.zero))) ((vv i0*(PE.zero+PE.zero))) = true := by decide +kernel

private theorem r226_plus_witness_fixed_cert2 : polyCheck ((vv i0*(PE.zero+PE.zero))) ((vv i0*(PE.zero+PE.zero))) = true := by decide +kernel

private theorem r226_plus_witness_fixed_cert3 : polyCheck ((vv i0*((-PE.one)+(-PE.one)))) ((vv i0*((-PE.one)+(-PE.one)))) = true := by decide +kernel

private theorem r226_minus_witness_fixed_cert0 : polyCheck ((vv i0*(PE.one+PE.one))) ((vv i0*(PE.one+PE.one))) = true := by decide +kernel

private theorem r226_minus_witness_fixed_cert1 : polyCheck ((vv i0*(PE.zero+(-PE.zero)))) ((vv i0*(PE.zero+PE.zero))) = true := by decide +kernel

private theorem r226_minus_witness_fixed_cert2 : polyCheck ((vv i0*(PE.zero+(-PE.zero)))) ((vv i0*(PE.zero+PE.zero))) = true := by decide +kernel

private theorem r226_minus_witness_fixed_cert3 : polyCheck ((vv i0*(PE.one+PE.one))) ((vv i0*(PE.one+PE.one))) = true := by decide +kernel

private theorem r226_frame_mix (o : OmegaNode TreeN.zero) (B X : R174Vector o) (x y s t a b : TreeR QStar) :
    r169Frame o (r169Frame o B X x y) (r169Frame o B X s t) a b =
      r169Frame o B X (a*x+b*s) (a*y+b*t) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  simp only [r169Frame_pair_right]
  exact polyCheck_sound (ρ := lookup [a, b, x, y, s, t, omegaHaarCompletion_pair o C B, omegaHaarCompletion_pair o C X]) r226_cert_frame

def r226ScalarCoords (q : r173RotationCoord) (c : R225P55Coords) : R225P55Coords :=
  ((q.1*c.1.1+(-q.2)*c.2.1,q.1*c.1.2+(-q.2)*c.2.2),
   (q.2*c.1.1+q.1*c.2.1,q.2*c.1.2+q.1*c.2.2))

theorem r226_P55_scalar (o : OmegaNode TreeN.zero) (q : r173RotationCoord) (c : R225P55Coords) :
    Run2B05.externalScalar o q (r225P55Lift o c) = r225P55Lift o (r226ScalarCoords q c) := by
  apply Prod.ext
  · exact r226_frame_mix o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) c.1.1 c.1.2 c.2.1 c.2.2 q.1 (-q.2)
  · exact r226_frame_mix o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) c.1.1 c.1.2 c.2.1 c.2.2 q.2 q.1

theorem r226_P55_i (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    Run2B05.externalScalar o (𝟘,𝟙) (r225P55Lift o c) = r225P55Lift o (r225Icoords c) := by
  rw [r226_P55_scalar]
  apply congrArg (r225P55Lift o)
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  simp only [r226ScalarCoords,r225Icoords,zero_mul,one_mul,neg_mul,zero_add,add_zero]

theorem r226_P55_minus_i (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    Run2B05.externalScalar o (𝟘,-𝟙) (r225P55Lift o c) = r225P55Lift o (r225MinusIcoords c) := by
  rw [r226_P55_scalar]
  apply congrArg (r225P55Lift o)
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  simp only [r226ScalarCoords,r225MinusIcoords,zero_mul,one_mul,neg_mul,neg_neg,zero_add,add_zero]

def r226ZeroCoords : R225P55Coords := ((𝟘,𝟘),(𝟘,𝟘))
def r226AddCoords (c d : R225P55Coords) : R225P55Coords :=
  ((c.1.1+d.1.1,c.1.2+d.1.2),(c.2.1+d.2.1,c.2.2+d.2.2))

private theorem r226_half_double (x : TreeR QStar) : r225Half*(x+x)=x := r166Half_double x

theorem r226_plus_idempotent (c : R225P55Coords) : r225PplusCoords (r225PplusCoords c) = r225PplusCoords c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((r225Half*(x+(-t)))+(-(r225Half*(t+(-x)))))) = (r225Half*(x+(-t)))
    calc
      _ = (r225Half*((r225Half*(x+(-t)))+(r225Half*(x+(-t))))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_idempotent_cert0
      _ = _ := r226_half_double (r225Half*(x+(-t)))
  · change (r225Half*((r225Half*(y+s))+(r225Half*(s+y)))) = (r225Half*(y+s))
    calc
      _ = (r225Half*((r225Half*(y+s))+(r225Half*(y+s)))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_idempotent_cert1
      _ = _ := r226_half_double (r225Half*(y+s))
  · change (r225Half*((r225Half*(s+y))+(r225Half*(y+s)))) = (r225Half*(s+y))
    calc
      _ = (r225Half*((r225Half*(s+y))+(r225Half*(s+y)))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_idempotent_cert2
      _ = _ := r226_half_double (r225Half*(s+y))
  · change (r225Half*((r225Half*(t+(-x)))+(-(r225Half*(x+(-t)))))) = (r225Half*(t+(-x)))
    calc
      _ = (r225Half*((r225Half*(t+(-x)))+(r225Half*(t+(-x))))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_idempotent_cert3
      _ = _ := r226_half_double (r225Half*(t+(-x)))

theorem r226_minus_idempotent (c : R225P55Coords) : r225PminusCoords (r225PminusCoords c) = r225PminusCoords c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((r225Half*(x+t))+(r225Half*(t+x)))) = (r225Half*(x+t))
    calc
      _ = (r225Half*((r225Half*(x+t))+(r225Half*(x+t)))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_idempotent_cert0
      _ = _ := r226_half_double (r225Half*(x+t))
  · change (r225Half*((r225Half*(y+(-s)))+(-(r225Half*(s+(-y)))))) = (r225Half*(y+(-s)))
    calc
      _ = (r225Half*((r225Half*(y+(-s)))+(r225Half*(y+(-s))))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_idempotent_cert1
      _ = _ := r226_half_double (r225Half*(y+(-s)))
  · change (r225Half*((r225Half*(s+(-y)))+(-(r225Half*(y+(-s)))))) = (r225Half*(s+(-y)))
    calc
      _ = (r225Half*((r225Half*(s+(-y)))+(r225Half*(s+(-y))))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_idempotent_cert2
      _ = _ := r226_half_double (r225Half*(s+(-y)))
  · change (r225Half*((r225Half*(t+x))+(r225Half*(x+t)))) = (r225Half*(t+x))
    calc
      _ = (r225Half*((r225Half*(t+x))+(r225Half*(t+x)))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_idempotent_cert3
      _ = _ := r226_half_double (r225Half*(t+x))

theorem r226_plus_minus_zero (c : R225P55Coords) : r225PplusCoords (r225PminusCoords c) = r226ZeroCoords := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((r225Half*(x+t))+(-(r225Half*(t+x))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_minus_zero_cert0
  · change (r225Half*((r225Half*(y+(-s)))+(r225Half*(s+(-y))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_minus_zero_cert1
  · change (r225Half*((r225Half*(s+(-y)))+(r225Half*(y+(-s))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_minus_zero_cert2
  · change (r225Half*((r225Half*(t+x))+(-(r225Half*(x+t))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_minus_zero_cert3

theorem r226_minus_plus_zero (c : R225P55Coords) : r225PminusCoords (r225PplusCoords c) = r226ZeroCoords := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((r225Half*(x+(-t)))+(r225Half*(t+(-x))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_plus_zero_cert0
  · change (r225Half*((r225Half*(y+s))+(-(r225Half*(s+y))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_plus_zero_cert1
  · change (r225Half*((r225Half*(s+y))+(-(r225Half*(y+s))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_plus_zero_cert2
  · change (r225Half*((r225Half*(t+(-x)))+(r225Half*(x+(-t))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_plus_zero_cert3

theorem r226_projectors_sum (c : R225P55Coords) : r226AddCoords (r225PplusCoords c) (r225PminusCoords c) = c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change ((r225Half*(x+(-t)))+(r225Half*(x+t))) = x
    calc
      _ = (r225Half*(x+x)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_projectors_sum_cert0
      _ = _ := r226_half_double x
  · change ((r225Half*(y+s))+(r225Half*(y+(-s)))) = y
    calc
      _ = (r225Half*(y+y)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_projectors_sum_cert1
      _ = _ := r226_half_double y
  · change ((r225Half*(s+y))+(r225Half*(s+(-y)))) = s
    calc
      _ = (r225Half*(s+s)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_projectors_sum_cert2
      _ = _ := r226_half_double s
  · change ((r225Half*(t+(-x)))+(r225Half*(t+x))) = t
    calc
      _ = (r225Half*(t+t)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_projectors_sum_cert3
      _ = _ := r226_half_double t

theorem r226_plus_image_eigen (c : R225P55Coords) : r225Jcoords (r225PplusCoords c) = r225Icoords (r225PplusCoords c) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (-(r225Half*(y+s))) = (-(r225Half*(s+y)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_image_eigen_cert0
  · change (r225Half*(x+(-t))) = (-(r225Half*(t+(-x))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_image_eigen_cert1
  · change (-(r225Half*(t+(-x)))) = (r225Half*(x+(-t)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_image_eigen_cert2
  · change (r225Half*(s+y)) = (r225Half*(y+s))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_plus_image_eigen_cert3

theorem r226_plus_image_eigen_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r225P55Jdiag o (r225P55Lift o (r225PplusCoords c)) =
      Run2B05.externalScalar o (𝟘,𝟙) (r225P55Lift o (r225PplusCoords c)) := by
  rw [r225_P55_Jdiag_coordinates,r226_plus_image_eigen,r226_P55_i]

theorem r226_minus_image_eigen (c : R225P55Coords) : r225Jcoords (r225PminusCoords c) = r225MinusIcoords (r225PminusCoords c) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (-(r225Half*(y+(-s)))) = (r225Half*(s+(-y)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_image_eigen_cert0
  · change (r225Half*(x+t)) = (r225Half*(t+x))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_image_eigen_cert1
  · change (-(r225Half*(t+x))) = (-(r225Half*(x+t)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_image_eigen_cert2
  · change (r225Half*(s+(-y))) = (-(r225Half*(y+(-s))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_minus_image_eigen_cert3

theorem r226_minus_image_eigen_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r225P55Jdiag o (r225P55Lift o (r225PminusCoords c)) =
      Run2B05.externalScalar o (𝟘,-𝟙) (r225P55Lift o (r225PminusCoords c)) := by
  rw [r225_P55_Jdiag_coordinates,r226_minus_image_eigen,r226_P55_minus_i]

def r226HermCoords (m : TreeR QStar) (c d : R225P55Coords) : r173RotationCoord :=
  ((m*(c.1.1*d.1.1)+m*(c.1.2*d.1.2))+(m*(c.2.1*d.2.1)+m*(c.2.2*d.2.2)),
   (m*(c.1.1*d.2.1)+m*(c.1.2*d.2.2))+ -(m*(c.2.1*d.1.1)+m*(c.2.2*d.1.2)))

theorem r226_herm_coords (o : OmegaNode TreeN.zero) (c d : R225P55Coords) :
    Run2B05.externalHermitian o (r225P55Lift o c) (r225P55Lift o d) =
      r226HermCoords (omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)) c d := by
  simp only [Run2B05.externalHermitian_coordinates,r225P55Lift,r224_P55_plane_gram,r226HermCoords]

theorem r226_plus_hermitian_selfadjoint (o : OmegaNode TreeN.zero) (c d : R225P55Coords) :
    Run2B05.externalHermitian o (r225P55Lift o (r225PplusCoords c)) (r225P55Lift o d) =
      Run2B05.externalHermitian o (r225P55Lift o c) (r225P55Lift o (r225PplusCoords d)) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases d with ⟨⟨a,b⟩,⟨u,v⟩⟩
  simp only [r226_herm_coords]
  apply Prod.ext
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+(-t)))*a))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+s))*b)))+((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+y))*u))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+(-x)))*v)))) = (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(x*(r225Half*(a+(-v)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(y*(r225Half*(b+u)))))+((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(s*(r225Half*(u+b))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(t*(r225Half*(v+(-a)))))))
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_plus_hermitian_selfadjoint_cert0
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+(-t)))*u))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+s))*v)))+(-((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+y))*a))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+(-x)))*b))))) = (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(x*(r225Half*(u+b))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(y*(r225Half*(v+(-a))))))+(-((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(s*(r225Half*(a+(-v)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(t*(r225Half*(b+u)))))))
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_plus_hermitian_selfadjoint_cert1

theorem r226_minus_hermitian_selfadjoint (o : OmegaNode TreeN.zero) (c d : R225P55Coords) :
    Run2B05.externalHermitian o (r225P55Lift o (r225PminusCoords c)) (r225P55Lift o d) =
      Run2B05.externalHermitian o (r225P55Lift o c) (r225P55Lift o (r225PminusCoords d)) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases d with ⟨⟨a,b⟩,⟨u,v⟩⟩
  simp only [r226_herm_coords]
  apply Prod.ext
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+t))*a))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+(-s)))*b)))+((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+(-y)))*u))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+x))*v)))) = (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(x*(r225Half*(a+v))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(y*(r225Half*(b+(-u))))))+((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(s*(r225Half*(u+(-b)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(t*(r225Half*(v+a))))))
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_minus_hermitian_selfadjoint_cert0
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+t))*u))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+(-s)))*v)))+(-((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+(-y)))*a))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+x))*b))))) = (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(x*(r225Half*(u+(-b)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(y*(r225Half*(v+a)))))+(-((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(s*(r225Half*(a+v))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*(t*(r225Half*(b+(-u))))))))
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_minus_hermitian_selfadjoint_cert1

theorem r226_projectors_hermitian_orthogonal (o : OmegaNode TreeN.zero) (c d : R225P55Coords) :
    Run2B05.externalHermitian o (r225P55Lift o (r225PplusCoords c))
      (r225P55Lift o (r225PminusCoords d)) = (𝟘,𝟘) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases d with ⟨⟨a,b⟩,⟨u,v⟩⟩
  simp only [r226_herm_coords]
  apply Prod.ext
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+(-t)))*(r225Half*(a+v))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+s))*(r225Half*(b+(-u))))))+((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+y))*(r225Half*(u+(-b)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+(-x)))*(r225Half*(v+a)))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_projectors_hermitian_orthogonal_cert0
  · change (((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(x+(-t)))*(r225Half*(u+(-b)))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(y+s))*(r225Half*(v+a)))))+(-((omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(s+y))*(r225Half*(a+v))))+(omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)*((r225Half*(t+(-x)))*(r225Half*(b+(-u)))))))) = 𝟘
    exact polyCheck_sound (ρ := lookup [r225Half, omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o), x, y, s, t, a, b, u, v]) r226_projectors_hermitian_orthogonal_cert1

theorem r226_plus_witness_fixed : r225PplusCoords r225EplusCoords = r225EplusCoords := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*(𝟙+(-(-𝟙)))) = 𝟙
    calc
      _ = (r225Half*(𝟙+𝟙)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_plus_witness_fixed_cert0
      _ = _ := r226_half_double 𝟙
  · change (r225Half*(𝟘+𝟘)) = 𝟘
    calc
      _ = (r225Half*(𝟘+𝟘)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_plus_witness_fixed_cert1
      _ = _ := r226_half_double 𝟘
  · change (r225Half*(𝟘+𝟘)) = 𝟘
    calc
      _ = (r225Half*(𝟘+𝟘)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_plus_witness_fixed_cert2
      _ = _ := r226_half_double 𝟘
  · change (r225Half*((-𝟙)+(-𝟙))) = (-𝟙)
    calc
      _ = (r225Half*((-𝟙)+(-𝟙))) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_plus_witness_fixed_cert3
      _ = _ := r226_half_double (-𝟙)

theorem r226_plus_witness_nonzero (o : OmegaNode TreeN.zero) :
    r225P55Lift o (r225PplusCoords r225EplusCoords) ≠ (omegaHaarCompletion_zero o,omegaHaarCompletion_zero o) := by
  rw [r226_plus_witness_fixed]
  intro he
  have hh := congrArg Prod.fst he
  change r169Frame o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) 𝟙 𝟘 = omegaHaarCompletion_zero o at hh
  rw [r169Frame_first] at hh
  exact (r96E_P55 o).2 hh

theorem r226_minus_witness_fixed : r225PminusCoords r225EminusCoords = r225EminusCoords := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*(𝟙+𝟙)) = 𝟙
    calc
      _ = (r225Half*(𝟙+𝟙)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_minus_witness_fixed_cert0
      _ = _ := r226_half_double 𝟙
  · change (r225Half*(𝟘+(-𝟘))) = 𝟘
    calc
      _ = (r225Half*(𝟘+𝟘)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_minus_witness_fixed_cert1
      _ = _ := r226_half_double 𝟘
  · change (r225Half*(𝟘+(-𝟘))) = 𝟘
    calc
      _ = (r225Half*(𝟘+𝟘)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_minus_witness_fixed_cert2
      _ = _ := r226_half_double 𝟘
  · change (r225Half*(𝟙+𝟙)) = 𝟙
    calc
      _ = (r225Half*(𝟙+𝟙)) := by
        exact polyCheck_sound (ρ := lookup [r225Half]) r226_minus_witness_fixed_cert3
      _ = _ := r226_half_double 𝟙

theorem r226_minus_witness_nonzero (o : OmegaNode TreeN.zero) :
    r225P55Lift o (r225PminusCoords r225EminusCoords) ≠ (omegaHaarCompletion_zero o,omegaHaarCompletion_zero o) := by
  rw [r226_minus_witness_fixed]
  intro he
  have hh := congrArg Prod.fst he
  change r169Frame o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) 𝟙 𝟘 = omegaHaarCompletion_zero o at hh
  rw [r169Frame_first] at hh
  exact (r96E_P55 o).2 hh

private theorem r226_cert_frame_add : polyCheck ((((vv i0*vv i4)+(vv i1*vv i5))+((vv i2*vv i4)+(vv i3*vv i5)))) ((((vv i0+vv i2)*vv i4)+((vv i1+vv i3)*vv i5))) = true := by decide +kernel

private theorem r226_plus_scalar_linear_cert0 : polyCheck ((vv i0*(((vv i5*vv i1)+((-vv i6)*vv i3))+(-((vv i6*vv i2)+(vv i5*vv i4)))))) (((vv i5*(vv i0*(vv i1+(-vv i4))))+((-vv i6)*(vv i0*(vv i3+vv i2))))) = true := by decide +kernel

private theorem r226_plus_scalar_linear_cert1 : polyCheck ((vv i0*(((vv i5*vv i2)+((-vv i6)*vv i4))+((vv i6*vv i1)+(vv i5*vv i3))))) (((vv i5*(vv i0*(vv i2+vv i3)))+((-vv i6)*(vv i0*(vv i4+(-vv i1)))))) = true := by decide +kernel

private theorem r226_plus_scalar_linear_cert2 : polyCheck ((vv i0*(((vv i6*vv i1)+(vv i5*vv i3))+((vv i5*vv i2)+((-vv i6)*vv i4))))) (((vv i6*(vv i0*(vv i1+(-vv i4))))+(vv i5*(vv i0*(vv i3+vv i2))))) = true := by decide +kernel

private theorem r226_plus_scalar_linear_cert3 : polyCheck ((vv i0*(((vv i6*vv i2)+(vv i5*vv i4))+(-((vv i5*vv i1)+((-vv i6)*vv i3)))))) (((vv i6*(vv i0*(vv i2+vv i3)))+(vv i5*(vv i0*(vv i4+(-vv i1)))))) = true := by decide +kernel

private theorem r226_minus_scalar_linear_cert0 : polyCheck ((vv i0*(((vv i5*vv i1)+((-vv i6)*vv i3))+((vv i6*vv i2)+(vv i5*vv i4))))) (((vv i5*(vv i0*(vv i1+vv i4)))+((-vv i6)*(vv i0*(vv i3+(-vv i2)))))) = true := by decide +kernel

private theorem r226_minus_scalar_linear_cert1 : polyCheck ((vv i0*(((vv i5*vv i2)+((-vv i6)*vv i4))+(-((vv i6*vv i1)+(vv i5*vv i3)))))) (((vv i5*(vv i0*(vv i2+(-vv i3))))+((-vv i6)*(vv i0*(vv i4+vv i1))))) = true := by decide +kernel

private theorem r226_minus_scalar_linear_cert2 : polyCheck ((vv i0*(((vv i6*vv i1)+(vv i5*vv i3))+(-((vv i5*vv i2)+((-vv i6)*vv i4)))))) (((vv i6*(vv i0*(vv i1+vv i4)))+(vv i5*(vv i0*(vv i3+(-vv i2)))))) = true := by decide +kernel

private theorem r226_minus_scalar_linear_cert3 : polyCheck ((vv i0*(((vv i6*vv i2)+(vv i5*vv i4))+((vv i5*vv i1)+((-vv i6)*vv i3))))) (((vv i6*(vv i0*(vv i2+(-vv i3))))+(vv i5*(vv i0*(vv i4+vv i1))))) = true := by decide +kernel

private theorem r226_plus_additive_cert0 : polyCheck ((vv i0*((vv i1+vv i5)+(-(vv i4+vv i8))))) (((vv i0*(vv i1+(-vv i4)))+(vv i0*(vv i5+(-vv i8))))) = true := by decide +kernel

private theorem r226_plus_additive_cert1 : polyCheck ((vv i0*((vv i2+vv i6)+(vv i3+vv i7)))) (((vv i0*(vv i2+vv i3))+(vv i0*(vv i6+vv i7)))) = true := by decide +kernel

private theorem r226_plus_additive_cert2 : polyCheck ((vv i0*((vv i3+vv i7)+(vv i2+vv i6)))) (((vv i0*(vv i3+vv i2))+(vv i0*(vv i7+vv i6)))) = true := by decide +kernel

private theorem r226_plus_additive_cert3 : polyCheck ((vv i0*((vv i4+vv i8)+(-(vv i1+vv i5))))) (((vv i0*(vv i4+(-vv i1)))+(vv i0*(vv i8+(-vv i5))))) = true := by decide +kernel

private theorem r226_minus_additive_cert0 : polyCheck ((vv i0*((vv i1+vv i5)+(vv i4+vv i8)))) (((vv i0*(vv i1+vv i4))+(vv i0*(vv i5+vv i8)))) = true := by decide +kernel

private theorem r226_minus_additive_cert1 : polyCheck ((vv i0*((vv i2+vv i6)+(-(vv i3+vv i7))))) (((vv i0*(vv i2+(-vv i3)))+(vv i0*(vv i6+(-vv i7))))) = true := by decide +kernel

private theorem r226_minus_additive_cert2 : polyCheck ((vv i0*((vv i3+vv i7)+(-(vv i2+vv i6))))) (((vv i0*(vv i3+(-vv i2)))+(vv i0*(vv i7+(-vv i6))))) = true := by decide +kernel

private theorem r226_minus_additive_cert3 : polyCheck ((vv i0*((vv i4+vv i8)+(vv i1+vv i5)))) (((vv i0*(vv i4+vv i1))+(vv i0*(vv i8+vv i5)))) = true := by decide +kernel

private theorem r226_J_spectral_coordinates_cert0 : polyCheck (((-(vv i0*(vv i3+vv i2)))+(vv i0*(vv i3+(-vv i2))))) ((vv i0*((-vv i2)+(-vv i2)))) = true := by decide +kernel

private theorem r226_J_spectral_coordinates_cert1 : polyCheck (((-(vv i0*(vv i4+(-vv i1))))+(vv i0*(vv i4+vv i1)))) ((vv i0*(vv i1+vv i1))) = true := by decide +kernel

private theorem r226_J_spectral_coordinates_cert2 : polyCheck (((vv i0*(vv i1+(-vv i4)))+(-(vv i0*(vv i1+vv i4))))) ((vv i0*((-vv i4)+(-vv i4)))) = true := by decide +kernel

private theorem r226_J_spectral_coordinates_cert3 : polyCheck (((vv i0*(vv i2+vv i3))+(-(vv i0*(vv i2+(-vv i3)))))) ((vv i0*(vv i3+vv i3))) = true := by decide +kernel

private theorem r226_frame_add (o : OmegaNode TreeN.zero) (B X : R174Vector o) (x y s t : TreeR QStar) :
    omegaHaarCompletion_add o (r169Frame o B X x y) (r169Frame o B X s t) = r169Frame o B X (x+s) (y+t) := by
  apply omegaHaarCompletion_pair_ext o
  intro C
  rw [omegaHaarCompletion_pair_add_right]
  simp only [r169Frame_pair_right]
  exact polyCheck_sound (ρ := lookup [x, y, s, t, omegaHaarCompletion_pair o C B, omegaHaarCompletion_pair o C X]) r226_cert_frame_add

def r226AddLifted (o : OmegaNode TreeN.zero) (A B : R180ComplexVector o) : R180ComplexVector o :=
  (omegaHaarCompletion_add o A.1 B.1,omegaHaarCompletion_add o A.2 B.2)

theorem r226_P55_lift_add (o : OmegaNode TreeN.zero) (c d : R225P55Coords) :
    r226AddLifted o (r225P55Lift o c) (r225P55Lift o d) = r225P55Lift o (r226AddCoords c d) := by
  apply Prod.ext
  · exact r226_frame_add o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) c.1.1 c.1.2 d.1.1 d.1.2
  · exact r226_frame_add o (omegaHaarBinarySpectralVector o) (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer (omegaHaarBinarySpectralVector o)) c.2.1 c.2.2 d.2.1 d.2.2

theorem r226_P55_lift_zero (o : OmegaNode TreeN.zero) : r225P55Lift o r226ZeroCoords = (omegaHaarCompletion_zero o,omegaHaarCompletion_zero o) := by
  simp only [r225P55Lift,r226ZeroCoords,omegaHaarSpectralPlane,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem r226_P55_reconstruction (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r226AddLifted o (r225P55Lift o (r225PplusCoords c)) (r225P55Lift o (r225PminusCoords c)) = r225P55Lift o c := by
  rw [r226_P55_lift_add,r226_projectors_sum]

theorem r226_plus_scalar_linear (q : r173RotationCoord) (c : R225P55Coords) : r225PplusCoords (r226ScalarCoords q c) = r226ScalarCoords q (r225PplusCoords c) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases q with ⟨a,b⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*(((a*x)+((-b)*s))+(-((b*y)+(a*t))))) = ((a*(r225Half*(x+(-t))))+((-b)*(r225Half*(s+y))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_plus_scalar_linear_cert0
  · change (r225Half*(((a*y)+((-b)*t))+((b*x)+(a*s)))) = ((a*(r225Half*(y+s)))+((-b)*(r225Half*(t+(-x)))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_plus_scalar_linear_cert1
  · change (r225Half*(((b*x)+(a*s))+((a*y)+((-b)*t)))) = ((b*(r225Half*(x+(-t))))+(a*(r225Half*(s+y))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_plus_scalar_linear_cert2
  · change (r225Half*(((b*y)+(a*t))+(-((a*x)+((-b)*s))))) = ((b*(r225Half*(y+s)))+(a*(r225Half*(t+(-x)))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_plus_scalar_linear_cert3

theorem r226_minus_scalar_linear (q : r173RotationCoord) (c : R225P55Coords) : r225PminusCoords (r226ScalarCoords q c) = r226ScalarCoords q (r225PminusCoords c) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases q with ⟨a,b⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*(((a*x)+((-b)*s))+((b*y)+(a*t)))) = ((a*(r225Half*(x+t)))+((-b)*(r225Half*(s+(-y)))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_minus_scalar_linear_cert0
  · change (r225Half*(((a*y)+((-b)*t))+(-((b*x)+(a*s))))) = ((a*(r225Half*(y+(-s))))+((-b)*(r225Half*(t+x))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_minus_scalar_linear_cert1
  · change (r225Half*(((b*x)+(a*s))+(-((a*y)+((-b)*t))))) = ((b*(r225Half*(x+t)))+(a*(r225Half*(s+(-y)))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_minus_scalar_linear_cert2
  · change (r225Half*(((b*y)+(a*t))+((a*x)+((-b)*s)))) = ((b*(r225Half*(y+(-s))))+(a*(r225Half*(t+x))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b]) r226_minus_scalar_linear_cert3

theorem r226_plus_additive (c d : R225P55Coords) : r225PplusCoords (r226AddCoords c d) = r226AddCoords (r225PplusCoords c) (r225PplusCoords d) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases d with ⟨⟨a,b⟩,⟨u,v⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((x+a)+(-(t+v)))) = ((r225Half*(x+(-t)))+(r225Half*(a+(-v))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_plus_additive_cert0
  · change (r225Half*((y+b)+(s+u))) = ((r225Half*(y+s))+(r225Half*(b+u)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_plus_additive_cert1
  · change (r225Half*((s+u)+(y+b))) = ((r225Half*(s+y))+(r225Half*(u+b)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_plus_additive_cert2
  · change (r225Half*((t+v)+(-(x+a)))) = ((r225Half*(t+(-x)))+(r225Half*(v+(-a))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_plus_additive_cert3

theorem r226_minus_additive (c d : R225P55Coords) : r225PminusCoords (r226AddCoords c d) = r226AddCoords (r225PminusCoords c) (r225PminusCoords d) := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  rcases d with ⟨⟨a,b⟩,⟨u,v⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (r225Half*((x+a)+(t+v))) = ((r225Half*(x+t))+(r225Half*(a+v)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_minus_additive_cert0
  · change (r225Half*((y+b)+(-(s+u)))) = ((r225Half*(y+(-s)))+(r225Half*(b+(-u))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_minus_additive_cert1
  · change (r225Half*((s+u)+(-(y+b)))) = ((r225Half*(s+(-y)))+(r225Half*(u+(-b))))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_minus_additive_cert2
  · change (r225Half*((t+v)+(x+a))) = ((r225Half*(t+x))+(r225Half*(v+a)))
    exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t, a, b, u, v]) r226_minus_additive_cert3

theorem r226_J_spectral_coordinates (c : R225P55Coords) : r226AddCoords (r225Icoords (r225PplusCoords c)) (r225MinusIcoords (r225PminusCoords c)) = r225Jcoords c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change ((-(r225Half*(s+y)))+(r225Half*(s+(-y)))) = (-y)
    calc
      _ = (r225Half*((-y)+(-y))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_J_spectral_coordinates_cert0
      _ = _ := r226_half_double (-y)
  · change ((-(r225Half*(t+(-x))))+(r225Half*(t+x))) = x
    calc
      _ = (r225Half*(x+x)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_J_spectral_coordinates_cert1
      _ = _ := r226_half_double x
  · change ((r225Half*(x+(-t)))+(-(r225Half*(x+t)))) = (-t)
    calc
      _ = (r225Half*((-t)+(-t))) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_J_spectral_coordinates_cert2
      _ = _ := r226_half_double (-t)
  · change ((r225Half*(y+s))+(-(r225Half*(y+(-s))))) = s
    calc
      _ = (r225Half*(s+s)) := by
        exact polyCheck_sound (ρ := lookup [r225Half, x, y, s, t]) r226_J_spectral_coordinates_cert3
      _ = _ := r226_half_double s

theorem r226_J_spectral_reconstruction (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r226AddLifted o
      (Run2B05.externalScalar o (𝟘,𝟙) (r225P55Lift o (r225PplusCoords c)))
      (Run2B05.externalScalar o (𝟘,-𝟙) (r225P55Lift o (r225PminusCoords c))) = r225P55Jdiag o (r225P55Lift o c) := by
  rw [r226_P55_i,r226_P55_minus_i,r226_P55_lift_add,r226_J_spectral_coordinates,r225_P55_Jdiag_coordinates]

end LocalStar.Rootless
