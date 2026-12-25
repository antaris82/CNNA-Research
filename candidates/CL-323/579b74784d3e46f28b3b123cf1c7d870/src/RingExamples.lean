import NativeRingMacro
open CSR CRing LocalStar

namespace CNNA.RingExamples
variable {K : Type} [CRing K]

theorem difference (x y : K) :
    (x+y)*(x + -y) = (x*x) + -(y*y) := by cnna27_ring

theorem square_completion (z x y : K) :
    z*(x*x) + (z*x + -((𝟙+z)*y))*(z*x + -((𝟙+z)*y)) =
      z*(𝟙+z)*((x + -y)*(x + -y)) + (𝟙+z)*(y*y) := by
  cnna27_ring_fast

theorem ready_distance (r u t : QStar) :
    ((r+u) + -(r+u)) + -((r+u) + -(r+u+t)) = t := by cnna27_ring

theorem loaded_distance (r u t : QStar) :
    ((r+u) + -u) + -(u + -(r+u+t)) = t+(r+r) := by cnna27_ring

theorem repeated_atom (f : K → K) (x y : K) :
    (f x + f y) * (f x + f y) =
      f x * f x + (𝟙 + 𝟙) * (f x * f y) + f y * f y := by
  cnna27_ring

theorem no_atoms : (𝟙 : K) + -𝟙 = 𝟘 := by cnna27_ring_fast

end CNNA.RingExamples
