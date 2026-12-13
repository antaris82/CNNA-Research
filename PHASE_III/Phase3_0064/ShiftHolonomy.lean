import Phase3_0062.LineHolonomy
import Phase3_0059.ShiftDefect

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "T" => p3bhPairShift o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "h" => p3hHermitian o b x ρ

theorem p3bn_shift_hermitian (A B : V) : h (T A) (T B) = h A B := by
  unfold p3hHermitian
  rw [← p3bi_shift_J o b x ρ A]
  apply Prod.ext
  · exact p3bh_shift_pair o b x ρ A B
  · exact p3bh_shift_pair o b x ρ (J A) B

theorem p3bn_shift_bargmann (A : V) :
    p3blBargmann o b x ρ A (T A) (T (T A)) =
      r173RotationMul (h A (T A)) (r173RotationMul (h A (T A)) (r173RotationInv (h A (T (T A))))) := by
  unfold p3blBargmann
  rw [p3bn_shift_hermitian o b x ρ A (T A),p3h_hermitian_conjugate o b x ρ A (T (T A))]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bn_shift_hermitian
#print axioms LocalStar.Rootless.p3bn_shift_bargmann
