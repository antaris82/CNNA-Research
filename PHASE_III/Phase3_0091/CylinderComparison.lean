import Rootless_Global.G376CylinderHaarRefinement

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

def p3coCylinderIntegral (q : TreeN) : TreeN → (Word (Child q) → QStar) → QStar
  | [], f => f []
  | _::n, f => inv (natCast q) * FinSum.sumC q (fun c => p3coCylinderIntegral q n (fun w => f (c::w)))

theorem p3co_cylinder_integral_weight (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    p3coCylinderIntegral q n f = omegaSectorCylinderWeight q n * omegaWordLevelSum q n f := by
  induction n generalizing f with
  | nil => change f [] = inv (𝟙 : QStar) * f []; rw [inv_one,one_mul]
  | cons c n ih =>
    cases c
    change inv (natCast q) * FinSum.sumC q (fun c => p3coCylinderIntegral q n (fun w => f (c::w))) = _
    rw [FinSum.sumC_congr (fun c => ih (fun w => f (c::w))),FinSum.sumC_mul_left,← mul_assoc]
    have hw : inv (natCast q) * omegaSectorCylinderWeight q n = omegaSectorCylinderWeight q (TreeN.succ n) := by
      apply TField.mul_left_cancel' (ne_zero_of_pos hq)
      rw [← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos hq),one_mul,omegaSectorCylinderWeight_step q hq n]
    rw [hw]; rfl

theorem p3co_cylinder_integral_pair (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    p3coCylinderIntegral q n (fun w => f w * g w) = omegaCylinderPair q n f g :=
  p3co_cylinder_integral_weight q n hq _

theorem p3co_cylinder_integral_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    p3coCylinderIntegral q (TreeN.succ n) (fun w => omegaCylinderLiftOne f w * omegaCylinderLiftOne g w) =
      p3coCylinderIntegral q n (fun w => f w * g w) := by
  rw [p3co_cylinder_integral_pair q (TreeN.succ n) hq,p3co_cylinder_integral_pair q n hq]
  exact omegaCylinderPair_refinement_isometry q n hq f g

theorem p3co_cylinder_integral_one (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    p3coCylinderIntegral q n (fun _ => 𝟙) = 𝟙 := by
  rw [p3co_cylinder_integral_weight q n hq,omegaWordLevelSum_const,mul_one]
  unfold omegaSectorCylinderWeight
  exact LocalStar.inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3coCylinderIntegral
#print axioms LocalStar.Rootless.p3co_cylinder_integral_weight
#print axioms LocalStar.Rootless.p3co_cylinder_integral_pair
#print axioms LocalStar.Rootless.p3co_cylinder_integral_refine
#print axioms LocalStar.Rootless.p3co_cylinder_integral_one
