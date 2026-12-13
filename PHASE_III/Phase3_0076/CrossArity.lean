import Phase3_0076.MarkingVector

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => p3boMarkedNormal p
local notation "C" => r164EdgeCoord p
local notation "U" => r163EdgeUnit p
local notation "sc" => omegaHaarCompletion_scale p
local notation "df" => omegaHaarCompletion_difference p

theorem p3bz_mark_extension_vector (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) :
    df (N v (c::cs)) (N v cs) = U (v,c) := by
  apply omegaHaarCompletion_pair_ext p
  intro X
  rw [omegaHaarCompletion_pair_difference_right,p3bx_marked_pair_formula,p3bx_marked_pair_formula]
  let a := C X (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  let t := SComplex.sumRL (omegaMarkedStarEdges v cs) (C X)
  change (-a+(C X (v,c)+t)) + -(-a+t) = C X (v,c)
  rw [neg_add,neg_neg,add_add_add_comm (-a) (C X (v,c)+t) a (-t),neg_add_cancel,zero_add,
    add_assoc,add_neg_cancel,add_zero]

theorem p3bz_cross_fit_vector (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) :
    df (p3bzLocalFit p v c cs) (p3bzLocalFit p v c ds) =
      sc (TreeR.ofQ (natCast (countL cs)) + -TreeR.ofQ (natCast (countL ds))) (U (v,c)) := by
  rw [p3bz_local_fit_vector p v c cs,p3bz_local_fit_vector p v c ds]
  apply omegaHaarCompletion_pair_ext p
  intro X
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  let a : TreeR QStar := TreeR.ofQ (natCast (countL cs))
  let b : TreeR QStar := TreeR.ofQ (natCast (countL ds))
  let z := E X (U (v,c))
  let w := E X (U (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v))
  change (a*z + -w) + -(b*z + -w) = (a + -b)*z
  rw [neg_add,neg_neg,add_add_add_comm (a*z) (-w) (-(b*z)) w,neg_add_cancel,add_zero,
    right_distrib,neg_mul]

theorem p3bz_cross_fit_unit (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hne : countL cs ≠ countL ds) :
    sc (TreeR.ofQ (inv (natCast (countL cs) + -natCast (countL ds))))
      (df (p3bzLocalFit p v c cs) (p3bzLocalFit p v c ds)) = U (v,c) := by
  let a : QStar := natCast (countL cs) + -natCast (countL ds)
  have ha : a ≠ 𝟘 := fun h => hne (natCast_injective (K := QStar) (CRing.eq_of_add_neg_eq_zero h))
  rw [p3bz_cross_fit_vector,omegaHaarCompletion_scale_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]
  change sc (TreeR.ofQ (inv a * a)) (U (v,c)) = U (v,c)
  rw [inv_mul_cancel' ha,TreeR.ofQ_one,omegaHaarCompletion_scale_one]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bz_mark_extension_vector
#print axioms LocalStar.Rootless.p3bz_cross_fit_vector
#print axioms LocalStar.Rootless.p3bz_cross_fit_unit
