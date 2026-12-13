import Phase3_0056.ShellLimit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cnHurwitzSquarePartial (b n : TreeN) : TreeR QStar :=
  SComplex.sumRL (p3gPrefix n) (fun i => TreeR.ofQ (inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (b+i)))) : QStar) *
    inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (b+i)))) : QStar)))

theorem p3cn_hurwitz_partial_identification (b n : TreeN) : p3cnHurwitzSquarePartial b n = p3bfInvSquarePartial b n := by
  rfl

theorem p3cn_hurwitz_square_limit (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : Child (r248Arity b)) :
    TreeR.ConvergesTo (fun n => p3cnHurwitzSquarePartial b n)
      (p3bfKappa o b x ρ c + TreeR.ofQ (p3bfHalfRecip b)) := by
  rw [show (fun n => p3cnHurwitzSquarePartial b n) = (fun n => p3bfInvSquarePartial b n) from
    funext (p3cn_hurwitz_partial_identification b)]
  exact p3bf_inv_square_series_converges o b x ρ c

theorem p3cn_hurwitz_square_unique (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
    (c : Child (r248Arity b)) (z : TreeR QStar) (hz : TreeR.ConvergesTo (fun n => p3cnHurwitzSquarePartial b n) z) :
    z = p3bfKappa o b x ρ c + TreeR.ofQ (p3bfHalfRecip b) :=
  TreeR.limit_unique hz (p3cn_hurwitz_square_limit o b x ρ c)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cnHurwitzSquarePartial
#print axioms LocalStar.Rootless.p3cn_hurwitz_partial_identification
#print axioms LocalStar.Rootless.p3cn_hurwitz_square_limit
#print axioms LocalStar.Rootless.p3cn_hurwitz_square_unique
