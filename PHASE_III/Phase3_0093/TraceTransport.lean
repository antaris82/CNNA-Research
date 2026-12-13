import LocalStar.ResponseFullLieTransport

open CSR CRing TField FinSum
namespace LocalStar.Rootless
open FullLie

def p3cqChildTrace {b : TreeN} (A : COp b) : QStar := sumC b (fun i => A i i)

theorem p3cq_trace_cyclic {b : TreeN} (A B : COp b) :
    p3cqChildTrace (mulC A B) = p3cqChildTrace (mulC B A) := by
  change sumC b (fun i => sumC b (fun j => A i j * B j i)) =
    sumC b (fun j => sumC b (fun i => B j i * A i j))
  rw [sumC_swap b b (fun i j => A i j * B j i)]
  exact sumC_congr (fun j => sumC_congr (fun i => mul_comm _ _))

theorem p3cq_trace_similarity {b : TreeN} (A U V : COp b) (h : mulC V U = idC) :
    p3cqChildTrace (mulC (mulC U A) V) = p3cqChildTrace A := by
  rw [p3cq_trace_cyclic (mulC U A) V,← mulC_assoc V U A,h,idC_mulC]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cqChildTrace
#print axioms LocalStar.Rootless.p3cq_trace_cyclic
#print axioms LocalStar.Rootless.p3cq_trace_similarity
