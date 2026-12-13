import Foundation.ListSums

open CSR CRing TField ListOps
namespace LocalStar.Rootless

def p3cqNetworkDivergence {V E : Type} [DecidableEq V] (L : List E)
    (s t : E → V) (I : E → QStar) (v : V) : QStar :=
  sumL L (fun e => (pt (t e) v + -pt (s e) v)*I e)

theorem p3cq_network_incidence_pair {V E : Type} [DecidableEq V] (N : List V) (L : List E)
    (hn : NodupL N) (s t : E → V) (hs : ∀ e, InL e L → InL (s e) N)
    (ht : ∀ e, InL e L → InL (t e) N) (u : V → QStar) (I : E → QStar) :
    sumL N (fun v => p3cqNetworkDivergence L s t I v * u v) =
      sumL L (fun e => (u (t e) + -u (s e))*I e) := by
  unfold p3cqNetworkDivergence
  calc
    _ = sumL N (fun v => sumL L (fun e => ((pt (t e) v + -pt (s e) v)*I e)*u v)) :=
      sumL_congr (fun v _ => (sumL_mul_right L (u v) _).symm)
    _ = sumL L (fun e => sumL N (fun v => ((pt (t e) v + -pt (s e) v)*I e)*u v)) :=
      sumL_swap N L _
    _ = _ := by
      apply sumL_congr
      intro e he
      have h : sumL N (fun v => ((pt (t e) v + -pt (s e) v)*I e)*u v) =
          sumL N (fun v => (pt (t e) v*u v + -(pt (s e) v*u v))*I e) := by
        apply sumL_congr
        intro v _
        rw [mul_right_comm (pt (t e) v + -pt (s e) v) (I e) (u v),right_distrib,neg_mul]
      rw [h,sumL_mul_right,sumL_sub,sumL_pt_mem hn (ht e he),sumL_pt_mem hn (hs e he)]

theorem p3cq_network_perturbation {V E : Type} [DecidableEq V] (N : List V) (L : List E)
    (hn : NodupL N) (s t : E → V) (hs : ∀ e, InL e L → InL (s e) N)
    (ht : ∀ e, InL e L → InL (t e) N)
    (R S : E → QStar) (u v w : V → QStar) (I J K : E → QStar)
    (hu : ∀ e, InL e L → u (t e) + -u (s e) = R e * I e)
    (hv : ∀ e, InL e L → v (t e) + -v (s e) = S e * J e)
    (hw : ∀ e, InL e L → w (t e) + -w (s e) = S e * K e)
    (hdiv : ∀ a, InL a N → p3cqNetworkDivergence L s t I a = p3cqNetworkDivergence L s t J a) :
    sumL N (fun a => p3cqNetworkDivergence L s t K a * (v a + -u a)) =
      sumL L (fun e => (S e + -R e)*I e*K e) := by
  have work (U : V → QStar) (F : E → QStar) := p3cq_network_incidence_pair N L hn s t hs ht U F
  have h1 : sumL N (fun a => p3cqNetworkDivergence L s t K a * v a) =
      sumL L (fun e => S e*I e*K e) := by
    rw [work v K]
    calc
      _ = sumL L (fun e => (w (t e) + -w (s e))*J e) := by
        apply sumL_congr
        intro e he
        rw [hv e he,hw e he,mul_right_comm]
      _ = sumL N (fun a => p3cqNetworkDivergence L s t J a * w a) := (work w J).symm
      _ = sumL N (fun a => p3cqNetworkDivergence L s t I a * w a) :=
        sumL_congr (fun a ha => by rw [hdiv a ha])
      _ = _ := by
        rw [work w I]
        exact sumL_congr (fun e he => by rw [hw e he,mul_right_comm])
  have h2 : sumL N (fun a => p3cqNetworkDivergence L s t K a * u a) =
      sumL L (fun e => R e*I e*K e) := by
    rw [work u K]
    exact sumL_congr (fun e he => by rw [hu e he])
  calc
    _ = sumL N (fun a => p3cqNetworkDivergence L s t K a * v a +
      -(p3cqNetworkDivergence L s t K a * u a)) :=
      sumL_congr (fun a _ => by rw [left_distrib,mul_neg])
    _ = sumL L (fun e => S e*I e*K e) + -sumL L (fun e => R e*I e*K e) := by
      rw [sumL_sub,h1,h2]
    _ = _ := by
      rw [← sumL_sub]
      exact sumL_congr (fun e _ => by rw [right_distrib,neg_mul,right_distrib,neg_mul])

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cqNetworkDivergence
#print axioms LocalStar.Rootless.p3cq_network_incidence_pair
#print axioms LocalStar.Rootless.p3cq_network_perturbation
