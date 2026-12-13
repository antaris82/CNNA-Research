import Phase3_0202.FoilMultiChannelSpectrum

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open SComplex

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy

theorem ff_mc_sibling_chart_gram_read (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) (j : Child (r248Arity k)) (hj : InL j L) :
    B p (ffMCSiblingChart p k L f) (ffMCSibV p k j) =
      ofQ (inv (r249M k)*(r249P k*f j+ -sumL L f)) := by
    rw [omegaHaarCompletion_pair_comm p (ffMCSiblingChart p k L f)]
    unfold ffMCSiblingChart
    rw [p3b_finite_linear_sum_pair]
    calc
        _ = sumRL L (fun i => ofQ (r249Amplitude k i j.idx*f i)) := by
            apply sumRL_congr
            intro i _
            rw [omegaHaarCompletion_pair_comm p (ffMCSibV p k j) (ffMCSibV p k i)]
            change ofQ (f i)*B p (r249Block p k [] (r249Amplitude k i)) (r249Eval p k [] j) = _
            rw [r249_eval_pair p k [] j _ (r249_amp_balanced k i),ofQ_mul,mul_comm (ofQ (f i))]
        _ = _ := by rw [sumRL_ofQ,ff_mc_sibling_gram_row k L hL j hj f]

theorem ff_mc_sibling_chart_energy (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hL : NodupL L) (f : Child (r248Arity k) → QStar) :
    E p (ffMCSiblingChart p k L f) =
      ofQ (sumL L (fun j => f j*(inv (r249M k)*(r249P k*f j+ -sumL L f)))) := by
    rw [← omegaHaarCompletion_pair_self]
    change B p (ffMCSiblingChart p k L f) (p3bFiniteLinearSum p L (ffMCSibV p k) (fun i => ofQ (f i))) = _
    rw [p3b_finite_linear_sum_pair,← sumRL_ofQ]
    apply sumRL_congr
    intro j hj
    rw [ff_mc_sibling_chart_gram_read p k L hL f j hj,← ofQ_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_sibling_chart_gram_read
#print axioms LocalStar.Rootless.ff_mc_sibling_chart_energy
