import Phase3_0154.ExteriorFixedDescent
import Phase3_0154.ExteriorFixedSibling
import Phase3_0154.ExteriorJoin
import Phase3_0154.ExteriorRelay
import Phase3_0154.ExteriorWordBridge
open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_rebase
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

theorem ff_actual_descent (o : N) : p3exActualWord o CNNAExterior.descent (e o []) = e o [c₀] := by
    have h := p3ex_actual_fold o CNNAExterior.descent (𝟙,𝟘,𝟘,𝟘,𝟘)
    rw [ff_closed_descent] at h
    simpa only [p3exEvalQ,TreeR.ofQ_zero,TreeR.ofQ_one,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] using h

theorem ff_actual_sibling (o : N) : p3exActualWord o CNNAExterior.word (e o [c₀]) = omegaHaarCompletion_neg o (e o [c₁]) := by
    have h := p3ex_actual_fold o CNNAExterior.word (𝟘,𝟙,𝟘,𝟘,𝟘)
    rw [ff_closed_sibling] at h
    simp only [p3exEvalQ,TreeR.ofQ_zero,TreeR.ofQ_one,TreeR.ofQ_neg,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at h
    have hn : omegaHaarCompletion_scale o (-𝟙 : TreeR QStar) (e o [c₁]) = omegaHaarCompletion_neg o (e o [c₁]) := by
        apply omegaHaarCompletion_pair_ext o
        intro w
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]
    exact h.trans hn

def ffDescentCuts (o : N) : List OmegaHaarAnchorIndex :=
    CNNAExterior.descent.map (p3exCut o)

theorem ff_descent_cuts (o : N) :
    p3exRunCuts o (ffDescentCuts o) (e o []) = e o [c₀] := by
    unfold p3exRunCuts ffDescentCuts
    rw [← p3ex_actual_word_existing]
    exact ff_actual_descent o

theorem ff_relay_exact (p o : N) (n : TreeN) :
    p3exRunCuts p (p3exRelayCuts ffDescentCuts o n) (B o p (e o [])) =
        B (p3exRelayAnchor o n) p (e (p3exRelayAnchor o n) []) :=
    p3ex_relay_endpoint p o n ffDescentCuts ff_descent_cuts

theorem ff_relay_length (o : N) (n : TreeN) :
    LocalStar.countL (p3exRelayCuts ffDescentCuts o n) = n * LocalStar.countL CNNAExterior.descent := by
    apply p3ex_relay_count o n (LocalStar.countL CNNAExterior.descent) ffDescentCuts
    intro t
    exact p3ps_count_map (p3exCut t) CNNAExterior.descent

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_actual_descent
#print axioms LocalStar.Rootless.ff_actual_sibling
#print axioms LocalStar.Rootless.ff_descent_cuts
#print axioms LocalStar.Rootless.ff_relay_exact
#print axioms LocalStar.Rootless.ff_relay_length
