import Phase3_0099.RankFamilyBridge

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair

theorem ff_cross_eta_distinct_pair (o : N) (b : TreeN) (c d : Child (r248Arity b)) (h : d ≠ c) :
    B o (r249Eta o b [c]) (r249Eta o b [d]) = TreeR.ofQ (-inv (r249M b)) := by
  rw [p3cw_eta_root_pair,r249_amp_other b c d h]

theorem ff_cross_eta_triangle (o : N) (b : TreeN) (c d e : Child (r248Arity b))
    (hcd : d ≠ c) (hde : e ≠ d) (hec : c ≠ e) :
    (B o (r249Eta o b [c]) (r249Eta o b [d]) * B o (r249Eta o b [d]) (r249Eta o b [e])) *
      B o (r249Eta o b [e]) (r249Eta o b [c]) =
    (TreeR.ofQ (-inv (r249M b)) * TreeR.ofQ (-inv (r249M b))) * TreeR.ofQ (-inv (r249M b)) := by
  rw [ff_cross_eta_distinct_pair o b c d hcd,ff_cross_eta_distinct_pair o b d e hde,
    ff_cross_eta_distinct_pair o b e c hec]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cross_eta_distinct_pair
#print axioms LocalStar.Rootless.ff_cross_eta_triangle
