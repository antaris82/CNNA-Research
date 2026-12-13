module

public import LocalStar.ResponseGenesisBirthInnovationProjection
public import LocalStar.ResponseGenesisBirthInnovationHistorical

@[expose] public section

namespace LocalStar
namespace PLie

theorem b23w_shared_birth_triplet :
    b23tEffectiveUpdateGoal ∧
    b23tHistoricalLeafGoal ∧
    b23tMixedInnovationGoal :=
  ⟨b23v_effective_update, b23w_historical_leaf, b23w_mixed_innovation⟩

end PLie
end LocalStar
