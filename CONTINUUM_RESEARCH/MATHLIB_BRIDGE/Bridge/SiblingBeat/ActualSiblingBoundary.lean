import Phase3_0203.FoilSiblingChartEnergy
-- CL-95 (claim 1fcb5aa780774077b5c8e3ccafc98b91): accepted candidate ActualSiblingBoundary.lean, body verbatim; integrated as comparison module Bridge.SiblingBeat.ActualSiblingBoundary.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

private theorem ewBeat_count_ones {ι : Type} (L : List ι) :
    sumL L (fun _ => (𝟙 : QStar)) = natCast (K := QStar) (Word.depth L) := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      change 𝟙 + sumL L (fun _ => 𝟙) = 𝟙 + natCast (K := QStar) (Word.depth L)
      rw [ih]

theorem ff_ew_sibling_actual_full_boundary (p : OmegaNode TreeN.zero) (k : TreeN)
    (L : List (Child (r248Arity k))) (hn : NodupL L) (hl : Word.depth L = r248Arity k) :
    ffMCSiblingChart p k L (fun _ => 𝟙) = omegaHaarCompletion_zero p := by
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_zero_pinned]
    apply (omegaHaarCompletion_energy_zero_iff p _).mp
    rw [ff_mc_sibling_chart_energy p k L hn,ewBeat_count_ones,hl]
    have hr : r249P k = natCast (K := QStar) (r248Arity k) := rfl
    have hh : sumL L (fun _ => (𝟙 : QStar) *
        (inv (r249M k) * (r249P k * 𝟙 + -natCast (K := QStar) (r248Arity k)))) = 𝟘 := by
      rw [hr]
      simp only [mul_one,add_neg_cancel,mul_zero,sumL_zero]
    rw [hh,ofQ_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_sibling_actual_full_boundary
