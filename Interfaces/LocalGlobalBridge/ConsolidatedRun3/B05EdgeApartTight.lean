import Rootless_Global.G593HaarFiniteEdgeProjection
import TreeAnalysis.RealOrderApartness

namespace LocalStar.Rootless.Run3

def edgeApart (p : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∃ e, TreeR.RApart (r164EdgeCoord p U e) (r164EdgeCoord p V e)

theorem edgeApart_tight (p : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion p) :
    ¬ edgeApart p U V ↔ U = V := by
  constructor
  · intro h
    apply r164EdgeCoord_ext p U V
    intro e
    exact TreeR.eq_of_not_apart (fun hw => h ⟨e, hw⟩)
  · intro h
    obtain rfl := h
    rintro ⟨e, he⟩
    exact TreeR.apart_irrefl _ he

theorem edgeApart_symmetric (p : OmegaNode TreeN.zero) (U V : OmegaHaarNamedEnergyCompletion p) :
    edgeApart p U V → edgeApart p V U := by
  rintro ⟨e, he⟩
  exact ⟨e, TreeR.apart_symm he⟩

theorem edgeApart_cotransitive (p : OmegaNode TreeN.zero) (U V W : OmegaHaarNamedEnergyCompletion p)
    (h : edgeApart p U V) : edgeApart p U W ∨ edgeApart p W V := by
  obtain ⟨e, he⟩ := h
  rcases TreeR.apart_cotrans (r164EdgeCoord p W e) he with h₁ | h₂
  · exact Or.inl ⟨e, h₁⟩
  · exact Or.inr ⟨e, h₂⟩

end LocalStar.Rootless.Run3

#check @LocalStar.Rootless.Run3.edgeApart_tight
#check @LocalStar.Rootless.Run3.edgeApart_symmetric
#check @LocalStar.Rootless.Run3.edgeApart_cotransitive
#print axioms LocalStar.Rootless.Run3.edgeApart_tight
#print axioms LocalStar.Rootless.Run3.edgeApart_symmetric
#print axioms LocalStar.Rootless.Run3.edgeApart_cotransitive
