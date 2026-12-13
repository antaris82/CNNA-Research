import Rootless_Global.G354EmbeddedBinaryCut

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaBinaryChildFirst : Child omegaBinaryAlphabet :=
  Child.first (TreeN.zero_lt_succ TreeN.one)

def omegaBinaryChildSecond : Child omegaBinaryAlphabet :=
  Child.second (TreeN.lt_succ_self TreeN.one)

theorem omegaBinaryChildFirst_ne_second : omegaBinaryChildFirst ≠ omegaBinaryChildSecond :=
  Child.first_ne_second (TreeN.zero_lt_succ TreeN.one)
    (TreeN.lt_succ_self TreeN.one)

def omegaBinaryPairEmbedding (c₀ c₁ : TreeN)
    (c : Child omegaBinaryAlphabet) : TreeN :=
  if _h : c.idx = TreeN.zero then c₀ else c₁

theorem omegaBinaryPairEmbedding_first (c₀ c₁ : TreeN) :
    omegaBinaryPairEmbedding c₀ c₁ omegaBinaryChildFirst = c₀ := by
  change (if h : TreeN.zero = TreeN.zero then c₀ else c₁) = c₀
  rw [dite_eq_left rfl]

theorem omegaBinaryPairEmbedding_second (c₀ c₁ : TreeN) :
    omegaBinaryPairEmbedding c₀ c₁ omegaBinaryChildSecond = c₁ := by
  change (if h : TreeN.one = TreeN.zero then c₀ else c₁) = c₁
  exact dite_eq_right (TreeN.succ_ne_zero TreeN.zero)

/-- Every binary child has index `0` or `1`. -/
theorem omegaBinaryChild_idx_cases (x : Child omegaBinaryAlphabet) :
    x.idx = TreeN.zero ∨ x.idx = TreeN.one := by
  cases Child.two_cases x with
  | inl h => exact Or.inl (congrArg Child.idx h)
  | inr h => exact Or.inr (congrArg Child.idx h)

theorem omegaBinaryPairEmbedding_of_idx_zero (c₀ c₁ : TreeN)
    (x : Child omegaBinaryAlphabet) (h : x.idx = TreeN.zero) :
    omegaBinaryPairEmbedding c₀ c₁ x = c₀ :=
  dite_eq_left h

theorem omegaBinaryPairEmbedding_of_idx_one (c₀ c₁ : TreeN)
    (x : Child omegaBinaryAlphabet) (h : x.idx = TreeN.one) :
    omegaBinaryPairEmbedding c₀ c₁ x = c₁ :=
  dite_eq_right (fun h0 => TreeN.succ_ne_zero TreeN.zero (h.symm.trans h0))

theorem omegaBinaryPairEmbedding_injective (c₀ c₁ : TreeN)
    (hne : c₀ ≠ c₁) : Function.Injective (omegaBinaryPairEmbedding c₀ c₁) := by
  intro x y hxy
  cases omegaBinaryChild_idx_cases x with
  | inl hx =>
    cases omegaBinaryChild_idx_cases y with
    | inl hy => exact Child.ext (hx.trans hy.symm)
    | inr hy =>
      rw [omegaBinaryPairEmbedding_of_idx_zero c₀ c₁ x hx,
        omegaBinaryPairEmbedding_of_idx_one c₀ c₁ y hy] at hxy
      exact (hne hxy).elim
  | inr hx =>
    cases omegaBinaryChild_idx_cases y with
    | inl hy =>
      rw [omegaBinaryPairEmbedding_of_idx_one c₀ c₁ x hx,
        omegaBinaryPairEmbedding_of_idx_zero c₀ c₁ y hy] at hxy
      exact (hne hxy.symm).elim
    | inr hy => exact Child.ext (hx.trans hy.symm)

theorem omegaBinaryPairEmbedding_selected (cs : List TreeN)
    (c₀ c₁ : TreeN) (h₀ : InL c₀ cs) (h₁ : InL c₁ cs) :
    ∀ c : Child omegaBinaryAlphabet,
      InL (omegaBinaryPairEmbedding c₀ c₁ c) cs := by
  intro c
  cases omegaBinaryChild_idx_cases c with
  | inl hc =>
    rw [omegaBinaryPairEmbedding_of_idx_zero c₀ c₁ c hc]
    exact h₀
  | inr hc =>
    rw [omegaBinaryPairEmbedding_of_idx_one c₀ c₁ c hc]
    exact h₁

def omegaBinaryChosenCut (root : OmegaNode TreeN.zero)
    (c₀ c₁ : TreeN) (n : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  omegaBinaryEmbeddedCut root (omegaBinaryPairEmbedding c₀ c₁) n

theorem omegaBinaryChosenCut_nodup (root : OmegaNode TreeN.zero)
    (c₀ c₁ : TreeN) (hne : c₀ ≠ c₁) (n : TreeN) :
    NodupL (omegaBinaryChosenCut root c₀ c₁ n) :=
  omegaBinaryEmbeddedCut_nodup root (omegaBinaryPairEmbedding c₀ c₁)
    (omegaBinaryPairEmbedding_injective c₀ c₁ hne) n

theorem omegaBinaryChosenCut_selected (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (c₀ c₁ : TreeN)
    (h₀ : InL c₀ cs) (h₁ : InL c₁ cs)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaBinaryChosenCut root c₀ c₁ n)) :
    ∃ w : OmegaNode TreeN.zero, OmegaSelectedDescendant root cs w ∧
      ∃ c, InL c cs ∧ e = (w, c) :=
  omegaBinaryEmbeddedCut_selected root cs (omegaBinaryPairEmbedding c₀ c₁)
    (omegaBinaryPairEmbedding_selected cs c₀ c₁ h₀ h₁) n e he

theorem omegaBinaryChosenCut_energy_le_global
    (root : OmegaNode TreeN.zero)
    (c₀ c₁ : TreeN) (hne : c₀ ≠ c₁)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero U M) (n : TreeN) :
    omegaEnergyOn TreeN.zero U (omegaBinaryChosenCut root c₀ c₁ n) ≤ M :=
  omegaBinaryEmbeddedCut_energy_le_global root (omegaBinaryPairEmbedding c₀ c₁)
    (omegaBinaryPairEmbedding_injective c₀ c₁ hne) U M hM n

end Rootless
end LocalStar
