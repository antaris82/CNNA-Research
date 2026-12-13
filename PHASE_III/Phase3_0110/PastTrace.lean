import Phase3_0109.TailTrace

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

variable {α β : Type}

theorem p3dh_supernode_defect (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hW : omegaWeightedTotal L w ≠ 𝟘) :
    p3dgTailEnergy L T E w a s k g =
      sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) +
      sumL T (fun x => s x * (omegaWeightedTotal L w *
        ((g x + -omegaWeightedCenter L w a) * (g x + -omegaWeightedCenter L w a)))) +
      sumL E (fun e => k e * ((g e.1 + -g e.2) * (g e.1 + -g e.2))) := by
  unfold p3dgTailEnergy
  have he : sumL T (fun x => s x * omegaWeightedSquareEnergy L w a (g x)) =
      sumL T (fun x => s x * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) +
        s x * (omegaWeightedTotal L w * ((g x + -omegaWeightedCenter L w a) * (g x + -omegaWeightedCenter L w a)))) := by
    apply sumL_congr
    intro x _
    rw [omegaWeightedVariance_atCenter L w a hW,left_distrib]
  rw [he,sumL_add,sumL_mul_right]

theorem p3dh_supernode_minimum (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x) (hW : omegaWeightedTotal L w ≠ 𝟘)
    (hs : ∀ x, InL x T → 𝟘 ≤ s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e) :
    (∃ g : β → QStar, p3dgTailEnergy L T E w a s k g =
      sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a)) ∧
    (∀ g : β → QStar, sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) ≤
      p3dgTailEnergy L T E w a s k g) := by
  refine ⟨⟨fun _ => omegaWeightedCenter L w a, p3dg_tail_constant L T E w a s k _⟩,?_⟩
  intro g
  have h := p3dg_tail_min L T E w a s k g hw hW hs hk
  rw [p3dg_tail_constant] at h
  exact h

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dh_supernode_defect
#print axioms LocalStar.Rootless.p3dh_supernode_minimum
