import Rootless_Global.G56WeightedFiniteVariance

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

variable {α β : Type}

def p3dgTailEnergy (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar) : QStar :=
  sumL T (fun x => s x * omegaWeightedSquareEnergy L w a (g x)) +
    sumL E (fun e => k e * ((g e.1 + -g e.2) * (g e.1 + -g e.2)))

theorem p3dg_tail_constant (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (z : QStar) :
    p3dgTailEnergy L T E w a s k (fun _ => z) =
      sumL T s * omegaWeightedSquareEnergy L w a z := by
  have hz : sumL E (fun e => k e * ((z + -z) * (z + -z))) = 𝟘 := by
    calc
      _ = sumL E (fun _ => (𝟘 : QStar)) := by
        apply sumL_congr
        intro e _
        rw [add_neg_cancel,mul_zero,mul_zero]
      _ = _ := sumL_zero E
  unfold p3dgTailEnergy
  rw [sumL_mul_right,hz,add_zero]

theorem p3dg_tail_min (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x) (hW : omegaWeightedTotal L w ≠ 𝟘)
    (hs : ∀ x, InL x T → 𝟘 ≤ s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e) :
    p3dgTailEnergy L T E w a s k (fun _ => omegaWeightedCenter L w a) ≤
      p3dgTailEnergy L T E w a s k g := by
  rw [p3dg_tail_constant]
  unfold p3dgTailEnergy
  have h₁ : sumL T s * omegaWeightedSquareEnergy L w a (omegaWeightedCenter L w a) ≤
      sumL T (fun x => s x * omegaWeightedSquareEnergy L w a (g x)) := by
    rw [← sumL_mul_right]
    apply sumL_le
    intro x hx
    exact TOField.mul_le_mul_of_nonneg_left (hs x hx) (omegaWeightedSquareEnergy_min L w a hw hW (g x))
  have h₂ : (𝟘 : QStar) ≤ sumL E (fun e => k e * ((g e.1 + -g e.2) * (g e.1 + -g e.2))) := by
    apply sumL_nonneg
    intro e he
    exact mul_nonneg (hk e he) (mul_self_nonneg _)
  have ht := add_le_add h₁ h₂
  rw [add_zero] at ht
  exact ht

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dgTailEnergy
#print axioms LocalStar.Rootless.p3dg_tail_constant
#print axioms LocalStar.Rootless.p3dg_tail_min
