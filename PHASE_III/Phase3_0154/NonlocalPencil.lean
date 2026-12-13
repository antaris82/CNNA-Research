import Phase3_0152.PrimitiveWordEval
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "q5" => TreeN.succ TreeN.two

private theorem p3nl_fiveLeft :
    (r249P TreeN.zero + 𝟙) * ((natCast (r248Arity q5) : QStar) + -𝟙) =
        ((𝟙+𝟙)+𝟙) * ((𝟙+𝟙)*(𝟙+𝟙)) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

private theorem p3nl_fiveRight :
    (natCast (r248Arity q5) : QStar) + -(r249P TreeN.zero) = ((𝟙+𝟙)+𝟙) := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem p3nl_quinary_angle (k : TreeN) :
    (((𝟙+𝟙)*(𝟙+𝟙)) : QStar) * r249Lambda TreeN.zero q5 k =
        𝟙 + -(omegaNoteDecay TreeN.one k * omegaNoteDecay TreeN.one k) := by
    have h := r249C_lambda_closed TreeN.zero q5 k
    rw [p3nl_fiveLeft,p3nl_fiveRight,mul_assoc] at h
    have h3 : (((𝟙+𝟙)+𝟙) : QStar) = natCast (TreeN.succ TreeN.two) := by
        exact of_decide_eq_true (inst := decEqK _ _) rfl
    have hne : (((𝟙+𝟙)+𝟙) : QStar) ≠ 𝟘 := h3 ▸ TField.natCast_succ_ne_zero TreeN.two
    exact mul_left_cancel' hne h

theorem p3nl_common_ancestor_dark (o : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (s t u v : R248Word b) (c f : Child (r248Arity b))
    (F J : TreeN → QStar)
    (hF : FinSum.sumC (r248Arity b) (fun j => F j.idx) = 𝟘)
    (hJ : FinSum.sumC (r248Arity b) (fun j => J j.idx) = 𝟘)
    (hw : appL (appL s [c]) u = appL (appL t [f]) v) :
    P o (r249Deep o b d (appL (appL s [c]) u))
      (D o (S o (TreeR.ofQ (r249Coeff b J f t)) (r249Block o b u F))
           (S o (TreeR.ofQ (r249Coeff b F c s)) (r249Block o b v J))) = Z o := by
    have h₁ := r249_Q_ancestor o b d hd s c u F hF
    have h₂ := r249_Q_ancestor o b d hd t f v J hJ
    rw [← hw] at h₂
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,h₁,h₂,omegaHaarCompletion_scale_mul,
        omegaHaarCompletion_scale_mul]
    rw [mul_comm (TreeR.ofQ (r249Coeff b J f t)) (TreeR.ofQ (r249Coeff b F c s))]
    exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

abbrev p3nlPencilWord (o : N) (xs : List OmegaHaarAnchorIndex) (x : H o) : H o :=
    p3psWord o xs x

theorem p3nl_pencil_sign (o : N) (b : TreeN) (π : R248Word b)
    (xs : List OmegaHaarAnchorIndex) (x : H o)
    (hb : P o (r249Base o b) x = x)
    (hd : ∀ d, TreeN.PathLE b d → P o (r249Deep o b d π) x = Z o)
    (hw : ∀ a, a ∈ xs → a = r249Base o b ∨
        ∃ d, TreeN.PathLE b d ∧ a = r249Deep o b d π) :
    p3nlPencilWord o xs x = x ∨ p3nlPencilWord o xs x = G o x := by
    induction xs generalizing x with
    | nil => exact Or.inl rfl
    | cons a xs ih =>
        have ht : ∀ k, k ∈ xs → k = r249Base o b ∨
            ∃ d, TreeN.PathLE b d ∧ k = r249Deep o b d π :=
            fun k hk => hw k (List.mem_cons_of_mem _ hk)
        rcases hw a (List.mem_cons_self ..) with h | ⟨d,hbd,h⟩
        · subst a
          change p3nlPencilWord o xs (R o (r249Base o b) x) = x ∨
              p3nlPencilWord o xs (R o (r249Base o b) x) = G o x
          rw [r234_reflection_fixed o _ _ hb]
          exact ih x hb hd ht
        · subst a
          change p3nlPencilWord o xs (R o (r249Deep o b d π) x) = x ∨
              p3nlPencilWord o xs (R o (r249Deep o b d π) x) = G o x
          rw [r234_reflection_zero_mode o _ _ (hd d hbd)]
          have hbn : P o (r249Base o b) (G o x) = G o x := by
              rw [omegaHaarCompletion_reminimize_neg,hb]
          have hdn (e : TreeN) (he : TreeN.PathLE b e) :
              P o (r249Deep o b e π) (G o x) = Z o := by
              rw [omegaHaarCompletion_reminimize_neg, hd e he]
              apply omegaHaarCompletion_pair_ext o
              intro y
              rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
          rcases ih (G o x) hbn hdn ht with hh | hh
          · exact Or.inr hh
          · left
            rw [hh]
            apply omegaHaarCompletion_pair_ext o
            intro y
            rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem p3nl_ancestor_contrast_sign (o : N) (b : TreeN)
    (s t u v : R248Word b) (c f : Child (r248Arity b))
    (F J : TreeN → QStar)
    (hF : FinSum.sumC (r248Arity b) (fun j => F j.idx) = 𝟘)
    (hJ : FinSum.sumC (r248Arity b) (fun j => J j.idx) = 𝟘)
    (hw : appL (appL s [c]) u = appL (appL t [f]) v)
    (xs : List OmegaHaarAnchorIndex)
    (hs : ∀ a, a ∈ xs → a = r249Base o b ∨
        ∃ d, TreeN.PathLE b d ∧ a = r249Deep o b d (appL (appL s [c]) u)) :
    let x := D o (S o (TreeR.ofQ (r249Coeff b J f t)) (r249Block o b u F))
                 (S o (TreeR.ofQ (r249Coeff b F c s)) (r249Block o b v J))
    p3nlPencilWord o xs x = x ∨ p3nlPencilWord o xs x = G o x := by
    intro x
    apply p3nl_pencil_sign o b (appL (appL s [c]) u) xs x
    · unfold x
      rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,r249C_block_fixed,r249C_block_fixed]
    · intro d hd
      exact p3nl_common_ancestor_dark o b d hd s t u v c f F J hF hJ hw
    · exact hs

private theorem p3nl_cubic_cert :
    polyCheck
      (PE.one + -(((PE.one+PE.one)*(PE.one+PE.one)) *
        (PE.var TreeN.zero*PE.var TreeN.zero*PE.var TreeN.zero) +
        -(((PE.one+PE.one)+PE.one)*PE.var TreeN.zero)))
      ((PE.one + -(PE.var TreeN.zero)) *
        ((PE.one+(PE.one+PE.one)*PE.var TreeN.zero) *
        (PE.one+(PE.one+PE.one)*PE.var TreeN.zero))) = true := by
    decide +kernel

theorem p3nl_cubic_error (x : QStar) :
    𝟙 + -((((𝟙+𝟙)*(𝟙+𝟙)) * (x*x*x)) + -(((𝟙+𝟙)+𝟙)*x)) =
      (𝟙 + -x) * ((𝟙+(𝟙+𝟙)*x)*(𝟙+(𝟙+𝟙)*x)) :=
    polyCheck_sound (ρ := lookup [x]) p3nl_cubic_cert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3nl_quinary_angle
#print axioms LocalStar.Rootless.p3nl_common_ancestor_dark
#print axioms LocalStar.Rootless.p3nl_pencil_sign
#print axioms LocalStar.Rootless.p3nl_cubic_error

#print axioms LocalStar.Rootless.p3nl_ancestor_contrast_sign
