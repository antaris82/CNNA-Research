module

public import LocalStar.Duality

@[expose] public section

/-!
# Task 18 — finite algebraic reflexivity of the local-star carrier

The accepted sources prove `V* ≅ V` for the labelled star carrier `V = LV b → QStar`
(`lin_repr`, `coef_unique`).  The closure audit (level F9-DUAL) found no explicit statement of
**finite-dimensional reflexivity**, i.e. that every linear functional on the algebraic dual `V*`
is evaluation at a unique vector.  This module proves it directly from `lin_repr` (Task 18,
§45 A).  It is purely algebraic: no topology and no continuity notion is involved, so nothing
here concerns continuous duals.

* `IsLin2 Φ`: `Φ : (V → QStar) → QStar` is additive and homogeneous **on linear functionals**
  (the hypotheses quantify over `IsLin` arguments only, i.e. `Φ` is a linear functional on `V*`).
* `evalVec Φ x := Φ (fun f => f x)` (the value of `Φ` on the evaluation functionals).
* `double_dual_repr`: `Φ φ = φ (evalVec Φ)` for every linear `φ`.
* `double_dual_unique`: a vector is determined by the values of all linear functionals on it.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- Linear functionals on the algebraic dual: additive and homogeneous on linear arguments. -/
structure IsLin2 (Φ : ((LV b → QStar) → QStar) → QStar) : Prop where
  add : ∀ φ ψ, IsLin φ → IsLin ψ → Φ (fun f => φ f + ψ f) = Φ φ + Φ ψ
  smul : ∀ (a : QStar) φ, IsLin φ → Φ (fun f => a * φ f) = a * Φ φ

/-- The candidate representing vector: values of `Φ` on the evaluation functionals. -/
def evalVec (Φ : ((LV b → QStar) → QStar) → QStar) : LV b → QStar := fun x => Φ (fun f => f x)

theorem isLin_eval (x : LV b) : IsLin (fun f : LV b → QStar => f x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem isLin_smul_eval (a : QStar) (x : LV b) : IsLin (fun f : LV b → QStar => a * f x) :=
  ⟨fun f g => left_distrib _ _ _,
   fun c f => by
    show a * (c * f x) = c * (a * f x)
    rw [← mul_assoc, mul_comm a c, mul_assoc]⟩

theorem isLin_add' {φ ψ : (LV b → QStar) → QStar} (hφ : IsLin φ) (hψ : IsLin ψ) :
    IsLin (fun f => φ f + ψ f) :=
  ⟨fun f g => by
    show φ (fun x => f x + g x) + ψ (fun x => f x + g x) = (φ f + ψ f) + (φ g + ψ g)
    rw [hφ.add, hψ.add, add_assoc, add_left_comm (φ g), ← add_assoc],
   fun a f => by
    show φ (fun x => a * f x) + ψ (fun x => a * f x) = a * (φ f + ψ f)
    rw [hφ.smul, hψ.smul, left_distrib]⟩

theorem isLin_zero' : IsLin (fun _ : LV b → QStar => (𝟘 : QStar)) :=
  ⟨fun _ _ => (add_zero _).symm, fun a _ => (mul_zero a).symm⟩

theorem IsLin2.zero {Φ : ((LV b → QStar) → QStar) → QStar} (h : IsLin2 Φ) :
    Φ (fun _ => 𝟘) = 𝟘 := by
  have e := h.smul 𝟘 (fun _ => 𝟘) isLin_zero'
  have e' : (fun f : LV b → QStar => (𝟘 : QStar) * (fun _ => (𝟘 : QStar)) f) = fun _ => 𝟘 :=
    funext fun _ => zero_mul _
  rw [e', zero_mul] at e
  exact e

/-- Finite sums of linear functionals are linear. -/
theorem isLin_sumC : (n : TreeN) → (g : Child n → (LV b → QStar) → QStar) →
    (∀ i, IsLin (g i)) → IsLin (fun f => FinSum.sumC n (fun i => g i f))
  | [], _, _ => isLin_zero'
  | c :: n, g, hg => by
    have e : (fun f => FinSum.sumC (c :: n) (fun i => g i f)) =
        fun f => FinSum.sumC n (fun i => g (Child.incl c i) f) + g (Child.last c n) f :=
      funext fun f => sumC_cons c n (fun i => g i f)
    rw [e]
    exact isLin_add' (isLin_sumC n (fun i => g (Child.incl c i)) (fun i => hg _)) (hg _)

/-- `Φ` commutes with finite sums of linear functionals. -/
theorem IsLin2.sumC {Φ : ((LV b → QStar) → QStar) → QStar} (h : IsLin2 Φ) :
    (n : TreeN) → (g : Child n → (LV b → QStar) → QStar) → (∀ i, IsLin (g i)) →
      Φ (fun f => FinSum.sumC n (fun i => g i f)) = FinSum.sumC n (fun i => Φ (g i))
  | [], _, _ => h.zero
  | c :: n, g, hg => by
    rw [sumC_cons]
    have e : (fun f => FinSum.sumC (c :: n) (fun i => g i f)) =
        fun f => FinSum.sumC n (fun i => g (Child.incl c i) f) + g (Child.last c n) f :=
      funext fun f => sumC_cons c n (fun i => g i f)
    rw [e, h.add _ _ (isLin_sumC n (fun i => g (Child.incl c i)) (fun i => hg _)) (hg _),
      IsLin2.sumC h n (fun i => g (Child.incl c i)) (fun i => hg _)]

/-- **Finite algebraic reflexivity**: every linear functional on `V*` is evaluation at the vector
`evalVec Φ`. -/
theorem double_dual_repr {Φ : ((LV b → QStar) → QStar) → QStar} (hΦ : IsLin2 Φ)
    {φ : (LV b → QStar) → QStar} (hφ : IsLin φ) : Φ φ = φ (evalVec Φ) := by
  have eφ : φ = fun f => coef φ LV.center * f LV.center +
      FinSum.sumC b (fun i => coef φ (LV.leaf i) * f (LV.leaf i)) :=
    funext fun f => lin_repr hφ f
  rw [eφ, hΦ.add _ _ (isLin_smul_eval _ _)
      (isLin_sumC b _ (fun i => isLin_smul_eval _ _)),
    hΦ.smul _ _ (isLin_eval _),
    IsLin2.sumC hΦ b _ (fun i => isLin_smul_eval _ _)]
  refine congrArg (HAdd.hAdd _) (sumC_congr fun i => ?_)
  exact hΦ.smul _ _ (isLin_eval _)

/-- **Uniqueness of the representing vector**: linear functionals separate vectors. -/
theorem double_dual_unique {v v' : LV b → QStar}
    (h : ∀ φ : (LV b → QStar) → QStar, IsLin φ → φ v = φ v') : v = v' :=
  funext fun x => h (fun f => f x) (isLin_eval x)

/-- Evaluation at a vector is a linear functional on `V*` (the canonical map `V → V**`). -/
theorem isLin2_eval (v : LV b → QStar) : IsLin2 (b := b) (fun φ => φ v) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- `evalVec` inverts the canonical map `V → V**`. -/
theorem evalVec_eval (v : LV b → QStar) : evalVec (b := b) (fun φ => φ v) = v := rfl

end LocalStar
end
