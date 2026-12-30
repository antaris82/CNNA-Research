import Phase3_0272.FTA.RootLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track

def UnitSplitting : Prop := ∀ a : C, (∃ b : C, a*b=𝟙) → AllSplit a
def NESplitting : Prop := ∀ a : C, a ≠ 𝟘 → AllSplit a

theorem scale_eval (a b : C) (cs : List C) (z : C) :
        horner (b*a) (cs.map (fun x => b*x)) z = b * horner a cs z := by
    induction cs with
    | nil => rfl
    | cons d cs ih => rw [List.map_cons,horner,ih,horner,left_distrib,mul_assoc]

theorem normalize (h : EveryRoot (𝟙 : C)) : UnitSplitting := by
    intro a ha
    obtain ⟨b,hb⟩ := ha
    apply one_to_all
    intro c cs
    obtain ⟨z,hz⟩ := h (b*c) (cs.map (fun x => b*x))
    have he := scale_eval a b (c::cs) z
    rw [mul_comm b a,hb,List.map_cons,hz] at he
    have hh := congrArg (fun x => a*x) he
    change a*𝟘 = a*(b*horner a (c::cs) z) at hh
    rw [mul_zero,← mul_assoc,hb,one_mul] at hh
    exact ⟨z,hh.symm⟩

theorem unit_iff_monic : UnitSplitting ↔ EveryRoot (𝟙:C) :=
    ⟨fun h => all_to_one _ (h _ ⟨𝟙,one_mul _⟩),normalize⟩

theorem sq_zero_aux (x : R) (h : x*x ≤ 𝟘) : x = 𝟘 := by
    rw [← zero_mul (𝟘:R)] at h
    have hn := r67C_le_of_sq_le (-x) 𝟘 (TreeR.le_refl _) (by rw [neg_mul_neg]; exact h)
    have hl := TreeR.add_le_add_right x hn
    rw [neg_add_cancel,zero_add] at hl
    exact TreeR.le_antisymm (r67C_le_of_sq_le x _ (TreeR.le_refl _) h) hl

theorem norm_ne (a : C) (h : a ≠ 𝟘) : r173RotationNorm a ≠ 𝟘 := by
    intro he
    apply h
    have hx := TreeR.add_le_add_left (a.1*a.1) (omegaReal_square_nonneg a.2)
    have hy := TreeR.add_le_add_right (a.2*a.2) (omegaReal_square_nonneg a.1)
    unfold r173RotationNorm at he
    rw [add_zero,he] at hx
    rw [zero_add,he] at hy
    exact Prod.ext (sq_zero_aux _ hx) (sq_zero_aux _ hy)

theorem conj_norm (a : C) : a * r173RotationInv a = real (r173RotationNorm a) := by
    change (a.1*a.1 + -(a.2*(-a.2)),a.2*a.1 + a.1*(-a.2)) = (a.1*a.1+a.2*a.2,(𝟘:R))
    rw [mul_neg,neg_neg,mul_neg,mul_comm a.2 a.1,add_neg_cancel]

theorem complex_unit_of_markov (m : TreeR.MarkovPrinciple) (a : C) (h : a ≠ 𝟘) :
        ∃ b : C, a*b = 𝟙 := by
    obtain ⟨r,hr⟩ := (TreeR.inv_iff_markov (K := QStar)).mpr m _ (norm_ne a h)
    refine ⟨r173RotationInv a * real r,?_⟩
    rw [← mul_assoc,conj_norm,← real_mul,hr]
    rfl

theorem linear_obstruction (h : ∀ a : C, a ≠ 𝟘 → ∃ z, horner a [-𝟙] z = 𝟘) :
        TreeR.MarkovPrinciple := by
    apply (TreeR.inv_iff_markov (K := QStar)).mp
    intro x hx
    obtain ⟨z,hz⟩ := h (real x) (fun e => hx (congrArg Prod.fst e))
    change real x * z + -𝟙 = 𝟘 at hz
    have he := congrArg Prod.fst (CRing.eq_of_add_neg_eq_zero hz)
    change x*z.1 + -((𝟘:R)*z.2) = 𝟙 at he
    rw [zero_mul,neg_zero,add_zero] at he
    exact ⟨z.1,he⟩

theorem nonzero_strength : NESplitting ↔ UnitSplitting ∧ TreeR.MarkovPrinciple := by
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨b,hb⟩ := ha
        apply h
        intro he
        rw [he,zero_mul] at hb
        have h₀ : (𝟘 : R) = 𝟙 := congrArg Prod.fst hb
        have ht := TreeR.zero_lt_one (K := QStar)
        rw [h₀] at ht
        exact TreeR.lt_irrefl _ ht
      · exact linear_obstruction (fun a ha => all_to_one _ (h a ha) _ [])
    · intro h a ha
      exact h.1 a (complex_unit_of_markov h.2 a ha)

end CNNA.WordPolar.Track
