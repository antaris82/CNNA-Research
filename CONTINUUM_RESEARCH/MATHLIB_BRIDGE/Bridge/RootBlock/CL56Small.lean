import Bridge.RootBlock.CL56Orientation
import Mathlib.GroupTheory.Perm.ClosureSwap
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56Small.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Small.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open InnerProductSpace NormedSpace CNNAComparison.PrimitiveClosure

namespace CL56Closure

open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem iso_eq_on_spanning {ι : Type*} {e : ι → E}
    (hs : Submodule.span ℝ (Set.range e) = ⊤)
    {g h : E ≃ₗᵢ[ℝ] E} (he : ∀ i, g (e i) = h (e i)) : g = h := by
    have hh := LinearMap.ext_on_range (f := g.toLinearEquiv.toLinearMap)
        (g := h.toLinearEquiv.toLinearMap) hs he
    ext x
    exact LinearMap.congr_fun hh x

theorem binary_mirror_identity (e : Fin 2 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (hneg : e 1 = -e 0) (ht : Submodule.span ℝ (Set.range e) = ⊤)
    (i : Fin 2) : lineMirror (e i) = 1 := by
    apply iso_eq_on_spanning ht
    intro j
    rw [lineMirror_apply (hu i)]
    change unitLineMirror (e i) (e j) = e j
    have ha := hu 0
    fin_cases i <;> fin_cases j
    · change unitLineMirror (e 0) (e 0) = e 0
      rw [unitLineMirror,ha]
      module
    · change unitLineMirror (e 0) (e 1) = e 1
      rw [unitLineMirror,hneg,inner_neg_right,ha]
      module
    · change unitLineMirror (e 1) (e 0) = e 0
      rw [unitLineMirror,hneg,inner_neg_left,ha]
      module
    · change unitLineMirror (e 1) (e 1) = e 1
      rw [unitLineMirror,hu]
      module

theorem binary_closure_trivial (e : Fin 2 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (hneg : e 1 = -e 0) (ht : Submodule.span ℝ (Set.range e) = ⊤) :
    (groupNormClosure (allWords e) : Set (E →L[ℝ] E)) = {1} := by
    have h : allWords e = ⊥ := by
        apply le_antisymm _ bot_le
        apply (Subgroup.closure_le ⊥).mpr
        rintro _ ⟨i,rfl⟩
        change lineMirror (e i) ∈ (⊥ : Subgroup (E ≃ₗᵢ[ℝ] E))
        rw [binary_mirror_identity e hu hneg ht i]
        exact Subgroup.one_mem _
    rw [h]
    have he : (((⊥ : Subgroup (E ≃ₗᵢ[ℝ] E)).toSubmonoid.map isoOperator :
        Submonoid (E →L[ℝ] E)) : Set (E →L[ℝ] E)) = {1} := by
        ext x
        constructor
        · rintro ⟨g,hg,rfl⟩
          change g = 1 at hg
          rw [hg,map_one]
          exact Set.mem_singleton _
        · rintro rfl
          exact ⟨1,rfl,map_one _⟩
    change closure _ = _
    rw [he,isClosed_singleton.closure_eq]

def triSwap : Fin 3 → Equiv.Perm (Fin 3) :=
    Fin.cases (Equiv.swap 1 2) (Fin.cases (Equiv.swap 0 2) (fun _ => Equiv.swap 0 1))

theorem ternary_mirror_permutation (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0)
    (i j : Fin 3) : lineMirror (e i) (e j) = e (triSwap i j) := by
    rw [lineMirror_apply (hu i),unitLineMirror]
    by_cases h : i = j
    · subst j
      rw [hu]
      have he : triSwap i i = i := by
          fin_cases i <;> decide
      rw [he]
      module
    · rw [ho i j h]
      have hsum : e i + e j + e (triSwap i j) = 0 := by
          have htab : ∀ a b : Fin 3, a ≠ b →
              (a = 0 ∧ b = 1 ∧ triSwap a b = 2) ∨
              (a = 0 ∧ b = 2 ∧ triSwap a b = 1) ∨
              (a = 1 ∧ b = 0 ∧ triSwap a b = 2) ∨
              (a = 1 ∧ b = 2 ∧ triSwap a b = 0) ∨
              (a = 2 ∧ b = 0 ∧ triSwap a b = 1) ∨
              (a = 2 ∧ b = 1 ∧ triSwap a b = 0) := by decide
          rcases htab i j h with h' | h' | h' | h' | h' | h'
          all_goals rw [h'.2.2,h'.1,h'.2.1]; simpa only [add_assoc,add_comm,add_left_comm] using hs
      rw [show (2 : ℝ) * -(1/2) = -1 by norm_num, neg_one_smul]
      have he := eq_neg_of_add_eq_zero_right hsum
      rw [he]
      abel

def permuting (e : Fin 3 → E) : Subgroup (E ≃ₗᵢ[ℝ] E) where
    carrier := {g | ∃ p : Equiv.Perm (Fin 3), ∀ i, g (e i) = e (p i)}
    one_mem' := ⟨1,fun i => rfl⟩
    mul_mem' {a b} ha hb := by
        obtain ⟨p,hp⟩ := ha
        obtain ⟨q,hq⟩ := hb
        refine ⟨p*q,fun i => ?_⟩
        change a (b (e i)) = e (p (q i))
        rw [hq,hp]
    inv_mem' {a} ha := by
        obtain ⟨p,hp⟩ := ha
        refine ⟨p⁻¹,fun i => ?_⟩
        apply a.injective
        change a (a.symm (e i)) = a (e (p.symm i))
        rw [a.apply_symm_apply,hp,p.apply_symm_apply]

private theorem allWords_permuting (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0) : allWords e ≤ permuting e := by
    apply (Subgroup.closure_le (permuting e)).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨triSwap i,ternary_mirror_permutation e hu ho hs i⟩

def ternaryAction (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0) :
    allWords e →* Equiv.Perm (Fin 3) := by
    have hInjective : Function.Injective e := by
        intro i j h
        by_contra hn
        have hh := ho i j hn
        rw [← h,hu] at hh
        norm_num at hh
    have hp := allWords_permuting e hu ho hs
    let act (g : allWords e) := Classical.choose (hp g.2)
    have hact (g : allWords e) (i : Fin 3) : g.1 (e i) = e (act g i) :=
        Classical.choose_spec (hp g.2) i
    exact {
        toFun := act
        map_one' := by
            apply Equiv.ext
            intro i
            exact hInjective ((hact 1 i).symm)
        map_mul' := by
            intro g h
            apply Equiv.ext
            intro i
            apply hInjective
            rw [← hact]
            change g.1 (h.1 (e i)) = e (act g (act h i))
            rw [hact,hact]
    }

theorem ternaryAction_apply (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0) (g : allWords e) (i : Fin 3) :
    g.1 (e i) = e (ternaryAction e hu ho hs g i) := by
    unfold ternaryAction
    exact Classical.choose_spec (allWords_permuting e hu ho hs g.2) i

theorem ternary_group_is_D3 (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0)
    (ht : Submodule.span ℝ (Set.range e) = ⊤) :
    Nonempty (allWords e ≃* Equiv.Perm (Fin 3)) := by
    let f := ternaryAction e hu ho hs
    have hact := ternaryAction_apply e hu ho hs
    have hi : Function.Injective f := by
        intro g h he
        apply Subtype.ext
        apply iso_eq_on_spanning ht
        intro i
        rw [hact g,hact h,show ternaryAction e hu ho hs g = ternaryAction e hu ho hs h from he]
    have he : Function.Injective e := by
        intro i j h
        by_contra hn
        have hh := ho i j hn
        rw [← h,hu] at hh
        norm_num at hh
    have hswap (i : Fin 3) : triSwap i ∈ f.range := by
        let g : allWords e := ⟨lineMirror (e i),Subgroup.subset_closure ⟨i,rfl⟩⟩
        refine ⟨g,?_⟩
        apply Equiv.ext
        intro j
        apply he
        exact (hact g j).symm.trans (ternary_mirror_permutation e hu ho hs i j)
    have ht' : f.range = ⊤ := by
        apply top_unique
        intro p _
        have hm : p ∈ Submonoid.closure (Set.range fun i : Fin 2 =>
            Equiv.swap i.castSucc i.succ) := by
            rw [Equiv.Perm.mclosure_swap_castSucc_succ]
            exact Submonoid.mem_top p
        refine ((Submonoid.closure_le).mpr ?_ : _ ≤ f.range.toSubmonoid) hm
        rintro _ ⟨i,rfl⟩
        fin_cases i
        · exact hswap 2
        · exact hswap 0
    have hj : Function.Surjective f := fun p => show p ∈ f.range from ht' ▸ Subgroup.mem_top p
    exact ⟨MulEquiv.ofBijective f ⟨hi,hj⟩⟩

theorem ternary_closure_finite_group (e : Fin 3 → E)
    (hu : ∀ i, inner ℝ (e i) (e i) = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = -(1/2 : ℝ))
    (hs : e 0 + e 1 + e 2 = 0)
    (ht : Submodule.span ℝ (Set.range e) = ⊤) :
    (groupNormClosure (allWords e) : Set (E →L[ℝ] E)) =
      Set.range (fun g : allWords e => (g.1 : E →L[ℝ] E)) := by
    obtain ⟨f⟩ := ternary_group_is_D3 e hu ho hs ht
    have : Finite (allWords e) := Finite.of_injective f f.injective
    have he : (((allWords e).toSubmonoid.map isoOperator : Submonoid (E →L[ℝ] E)) :
        Set (E →L[ℝ] E)) = Set.range (fun g : allWords e => (g.1 : E →L[ℝ] E)) := by
        ext A
        exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,h⟩, fun ⟨g,h⟩ => ⟨g.1,g.2,h⟩⟩
    change closure _ = _
    rw [he,(Set.finite_range _).isClosed.closure_eq]

end
end CL56Closure
