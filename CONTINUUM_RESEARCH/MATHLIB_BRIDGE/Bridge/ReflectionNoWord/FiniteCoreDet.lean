import Bridge.ReflectionNoWord.FiniteOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/FiniteCoreDet.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.FiniteCoreDet.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

namespace CNNAComparison.C104Rank

open Module C104Orientation

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev EndR (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V

def Keeps (F : Submodule ℝ V) (T : EndR V) : Prop := ∀ x ∈ F, T x ∈ F

theorem keeps_mul (F : Submodule ℝ V) (T S : EndR V) (hT : Keeps F T) (hS : Keeps F S) :
        Keeps F (T*S) := fun x hx => hT _ (hS x hx)

theorem keeps_prod (F : Submodule ℝ V) (l : List (EndR V)) (h : ∀ t ∈ l, Keeps F t) :
        Keeps F l.prod := by
    induction l with
    | nil => exact fun x hx => hx
    | cons t l ih =>
        rw [List.prod_cons]
        exact keeps_mul F _ _ (h _ List.mem_cons_self) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

theorem keeps_perp (F : Submodule ℝ V) (T : EndR V) (hT : T.IsSymmetric) (h : Keeps F T) :
        Keeps Fᗮ T := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← hT]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (h y hy)

def posSign (P : EndR V) : EndR V := 1 - (2 : ℝ) • P

theorem pos_sign_symmetric (P : EndR V) (h : P.IsSymmetric) :
        (posSign P).IsSymmetric := LinearMap.IsSymmetric.one.sub (h.smul (by simp))

theorem pos_sign_keeps (F : Submodule ℝ V) (P : EndR V) (h : LinearMap.range P ≤ F) :
        Keeps F (posSign P) := by
    intro x hx
    change x - (2 : ℝ) • P x ∈ F
    exact F.sub_mem hx (F.smul_mem _ (h ⟨x,rfl⟩))

theorem pos_sign_fixes_perp (F : Submodule ℝ V) (P : EndR V) (hP : P.IsSymmetric)
        (h : LinearMap.range P ≤ F) {x : V} (hx : x ∈ Fᗮ) : posSign P x = x := by
    have hz := (Submodule.orthogonal_le h) hx
    rw [hP.orthogonal_range, LinearMap.mem_ker] at hz
    change x - (2 : ℝ) • P x = x
    rw [hz, smul_zero, sub_zero]

theorem product_factors_eq_on_subspace (F : Submodule ℝ V) (l : List (EndR V × EndR V))
        (hT : ∀ t ∈ l, Keeps F t.1)
        (hB : ∀ t ∈ l, ∀ x ∈ F, t.2 x = x) (x : V) (hx : x ∈ F) :
        ((l.map fun (k : EndR V × EndR V) => k.1*k.2).prod) x = ((l.map Prod.fst).prod) x := by
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
        rw [ih (fun b hb => hT b (List.mem_cons_of_mem _ hb))
            (fun b hb => hB b (List.mem_cons_of_mem _ hb))]
        rw [hB a List.mem_cons_self _]
        apply keeps_prod F _ _ _ hx
        rintro t ht
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
        exact hT k (List.mem_cons_of_mem _ hk)

variable (F : Submodule ℝ V) [FiniteDimensional ℝ F]

def cutDown (T : EndR V) : EndR F :=
    F.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ F.subtype

theorem cut_down_apply (T : EndR V) (h : Keeps F T) (x : F) :
        ((cutDown F T x : F) : V) = T x := by
    change F.starProjection (T x) = T x
    exact F.starProjection_eq_self_iff.mpr (h x x.property)

theorem cut_down_mul (T S : EndR V) (hS : Keeps F S) :
        cutDown F (T*S) = cutDown F T * cutDown F S := by
    apply LinearMap.ext
    intro x
    change F.orthogonalProjectionOnto (T (S x)) = F.orthogonalProjectionOnto (T (cutDown F S x))
    rw [cut_down_apply F S hS]

theorem cut_down_one : cutDown F (1 : EndR V) = 1 := by
    ext x
    exact cut_down_apply F 1 (fun _ hx => hx) x

theorem cut_down_pos_sign (P : EndR V) : cutDown F (posSign P) = posSign (cutDown F P) := by
    apply LinearMap.ext
    intro x
    change F.orthogonalProjectionOnto (x.val - (2 : ℝ) • P x) =
        x - (2 : ℝ) • F.orthogonalProjectionOnto (P x)
    rw [map_sub, map_smul, F.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem cut_down_projection (P : EndR V) (hP : P.IsSymmetricProjection) (h : Keeps F P) :
        (cutDown F P).IsSymmetricProjection := by
    refine ⟨?_, ?_⟩
    · change cutDown F P * cutDown F P = cutDown F P
      rw [← cut_down_mul F P P h, hP.isIdempotentElem.eq]
    · intro x y
      change inner ℝ ((cutDown F P x : F) : V) (y : V) =
          inner ℝ (x : V) ((cutDown F P y : F) : V)
      rw [cut_down_apply F P h, cut_down_apply F P h, hP.isSymmetric]

theorem cut_down_range_rank (P : EndR V) (hP : P.IsSymmetricProjection)
        (h : LinearMap.range P ≤ F) :
        finrank ℝ (LinearMap.range (cutDown F P)) = finrank ℝ (LinearMap.range P) := by
    have hk : Keeps F P := fun x _ => h ⟨x,rfl⟩
    have hr : (LinearMap.range (cutDown F P)).map F.subtype = LinearMap.range P := by
        ext y
        constructor
        · rintro ⟨z,⟨x,rfl⟩,rfl⟩
          exact ⟨x, (cut_down_apply F P hk x).symm⟩
        · intro hy
          obtain ⟨x,rfl⟩ := hy
          let y : F := ⟨P x, h ⟨x,rfl⟩⟩
          refine ⟨cutDown F P y, ⟨y,rfl⟩, ?_⟩
          change ((cutDown F P y : F) : V) = P x
          rw [cut_down_apply F P hk]
          exact congrArg (fun T : EndR V => T x) hP.isIdempotentElem.eq
    rw [← hr]
    exact (Submodule.equivMapOfInjective F.subtype F.subtype_injective _).finrank_eq

theorem pos_sign_det {P : EndR F} (hP : P.IsSymmetricProjection) :
        LinearMap.det (posSign P) = (-1 : ℝ) ^ finrank ℝ (LinearMap.range P) := by
    obtain ⟨h,he⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hP
    have hsign : posSign P = hyperReflection (LinearMap.range P) := by
        unfold posSign hyperReflection
        conv_lhs => rw [he]
        apply LinearMap.ext
        intro x
        change x - (2 : ℝ) • (LinearMap.range P).starProjection x =
            (LinearMap.range P)ᗮ.reflection x
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
        change x - (2 : ℝ) • (LinearMap.range P).starProjection x =
            -(2 • (LinearMap.range P).starProjection x - x)
        rw [two_smul ℝ, two_nsmul]
        abel
    rw [hsign, hyper_reflection_det]

theorem cut_down_split_det (l : List (EndR V × EndR V))
        (hT : ∀ k ∈ l, Keeps F k.1)
        (hE : ∀ k ∈ l, k.2.IsSymmetricProjection ∧ LinearMap.range k.2 ≤ F) :
        LinearMap.det (cutDown F (l.map fun k => k.1 * posSign k.2).prod) =
            LinearMap.det (cutDown F (l.map Prod.fst).prod) *
                (-1 : ℝ) ^ (l.map fun k => finrank ℝ (LinearMap.range k.2)).sum := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero, mul_one]
    | cons a l ih =>
        have ha := hE a List.mem_cons_self
        have hprod : Keeps F (l.map fun k => k.1 * posSign k.2).prod := by
            apply keeps_prod
            intro t ht
            obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
            exact keeps_mul F _ _ (hT k (List.mem_cons_of_mem _ hk))
                (pos_sign_keeps F _ (hE k (List.mem_cons_of_mem _ hk)).2)
        have htail : Keeps F (l.map Prod.fst).prod := by
            apply keeps_prod
            intro t ht
            obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
            exact hT k (List.mem_cons_of_mem _ hk)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        rw [cut_down_mul F _ _ hprod, cut_down_mul F _ _ (pos_sign_keeps F _ ha.2),
            cut_down_mul F _ _ htail, cut_down_pos_sign]
        simp only [map_mul]
        rw [pos_sign_det F (cut_down_projection F _ ha.1 (fun x _ => ha.2 ⟨x,rfl⟩)),
            cut_down_range_rank F _ ha.1 ha.2]
        rw [ih (fun b hb => hT b (List.mem_cons_of_mem _ hb))
            (fun b hb => hE b (List.mem_cons_of_mem _ hb))]
        ring

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.cut_down_range_rank
#print axioms CNNAComparison.C104Rank.pos_sign_det
#print axioms CNNAComparison.C104Rank.cut_down_split_det
