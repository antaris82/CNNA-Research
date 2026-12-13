import Phase3_0111.ExteriorMinimum

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

variable {α β : Type}

inductive p3djExteriorReach (E : List (β × β)) (k : β × β → QStar) : β → β → Prop
  | refl (x : β) : p3djExteriorReach E k x x
  | forward {x y z : β} : p3djExteriorReach E k x y →
      InL (y,z) E → 𝟘 < k (y,z) → p3djExteriorReach E k x z
  | backward {x y z : β} : p3djExteriorReach E k x y →
      InL (z,y) E → 𝟘 < k (z,y) → p3djExteriorReach E k x z

theorem p3dj_exterior_reach_equal (E : List (β × β)) (k : β × β → QStar)
    (g : β → QStar) (he : ∀ e, InL e E → 𝟘 < k e → g e.1 = g e.2)
    {x y : β} (hr : p3djExteriorReach E k x y) : g x = g y := by
  induction hr with
  | refl => rfl
  | forward _ hm hp ih => exact ih.trans (he _ hm hp)
  | backward _ hm hp ih => exact ih.trans (he _ hm hp).symm

theorem p3dj_supernode_unique_connected (L : List α) (T : List β) (E : List (β × β))
    (w a : α → QStar) (s : β → QStar) (k : β × β → QStar) (g : β → QStar)
    (hw : ∀ x, InL x L → 𝟘 ≤ w x) (hW : 𝟘 < omegaWeightedTotal L w)
    (hs : ∀ x, InL x T → 𝟘 ≤ s x) (hk : ∀ e, InL e E → 𝟘 ≤ k e)
    (hmin : ∀ z : β → QStar, p3dgTailEnergy L T E w a s k g ≤ p3dgTailEnergy L T E w a s k z)
    (x y : β) (hx : InL x T) (hp : 𝟘 < s x) (hr : p3djExteriorReach E k x y) :
    g y = omegaWeightedCenter L w a := by
  obtain ⟨z,hz⟩ := (p3dh_supernode_minimum L T E w a s k hw (ne_of_lt hW).symm hs hk).1
  have hl := hmin z
  rw [hz] at hl
  have h := TOField.le_antisymm hl
    ((p3dh_supernode_minimum L T E w a s k hw (ne_of_lt hW).symm hs hk).2 g)
  obtain ⟨ht,he⟩ := p3di_supernode_equalise L T E w a s k g hW hs hk h
  exact (p3dj_exterior_reach_equal E k g he hr).symm.trans (ht x hx hp)

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3djExteriorReach
#print axioms LocalStar.Rootless.p3dj_exterior_reach_equal
#print axioms LocalStar.Rootless.p3dj_supernode_unique_connected
