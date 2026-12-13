module

public import LocalStar.NumberRepresentations

@[expose] public section

open TreeN TreeZ CSR CRing Word TriplePath

namespace LocalStar.NumRep

theorem r202Numer_add_denom {α : Type} (t : TriplePath α) :
    numer t + ofN (denom t) = mkZ (pathSum t.p1) (pathSum t.p3) := by
  change mkZ (pathSum t.p1) (pathSum t.p2) + mkZ (denom t) TreeN.zero = _
  rw [TreeZ.add_mk, TreeN.add_zero]
  apply mkZ_sound
  change (pathSum t.p1 + denom t) + pathSum t.p3 = pathSum t.p1 + pathSum t.p2
  rw [TreeN.add_assoc, TreeN.add_comm (denom t) (pathSum t.p3), denom_spec]

theorem r202Unary_numer_ne_neg_denom (t : TriplePath UnitChild) :
    numer t ≠ -ofN (denom t) := by
  intro h
  have e := r202Numer_add_denom t
  rw [h, CRing.neg_add_cancel] at e
  exact t.ne13 (UnaryTree.count_unique (mkZ_eq_zero e.symm))

theorem r202Unary_fraction_image (f : Frac) :
    (∃ t : TriplePath UnitChild, toFrac t = f) ↔
      f.num ≠ 𝟘 ∧ f.num ≠ -ofN f.den := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨unary_numer_ne_zero t, r202Unary_numer_ne_neg_denom t⟩
  · rintro ⟨h0, hm⟩
    let p : TreeN := f.num.pos
    let q : TreeN := f.num.neg
    let m : TreeN := p + f.den
    let n : TreeN := q + f.den
    have hn : mkZ m n = f.num := by
      have he : mkZ m n = mkZ p q := by
        apply mkZ_sound
        change (p + f.den) + q = p + (q + f.den)
        rw [TreeN.add_assoc, TreeN.add_comm f.den q]
      exact he.trans (mkZ_self f.num)
    have hgt : PathLT q n := lt_add_of_pos f.pos
    have h12 : m ≠ n := fun e => h0 ((hn.symm.trans (mkZ_eq_zero_of e)))
    have h13 : m ≠ q := by
      intro e
      apply hm
      rw [← hn, e]
      change mkZ q (q + f.den) = -(mkZ f.den TreeN.zero)
      rw [TreeZ.neg_mk]
      apply mkZ_sound
      change q + f.den = TreeN.zero + (q + f.den)
      rw [TreeN.zero_add]
    have h23 : n ≠ q := (ne_of_lt hgt).symm
    let t : TriplePath UnitChild :=
      ⟨m, n, q, h12, h13, h23, by rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self]; exact hgt⟩
    refine ⟨t, Frac.ext ?_ ?_⟩
    · change mkZ (pathSum m) (pathSum n) = f.num
      rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self]
      exact hn
    · change diff (pathSum q) (pathSum n) = f.den
      rw [UnaryTree.pathSum_self, UnaryTree.pathSum_self]
      exact diff_add q f.den

theorem r202Frac_eqv_preserves_unary_image {f g : Frac} (h : Frac.Eqv f g) :
    (∃ t : TriplePath UnitChild, toFrac t = f) ↔
      ∃ t : TriplePath UnitChild, toFrac t = g := by
  have transfer : ∀ x y : Frac, Frac.Eqv x y →
      x.num ≠ 𝟘 ∧ x.num ≠ -x.dz → y.num ≠ 𝟘 ∧ y.num ≠ -y.dz := by
    intro x y he hx
    change x.num * y.dz = y.num * x.dz at he
    constructor
    · intro hy
      apply hx.1
      apply TreeZ.mul_right_cancel y.dz_ne
      rw [he, hy, CSR.zero_mul, CSR.zero_mul]
    · intro hy
      apply hx.2
      apply TreeZ.mul_right_cancel y.dz_ne
      rw [he, hy, CRing.neg_mul, CRing.neg_mul, CSR.mul_comm y.dz x.dz]
  rw [r202Unary_fraction_image, r202Unary_fraction_image]
  exact ⟨transfer f g h, transfer g f (Frac.eqv_symm h)⟩

end LocalStar.NumRep
end
