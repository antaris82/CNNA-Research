import TreeAnalysis.RationalOrder
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/GridDraft.lean, body verbatim; integrated as native module Phase3_0219.CL217Grid.

open CSR CRing TField TOField

namespace LocalStar.Rootless.StrideGrid

def Integral (x : QStar) : Prop := ∃ a b : TreeN, x = natCast a + -natCast b

theorem int_nat (a : TreeN) : Integral (natCast a) := by
  refine ⟨a,[],?_⟩
  rw [natCast_nil,neg_zero,add_zero]

theorem int_zero : Integral 𝟘 := int_nat []

theorem int_one : Integral 𝟙 := by
  rw [← natCast_one (K := QStar)]
  exact int_nat _

theorem int_neg {x : QStar} (hx : Integral x) : Integral (-x) := by
  obtain ⟨a,b,rfl⟩ := hx
  exact ⟨b,a,neg_sub' _ _⟩

theorem int_add {x y : QStar} (hx : Integral x) (hy : Integral y) : Integral (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a+c,b+d,?_⟩
  rw [natCast_add,natCast_add,neg_add,add_add_add_comm]

private theorem left_nat (a : TreeN) {x : QStar} (hx : Integral x) : Integral (natCast a*x) := by
  obtain ⟨b,c,rfl⟩ := hx
  refine ⟨a*b,a*c,?_⟩
  rw [natCast_mul,natCast_mul,mul_sub]

theorem int_mul {x y : QStar} (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  rw [sub_mul]
  exact int_add (left_nat a hy) (int_neg (left_nat b hy))

private theorem ofZ_int (z : TreeZ) : Integral (TreeQ.ofZ z) := by
  refine ⟨z.pos,z.neg,?_⟩
  have he : z = TreeZ.ofN z.pos + -TreeZ.ofN z.neg :=
    (TreeZ.mkZ_self z).symm.trans (TreeZ.mkZ_eq_sub z.pos z.neg)
  rw [TreeQ.natCast_eq_ofZ,TreeQ.natCast_eq_ofZ]
  conv => lhs; rw [he,TreeQ.ofZ_add]
  unfold TreeQ.ofZ
  rw [TreeQ.neg_ofF]
  rfl

theorem den (x : QStar) :
    ∃ d : TreeN, TreeN.PathLT TreeN.zero d ∧ Integral (natCast d * x) := by
  obtain ⟨f,rfl⟩ := TreeQ.exists_ofF x
  refine ⟨f.den,f.pos,?_⟩
  have he : (natCast f.den : QStar) * TreeQ.ofF f = TreeQ.ofZ f.num := by
    rw [TreeQ.natCast_eq_ofZ]
    unfold TreeQ.ofZ
    rw [TreeQ.mul_ofF]
    apply TreeQ.ofF_sound
    change TreeZ.ofN f.den * f.num * TreeZ.ofN TreeN.one =
      f.num * TreeZ.ofN (TreeN.one * f.den)
    rw [TreeZ.ofN_one,mul_one,TreeN.one_mul,mul_comm]
  rw [he]
  exact ofZ_int _

theorem asNat {x : QStar} (h : Integral x) (hx : 𝟘 < x) :
    ∃ d : TreeN, TreeN.PathLT TreeN.zero d ∧ natCast d = x := by
  obtain ⟨a,b,rfl⟩ := h
  have hba := TreeQ.pathLE_of_natCast_le (le_of_sub_nonneg (le_of_lt hx))
  have he : (natCast (TreeN.diff b a) : QStar) = natCast a + -natCast b := by
    have e := TreeN.add_diff hba
    conv => rhs; lhs; rw [← e,natCast_add,add_comm]
    rw [add_sub_cancel_right]
  refine ⟨TreeN.diff b a,TreeN.pos_of_ne_zero ?_,he⟩
  intro hz
  rw [← he,hz] at hx
  exact lt_irrefl _ hx

end LocalStar.Rootless.StrideGrid
