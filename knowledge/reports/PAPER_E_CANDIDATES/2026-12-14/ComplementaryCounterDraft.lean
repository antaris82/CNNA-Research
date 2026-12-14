import Phase3_0206.GenesisDRPResidualCoupling

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "one" => TreeN.one

private theorem ew_complement_cancel (t : Q) :
    t + (𝟙 + -t) = 𝟙 := by
  rw [← add_assoc,add_comm t 𝟙,add_assoc,add_neg_cancel,add_zero]

private theorem ew_complement_positive (t : Q) (h : t < 𝟙) :
    𝟘 < 𝟙 + -t := by
  have hh := TOField.add_lt_add_right (-t) h
  rw [add_neg_cancel] at hh
  exact hh

private theorem ew_complement_below (t : Q) (h : 𝟘 < t) :
    𝟙 + -t < 𝟙 := by
  have hh := TOField.add_lt_add_right (𝟙 + -t) h
  rw [zero_add,ew_complement_cancel t] at hh
  exact hh

theorem ff_ew_complementary_counts (t : Q) (h0 : 𝟘 < t) (h1 : t < 𝟙) :
    ffDRPUnitCount t = (o,t) ∧
    ffDRPUnitCount (𝟙 + (𝟙 + -t)) = (one,𝟙 + -t) ∧
    𝟘 < 𝟙 + -t ∧ 𝟙 + -t < 𝟙 ∧ t + (𝟙 + -t) = 𝟙 := by
  have hc0 := ew_complement_positive t h1
  have hc1 := ew_complement_below t h0
  have hp := TOField.add_le_add (TOField.le_of_lt (TOField.zero_lt_one (K := Q)))
    (TOField.le_of_lt hc0)
  rw [zero_add] at hp
  refine ⟨?_,?_,hc0,hc1,ew_complement_cancel t⟩
  · exact ff_drp_unit_count_calibrate t (TOField.le_of_lt h0)
      o t (TOField.le_of_lt h0) h1 (zero_add t)
  · apply ff_drp_unit_count_calibrate _ hp one _ (TOField.le_of_lt hc0) hc1
    rw [natCast_one]

private theorem ew_complement_input (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙) :
    r.2+a.2 = 𝟙 + (𝟙 + -(r.1+a.1)) := by
  let t := r.1+a.1
  have hsum : t+(r.2+a.2) = 𝟙+𝟙 := by
    change (r.1+a.1)+(r.2+a.2) = 𝟙+𝟙
    rw [add_add_add_comm,hr,ha]
  apply add_left_cancel (a := t)
  rw [hsum]
  have h : t+(𝟙+(𝟙+-t)) = 𝟙+𝟙 := by
    calc
      t+(𝟙+(𝟙+-t)) = 𝟙+(t+(𝟙+-t)) := by
        rw [← add_assoc,add_comm t 𝟙,add_assoc]
      _ = 𝟙+𝟙 := by rw [ew_complement_cancel t]
  exact h.symm

theorem ff_ew_parallel_left_below (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙)
    (h0 : 𝟘 < r.1+a.1) (h1 : r.1+a.1 < 𝟙) :
    ffDRPParallelCountStep r a =
      ((o,one),(r.1+a.1,𝟙 + -(r.1+a.1))) := by
  obtain ⟨hl,hh,_,_,_⟩ := ff_ew_complementary_counts (r.1+a.1) h0 h1
  unfold ffDRPParallelCountStep
  dsimp only
  rw [hl,ew_complement_input r a hr ha,hh]

theorem ff_ew_parallel_right_below (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙)
    (h0 : 𝟘 < r.2+a.2) (h1 : r.2+a.2 < 𝟙) :
    ffDRPParallelCountStep r a =
      ((one,o),(𝟙 + -(r.2+a.2),r.2+a.2)) := by
  obtain ⟨hl,hh,_,_,_⟩ := ff_ew_complementary_counts (r.2+a.2) h0 h1
  have he := ew_complement_input (r.2,r.1) (a.2,a.1)
    (by rw [add_comm]; exact hr) (by rw [add_comm]; exact ha)
  change r.1+a.1 = 𝟙+(𝟙+-(r.2+a.2)) at he
  unfold ffDRPParallelCountStep
  dsimp only
  rw [hl,he,hh]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_complementary_counts
#print axioms LocalStar.Rootless.ff_ew_parallel_left_below
#print axioms LocalStar.Rootless.ff_ew_parallel_right_below
