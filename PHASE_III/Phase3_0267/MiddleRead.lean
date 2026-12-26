import Phase3_0267.CausalSubstep

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
namespace CNNA.PaperETemporal.Substep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "child" => Child (r248Arity o)

theorem middle_separation (j : child) (n m : TreeN)
    (hn : earlyCount (s n) = o) (hm : earlyCount (s m) = u) :
    middleSum (s n) = (𝟙 : F) + middleSum (s m) := by
  rcases (resolution j n).2.1 with a | a
  · rcases (resolution j m).2.1 with b | b
    · have h : o = u := b.1.symm.trans hm
      contradiction
    · rw [a.2.2,b.2.2]
  · have h : u = o := a.1.symm.trans hn
    contradiction

theorem middle_read_classifies (j : child) (n m : TreeN) :
    middleSum (s n) = middleSum (s m) ↔ earlyCount (s n) = earlyCount (s m) := by
  rcases (resolution j n).2.1 with a | a <;>
    rcases (resolution j m).2.1 with b | b
  · rw [a.1,b.1,a.2.2,b.2.2]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [a.1,b.1,a.2.2,b.2.2]
    constructor
    · intro h
      have hz : (𝟙 : F) = 𝟘 := CRing.add_right_cancel (h.trans (zero_add _).symm)
      have hn : (𝟙 : F) ≤ 𝟘 := by rw [hz]; exact TreeR.le_refl (𝟘 : F)
      exact False.elim (TreeR.not_lt_of_le hn TreeR.zero_lt_one)
    · intro h
      contradiction
  · rw [a.1,b.1,a.2.2,b.2.2]
    constructor
    · intro h
      have hz : (𝟙 : F) = 𝟘 := CRing.add_right_cancel (h.symm.trans (zero_add _).symm)
      have hn : (𝟙 : F) ≤ 𝟘 := by rw [hz]; exact TreeR.le_refl (𝟘 : F)
      exact False.elim (TreeR.not_lt_of_le hn TreeR.zero_lt_one)
    · intro h
      contradiction
  · rw [a.1,b.1,a.2.2,b.2.2]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem middle_start_alias (j : child) (n : TreeN)
    (h : earlyCount (s n) = u) :
    middleSum o = middleSum (s n) ∧ earlyCount o = o := by
  rcases (resolution j n).2.1 with a | a
  · have hcontra : o = u := a.1.symm.trans h
    contradiction
  · exact ⟨(startup j).2.2.2.1.trans a.2.2.symm,(startup j).2.1⟩

theorem middle_no_common_read (j : child) (n m : TreeN)
    (hn : earlyCount (s n) = o) (hm : earlyCount (s m) = u)
    (r : F) (a : middleSum (s n) + -c109Half < r)
    (b : r < middleSum (s m) + c109Half) : False := by
  have h := middle_separation j n m hn hm
  have he : middleSum (s n) + -c109Half = middleSum (s m) + c109Half := by
    rw [h,add_comm (𝟙 : F) (middleSum (s m)),add_assoc,← c109_half_double,
        add_assoc,add_neg_cancel,add_zero]
  rw [he] at a
  exact TreeR.not_lt_of_le (TreeR.le_of_lt b) a

end CNNA.PaperETemporal.Substep
