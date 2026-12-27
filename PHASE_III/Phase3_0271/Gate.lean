import Phase3_0271.Ambiguity
import Phase3_0271.TrainReader

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperETrain
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "num" => (TreeR.natR : TreeN → F)
local notation "Z" => TreeZ

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def ten : TreeN := s (s (s (s (s (s (s (s (s u))))))))
def lower : TreeN := s (s (s (ten + ten + ten)))
def upper : TreeN := s lower
def spool : TreeN := ten + ten + ten + ten + ten

def Reference (f : Z → F) (m : TreeN) : Prop :=
  Fixed f spool ∧ num lower ≤ baseline f (m+spool) ∧ baseline f (m+spool) ≤ num upper

theorem feasible (m : TreeN) :
    Reference (chart (m+spool) (m+s (s (s (s (s (s (s ten)))))))) m := by
  obtain ⟨h,b⟩ := near_chart m lower (s (s (s (s (s (s (s ten)))))))
  refine ⟨h,?_,?_⟩
  · exact b.symm ▸ TreeR.le_refl _
  · exact TreeR.le_trans (b ▸ TreeR.le_refl _) (TreeR.le_of_lt (cast_lt (show TreeN.PathLT lower upper from by decide +kernel)))

theorem reference_signs {f : Z → F} {m : TreeN} (h : Reference f m) {a b : F}
    (l : -𝟙 ≤ b + -a) (r : b + -a ≤ 𝟙) (L : Lorentz) (z : V) :
    pairAt f (m+spool) (m+spool) (m+spool) a b L z < 𝟘 ∧
    𝟘 < pairAt f (m+spool) m ((m+spool)+spool) a b L z := by
  have small := cast_lt (show TreeN.PathLT u lower from by decide +kernel)
  have large := cast_lt (show TreeN.PathLT (upper+u) (spool+spool) from by decide +kernel)
  have one := cast_pos (show TreeN.PathLT TreeN.zero u from by decide +kernel)
  rw [natR_one] at small one
  rw [natR_add,natR_add,natR_one] at large
  exact signs (TreeR.le_of_lt one) l r (TreeR.lt_of_lt_of_le small h.2.1)
    (TreeR.lt_of_le_of_lt (TreeR.add_le_add_right _ h.2.2) large) L z

theorem slots (k : TreeN) (e f : Bool) :
    -𝟙 ≤ num (contact k f) + -num (contact k e) ∧
    num (contact k f) + -num (contact k e) ≤ 𝟙 := by
  have hf : contact k false = contact k true + u := by
    change contact k false = contact k true + s TreeN.zero
    rw [TreeN.add_succ,TreeN.add_zero]
    rfl
  have p := cast_pos (show TreeN.PathLT TreeN.zero u from by decide +kernel)
  rw [natR_one] at p
  have q := flip p
  rw [neg_zero] at q
  have h := TreeR.le_of_lt (TreeR.lt_trans q p)
  cases e <;> cases f
  · rw [add_neg_cancel]
    exact ⟨TreeR.le_of_lt q,TreeR.le_of_lt p⟩
  · rw [hf,natR_add,natR_one,neg_add,← add_assoc,add_neg_cancel,zero_add]
    exact ⟨TreeR.le_refl _,h⟩
  · rw [hf,natR_add,natR_one,add_comm _ 𝟙,add_assoc,add_neg_cancel,add_zero]
    exact ⟨h,TreeR.le_refl _⟩
  · rw [add_neg_cancel]
    exact ⟨TreeR.le_of_lt q,TreeR.le_of_lt p⟩

theorem all_slots {f : Z → F} {m : TreeN} (h : Reference f m)
    (k : TreeN) (e g : Bool) (L : Lorentz) (z : V) :
    let a := num (contact k e)
    let b := num (contact k g)
    pairAt f (m+spool) (m+spool) (m+spool) a b L z < 𝟘 ∧
    𝟘 < pairAt f (m+spool) m ((m+spool)+spool) a b L z :=
  reference_signs h (slots k e g).1 (slots k e g).2 L z

end CNNA.PaperESpace
