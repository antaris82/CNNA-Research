import Phase3_0271.LagCesaro

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag

namespace CNNA.PaperEWaiting

local notation "F" => TreeR QStar
local notation "num" => (TreeR.natR : TreeN → F)

theorem mean_nonpositive {f : TreeN → F} {x : F} (h : Mean f x)
    (hn : ∀ i, f i ≤ 𝟘) : x ≤ 𝟘 := by
    apply TreeR.le_of_not_lt
    intro hx
    have hp := TreeR.mul_pos c109_half_pos hx
    obtain ⟨K,hK⟩ := h _ hp
    obtain ⟨n,hN⟩ := absorb hp (K+𝟙)
    have ht := total_mono (g:=fun _ => 𝟘) hn n
    rw [total_const,mul_zero] at ht
    have hb := (from_small (hK n)).2
    have ha := TreeR.le_trans hb (TreeR.add_le_add_right _ ht)
    rw [zero_add] at ha
    have e : num n*x = num n*(c109Half*x) + num n*(c109Half*x) := by
        rw [← left_distrib,half_split]
    rw [e] at ha
    have hc := TreeR.add_le_add_right (-(num n*(c109Half*x))) ha
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hc
    have hlt := TreeR.add_lt_add_right K (TreeR.zero_lt_one (K:=QStar))
    rw [zero_add,add_comm 𝟙] at hlt
    exact TreeR.not_lt_of_le (TreeR.le_trans (hN n (TreeN.le_refl n)) hc) hlt

theorem mean_order {f g : TreeN → F} {x y : F} (hf : Mean f x) (hg : Mean g y)
    (h : ∀ i, f i ≤ g i) : x ≤ y := by
    have a := mean_nonpositive (hf.plus hg.negate) (fun i => by
        have b := TreeR.add_le_add_right (-(g i)) (h i)
        rwa [add_neg_cancel] at b)
    have b := TreeR.add_le_add_right y a
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at b

def Codes (f : TreeN → F) (P : TreeN → Prop) : Prop :=
    ∀ i, (f i = 𝟘 ∧ ¬ P i) ∨ (f i = 𝟙 ∧ P i)

theorem code_order {f g : TreeN → F} {P Q : TreeN → Prop}
    (hf : Codes f P) (hg : Codes g Q) (h : ∀ i, P i → Q i) :
    ∀ i, f i ≤ g i := by
    intro i
    rcases hf i with ⟨a,_⟩ | ⟨a,ha⟩
    · rcases hg i with ⟨b,_⟩ | ⟨b,_⟩
      · rw [a,b]
        exact TreeR.le_refl _
      · rw [a,b]
        exact TreeR.le_of_lt TreeR.zero_lt_one
    · rcases hg i with ⟨_,hb⟩ | ⟨b,_⟩
      · exact False.elim (hb (h i ha))
      · rw [a,b]
        exact TreeR.le_refl _

end CNNA.PaperEWaiting
