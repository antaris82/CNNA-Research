import Phase3_0270.Anchor
import Phase3_0270.ActualReturns
import Phase3_0270.PairTest
import Phase3_0270.Threshold

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


private theorem subtract {x y z : F} (h : x+y=z+z) (g : z<x) : y<z := by
  have hh := TreeR.add_lt_add_right y g
  rw [h] at hh
  have ht := TreeR.add_lt_add_right (-z) hh
  rwa [add_right_comm,add_neg_cancel,zero_add,add_assoc,add_neg_cancel,add_zero] at ht

theorem reciprocal_rigidity {A B : TreeN → TreeN} (a b : F)
    (ha : 𝟘<a) (hb : 𝟘<b) (h : Meter false a A) (g : Meter true b B)
    (ht : ∃ n, Tail A B n) : a=𝟙 ∧ b=𝟙 := by
  obtain ⟨N,ht⟩ := ht
  have hs := rate_sum ha hb h g ht
  have hr := actual_returns ha
  have fix := anchor ha hb hs h g ht hr
  have he : a=𝟙 := by
    apply TreeR.eq_of_not_apart
    intro happ
    rcases happ with hlt|hgt
    · exact no_pair (l:=o) ha (by rw [TreeR.natR_zero]; exact ha)
        (by change a<num u; rwa [TreeR.natR_one]) hr
        (noncross hs h g fix hr (Or.inl rfl) hlt)
    · have hlt : a < 𝟙+𝟙 := by
        have hh := TreeR.add_lt_add_right a hb
        rwa [zero_add,add_comm b,hs] at hh
      exact no_pair (l:=u) ha (by rwa [TreeR.natR_one])
        (by rwa [successor,TreeR.natR_one]) hr
        (noncross hs h g fix hr (Or.inr rfl) (subtract hs hgt))
  rw [he] at hs
  exact ⟨he,add_left_cancel hs⟩

theorem threshold_rigidity {A B : TreeN → TreeN} {X Y : F}
    (hx : 𝟘<X) (hy : 𝟘<Y) (h : Priced false X A) (g : Priced true Y B) :
    (∃ n, Tail A B n) ↔ X=𝟙 ∧ Y=𝟙 :=
  prices hx hy h g reciprocal_rigidity

end CNNA.PaperECalibration
