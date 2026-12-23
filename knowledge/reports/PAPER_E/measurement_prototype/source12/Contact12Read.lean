import Contact12Adaptive
import LocalStar.ScalarStrength

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless LocalStar.Scalar
namespace CNNA.PaperETrigger.Live
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
def IsFlag (x : F) := x = 𝟘 ∨ x = 𝟙
def correct (x : F) (b : Bool) := (b = true → 𝟘 < x) ∧ (b = false → x < 𝟙)
def sampleFlag (z : CSeq QStar) :=
  decideBit 𝟘 𝟙 (approxAt z (s (gapIndex (𝟘:QStar) 𝟙)))
theorem accurate (z : CSeq QStar) : correct (mkR z) (sampleFlag z) := by
  have hp : (𝟘:QStar) < 𝟙 := TreeR.lt_of_ofQ_lt (by rw [ofQ_zero,ofQ_one];exact TreeR.zero_lt_one)
  have h := decideBit_spec hp (approxAt_close z _)
  rw [ofQ_zero,ofQ_one] at h
  exact h
theorem forced {x : F} (b : Bool) (hc : correct x b) (d : Bool)
    (hd : x = if d then 𝟙 else 𝟘) : b = d := by
  cases b <;> cases d
  · rfl
  · have hh := hc.2 rfl
    change x = 𝟙 at hd
    rw [hd] at hh
    exact False.elim (TreeR.lt_irrefl _ hh)
  · have hh := hc.1 rfl
    change x = 𝟘 at hd
    rw [hd] at hh
    exact False.elim (TreeR.lt_irrefl _ hh)
  rfl
def readFlag (x : F) (h : IsFlag x) : {b : Bool // correct x b} :=
  uniqueBit correct sampleFlag accurate x (by
    intro b d hb hd
    rcases h with h|h
    · exact (forced b hb false h).trans (forced d hd false h).symm
    exact (forced b hb true h).trans (forced d hd true h).symm)
end CNNA.PaperETrigger.Live
