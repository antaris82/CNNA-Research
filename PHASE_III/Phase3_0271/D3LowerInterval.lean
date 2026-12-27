import Phase3_0271.D3ProfilePhaseLipschitz

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ClosedIntervalMean CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperEWaiting.ActualCross CNNA.PaperEWaiting.ActualIntervals

namespace CNNA.PaperEWaiting.LowerInterval
local notation "F" => TreeR QStar
local notation "q" => (ofQ quarterQ : F)
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

theorem quarter_pos : 𝟘<q := by
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ (by decide +kernel)

theorem quarter_gap : q<(𝟙:F)+ -q := by
  rw [← ofQ_one,← ofQ_neg,← ofQ_add]
  exact ofQ_lt_ofQ (by decide +kernel)

theorem centered_interval (θ r : F) (hθ : 𝟘≤θ ∧ θ≤𝟙) (hr : 𝟘<r) (hq : r<q) :
    ∃ I : Interval, I.length=r ∧ ∀ x : F, I.closure x→Tiny (x+ -θ) r := by
  have h0:=TreeR.le_of_lt hr
  rcases TreeR.lt_cotrans θ quarter_gap with h|h
  · have hlo:𝟘≤θ+ -r := by
      have z:=TreeR.add_le_add_right (-r) (TreeR.le_of_lt (TreeR.lt_trans hq h))
      rwa [add_neg_cancel] at z
    have hlu:θ+ -r≤θ := by
      have z:=TreeR.add_le_add_left θ (TreeR.neg_le_neg h0)
      rwa [neg_zero,add_zero] at z
    let I : Interval:=⟨θ+ -r,θ,⟨hlo,TreeR.le_trans hlu hθ.2⟩,hθ⟩
    refine ⟨I,?_,?_⟩
    · rw [length_ordered I hlu]
      change θ+ -(θ+ -r)=r
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    · intro x hx
      change θ+ -r≤x ∧ x≤θ at hx
      have a:=TreeR.add_le_add_right (-θ) hx.1
      rw [add_right_comm,add_neg_cancel,zero_add] at a
      have b:=TreeR.add_le_add_right (-θ) hx.2
      rw [add_neg_cancel] at b
      exact ⟨a,TreeR.le_trans b h0⟩
  · have hr':θ+r≤𝟙 := by
      have y:=TreeR.add_le_add_left θ (TreeR.le_of_lt hq)
      have v:=TreeR.add_le_add_right q (TreeR.le_of_lt h)
      rw [add_assoc,neg_add_cancel,add_zero] at v
      exact TreeR.le_trans y v
    have hθr:=TreeR.le_of_lt (above (x:=θ) hr)
    let I : Interval:=⟨θ,θ+r,hθ,⟨TreeR.le_trans hθ.1 hθr,hr'⟩⟩
    refine ⟨I,?_,?_⟩
    · rw [length_ordered I hθr]
      change θ+r+ -θ=r
      rw [add_right_comm,add_neg_cancel,zero_add]
    · intro x hx
      change θ≤x ∧ x≤θ+r at hx
      have a:=TreeR.add_le_add_right (-θ) hx.1
      rw [add_neg_cancel] at a
      have b:=TreeR.add_le_add_right (-θ) hx.2
      rw [add_right_comm,add_neg_cancel,zero_add] at b
      have hn:=TreeR.neg_le_neg h0
      rw [neg_zero] at hn
      exact ⟨TreeR.le_trans hn a,b⟩

end CNNA.PaperEWaiting.LowerInterval
