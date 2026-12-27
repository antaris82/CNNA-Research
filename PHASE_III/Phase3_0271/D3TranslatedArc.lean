import Phase3_0271.D3EarlySector
import Phase3_0271.D3LatePositiveMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperECarry CNNA.PaperELagCoding
open CNNA.PaperEWaiting.PhaseArc CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.EarlyProfile
open CNNA.PaperEWaiting.EarlySector CNNA.PaperEWaiting.ActualCode CNNA.PaperEWaiting
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.TranslatedArc

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem rev_lt {x y : F} (h : x<y) : -y< -x := by
  have t := TreeR.add_lt_add_right (-y) h
  rw [add_neg_cancel] at t
  have z := TreeR.add_lt_add_right (-x) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

theorem translated_phase (j t n : TreeN) : phaseAt j n+D t=phaseAt (j+t) n ∨
    phaseAt j n+D t=phaseAt (j+t) n+𝟙 := by
  unfold phaseAt
  rw [d_add]
  have e : j+(n+n)+t=j+t+(n+n) := by rw [TreeN.add_assoc,TreeN.add_comm (n+n) t,← TreeN.add_assoc]
  rw [e]
  cases carry (j+(n+n)) t with
  | false => rw [bit_zero,add_zero]; exact Or.inl rfl
  | true => rw [bit_one]; exact Or.inr rfl

private theorem width_index (j : TreeN) : D (s (j+s j)) = stride j := by
  unfold stride
  rw [TreeN.succ_add]

theorem translated_code (j : TreeN) (L U : F) (hL : 𝟘<L) (hLU : L<U) (hU : U<𝟙) :
    ∃ f : TreeN→F, ∃ a : F, 𝟘<a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → L<phaseAt j n ∧ phaseAt j n<U := by
  have low : 𝟘≤𝟙+ -U := TreeR.le_of_lt (gap_pos hU)
  have sep := TreeR.add_lt_add_right 𝟙 (rev_lt hLU)
  rw [add_comm (-U),add_comm (-L)] at sep
  have upper : 𝟙+ -L < (𝟙:F) := by
    have t := rev_lt hL
    rw [neg_zero] at t
    have z:=TreeR.add_lt_add_right 𝟙 t
    rwa [add_comm (-L),zero_add] at z
  obtain ⟨m,hml,hmh⟩ := aperiodic.dense low sep upper
  let t := s m+s m
  let b := stride m
  have hLb : L+b<𝟙 := by
    have z:=TreeR.add_lt_add_right L hmh
    rw [add_comm b,add_assoc,neg_add_cancel,add_zero] at z
    exact z
  have hb : 𝟘<b := aperiodic.pos m
  have hcap : 𝟘<𝟙+ -(L+b) := gap_pos hLb
  have hcap1 : 𝟙+ -(L+b) < (𝟙:F) := by
    have z := rev_lt (TreeR.lt_trans hL (above hb))
    rw [neg_zero] at z
    have q := TreeR.add_lt_add_right 𝟙 z
    rwa [zero_add,add_comm (-(L+b))] at q
  obtain ⟨k,hk,hka⟩ := aperiodic.dense (TreeR.le_refl 𝟘) hcap hcap1
  let a:=stride k
  let q:=k+s k
  let f:=rotateCode (j+t) q
  have hm := orbit_arc_mean (j+t) q
  rw [show D (s q)=a from width_index k] at hm
  have hs := orbit_arc (j+t) q
  rw [show D (s q)=a from width_index k] at hs
  have hsum : L+b+a<𝟙 := by
    have z := TreeR.add_lt_add_right (L+b) hka
    rw [add_comm a,add_assoc (𝟙:F),neg_add_cancel,add_zero] at z
    exact z
  refine ⟨f,a,hk,hm,?_,?_⟩
  · intro n
    rcases hs.sector n with z|z
    · exact Or.inl z.1
    · exact Or.inr z.1
  · intro n hn
    change rotateCode (j+t) q n=𝟙 at hn
    have hz : 𝟙 ≤ phaseAt (j+t) n+a := by
      rcases hs.sector n with z|z
      · rw [hn] at z
        exact False.elim (TreeR.lt_irrefl _ (z.1 ▸ TreeR.zero_lt_one))
      · exact z.2
    have hx := (d_range (j+(n+n))).2
    change phaseAt j n ≤ 𝟙 at hx
    have hy := (d_range (j+t+(n+n))).2
    change phaseAt (j+t) n ≤ 𝟙 at hy
    rcases translated_phase j t n with e|e
    · change phaseAt j n+b=phaseAt (j+t) n at e
      rw [← e] at hz hy
      have z := TreeR.lt_of_lt_of_le hsum hz
      have hl := rem_lt (z:=a) z
      have hl' := rem_lt (z:=b) hl
      have hu : phaseAt j n < U := by
        have z := TreeR.add_lt_add_right U hml
        rw [add_assoc,neg_add_cancel,add_zero,add_comm b U] at z
        exact rem_lt (z:=b) (TreeR.lt_of_le_of_lt hy z)
      exact ⟨hl',hu⟩
    · change phaseAt j n+b=phaseAt (j+t) n+𝟙 at e
      have z := TreeR.add_le_add_right b hx
      rw [e,add_comm 𝟙 b] at z
      have hz' := remove_r (z:=(𝟙:F)) z
      have ht := TreeR.add_le_add_right a hz'
      have hb' : b+a<𝟙 := by
        have p := TreeR.add_lt_add_right (b+a) hL
        rw [zero_add,← add_assoc] at p
        exact TreeR.lt_trans p hsum
      exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans hz ht) hb')

private theorem phase_early_eq (i : Bool) (n : TreeN) :
    phaseAt (if i then u else TreeN.two) n=D (earlyBlock i n) := by
  cases i
  · change D (s (s o)+(n+n))=D (s n+s n)
    rw [TreeN.succ_add,TreeN.add_succ,TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
  · change D (s o+(n+n))=D (s (n+n))
    rw [TreeN.succ_add,TreeN.zero_add]

theorem actual_early_positive_mean (j : Child (r248Arity o)) (i : Bool) (ε : F) (hε : 𝟘<ε) :
    ∃ f : TreeN→F, ∃ a : F, 𝟘<a ∧ Mean f a ∧ (∀ n, f n=𝟘 ∨ f n=𝟙) ∧
      ∀ n, f n=𝟙 → starts i true (earlyBlock i n)=true ∧
      𝟘<excess i true (earlyBlock i n) ∧ excess i true (earlyBlock i n)<ε := by
  obtain ⟨a,b,ha,hab,hb,h⟩ := actual_early_sector j i ε hε
  obtain ⟨f,m,hm,hmean,hbit,hf⟩ := translated_code (if i then u else TreeN.two) a b ha hab hb
  refine ⟨f,m,hm,hmean,hbit,?_⟩
  intro n hn
  have t:=hf n hn
  rw [phase_early_eq] at t
  exact h n t.1 t.2

end CNNA.PaperEWaiting.TranslatedArc
