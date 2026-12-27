import Phase3_0271.D3CircularCloseness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.TransverseStability
open CNNA.PaperEWaiting.TransverseUniform CNNA.PaperEWaiting.CircularCloseness CNNA.PaperEWaiting.ProfileRadius
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.TransverseArcBound
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 4096
set_option maxHeartbeats 100000

def sig (a b : F) (k : TreeN) : F := signal a b (phaseX k) (phaseY k)
def slp (a b : F) (k : TreeN) : F := slope a b (phaseX k) (phaseY k)

theorem transverse_arc_bound (j : Child (r248Arity o)) (a b d R : F)
    (hP : 𝟘<a*a+b*b) (hR : 𝟘<R) (hD : Tiny d R) (hgap : d*d<a*a+b*b)
    (hRad : radius a b≤R) :
    ∃ ε C : F, 𝟘<ε ∧ 𝟘≤C ∧ ∀ k t : TreeN, ∀ δ : F,
      δ≤ε → C*δ<𝟙 →
      Tiny (sig a b k+ -d) δ → Tiny (sig a b (k+t)+ -d) δ →
      ((𝟘≤slp a b k ∧ 𝟘≤slp a b (k+t)) ∨ (slp a b k≤𝟘 ∧ slp a b (k+t)≤𝟘)) →
      D t≤C*δ ∨ 𝟙+ -D t≤C*δ := by
  obtain ⟨τ,ε,hτ,hε,hs⟩:=uniform_slope_margin (a*a+b*b) d R hR hgap
  obtain ⟨M,hM,hm⟩:=coordinate_stability a b R τ hP (TreeR.le_of_lt hR) hτ
  let B:=M+M
  let C:=B+B
  have hB:=TreeR.add_le_add hM hM
  rw [zero_add] at hB
  have hC:=TreeR.add_le_add hB hB
  rw [zero_add] at hC
  refine ⟨ε,C,hε,hC,?_⟩
  intro k t δ hδ hsmall hk ht sign
  have hxy:=phase_unit_actual j k
  have hXY:=phase_unit_actual j (k+t)
  have hh (n : TreeN) : Tiny (sig a b n) R := by
    have z:=signal_bounded a b (phaseX n) (phaseY n) (phase_unit_actual j n) hP
    exact (show Tiny (sig a b n) (radius a b) from z).widen hRad
  have htk:=hs (sig a b k) (slp a b k) (rotated_norm a b _ _ hxy) (hh k) hD (hk.widen hδ)
  have htt:=hs (sig a b (k+t)) (slp a b (k+t)) (rotated_norm a b _ _ hXY) (hh (k+t)) hD (ht.widen hδ)
  have hnτ : -τ<𝟘 := by
    have h:=TreeR.add_lt_add_right (-τ) hτ
    rwa [zero_add,add_neg_cancel] at h
  have hsame : (τ≤slp a b k ∧ τ≤slp a b (k+t)) ∨ (slp a b k≤ -τ ∧ slp a b (k+t)≤ -τ) := by
    rcases sign with h|h
    · left
      exact ⟨htk.elim id (fun z=>False.elim (TreeR.not_lt_of_le (TreeR.le_trans h.1 z) hnτ)),
        htt.elim id (fun z=>False.elim (TreeR.not_lt_of_le (TreeR.le_trans h.2 z) hnτ))⟩
    · right
      exact ⟨htk.elim (fun z=>False.elim (TreeR.not_lt_of_le (TreeR.le_trans z h.1) hτ)) id,
        htt.elim (fun z=>False.elim (TreeR.not_lt_of_le (TreeR.le_trans z h.2) hτ)) id⟩
  have hd := hk.minus ht
  rw [neg_add,neg_neg,add_add_add_comm,neg_add_cancel,add_zero] at hd
  obtain ⟨hx,hy⟩:=hm _ _ _ _ (δ+δ) hxy hXY (hh k) (hh (k+t)) hsame hd
  have he : M*(δ+δ)=B*δ := by rw [left_distrib,right_distrib]
  rw [he] at hx hy
  have he' : B*δ+B*δ=C*δ := (right_distrib B B δ).symm
  have h:=circular_distance j k t (B*δ) (by rw [he']; exact hsmall) ?_ ?_
  rw [he'] at h
  · exact h
  · have z:=hx.negate; rwa [neg_add,neg_neg,add_comm] at z
  · have z:=hy.negate; rwa [neg_add,neg_neg,add_comm] at z

end CNNA.PaperEWaiting.TransverseArcBound
