import Phase3_0271.DotFixedGain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.DotActiveDetector
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o

theorem reserve_lo (z : F) : 𝟘 ≤ reserve z := by
  have h := TreeR.add_le_add_right (-response z) (response_hi z)
  rw [add_neg_cancel] at h
  exact h

theorem fraction_ge_response (z : F) : response z ≤ fraction z := by
  have h := prod_nonneg (response_lo z) (reserve_lo z)
  have he : response z + response z*reserve z = fraction z := by
    let X := PE.var o
    let U := PE.one
    unfold reserve fraction
    exact polyCheck_sound (lookup [response z]) (show polyCheck
      (X+X*(U+ -X)) (X*(U+U+ -X)) = true from by decide +kernel)
  have hh := TreeR.add_le_add_left (response z) h
  rw [add_zero,he] at hh
  exact hh

theorem clamp_dominates {z : F} (hz : z ≤ 𝟙) : z ≤ response z := by
  apply TreeR.le_of_not_lt
  intro h
  have hpos := TreeR.lt_of_le_of_lt (response_lo z) h
  have he : response z = z := r84C_clampR_fixed 𝟙 TOField.zero_le_one z (TreeR.le_of_lt hpos) hz
  rw [he] at h
  exact TreeR.lt_irrefl _ h

theorem clamp_strict {z : F} (hz : z < 𝟙) : response z < 𝟙 := by
  obtain ⟨q,hq,hq1⟩ := TreeR.exists_rat_between hz
  rcases TOField.le_or_lt q 𝟘 with h|h
  · have hq0 : ofQ q ≤ (𝟘 : F) := by
      rw [← ofQ_zero]
      exact ofQ_le_ofQ h
    rw [response_zero (TreeR.le_trans (TreeR.le_of_lt hq) hq0)]
    exact TreeR.zero_lt_one
  · exact TreeR.lt_of_le_of_lt (Scalar.clampR_le_of TOField.zero_le_one
      (TOField.le_of_lt h) (TreeR.le_of_lt hq)) hq1

theorem fraction_strict {z : F} (hz : z < 𝟙) : fraction z < 𝟙 := by
  have h := TreeR.add_lt_add_right (-response z) (clamp_strict hz)
  rw [add_neg_cancel] at h
  have hh := TreeR.add_lt_add_right (fraction z) (TreeR.mul_pos h h)
  rw [zero_add] at hh
  change fraction z < reserve z*reserve z + fraction z at hh
  rw [add_comm (reserve z * reserve z) (fraction z),fraction_complement] at hh
  exact hh

theorem unit_invariant (P K X : F) (hp : 𝟘 ≤ P) (hk : 𝟘 ≤ K)
    (hgain : K*P = 𝟙) (hx : 𝟘 ≤ X) (hu : X ≤ P+P) :
    𝟘 ≤ residualStep P K X ∧ residualStep P K X ≤ P := by
  obtain ⟨hl,hh⟩ := residual_bounds P K X hp
  constructor
  · apply TreeR.le_of_not_lt
    intro h
    have hl' := TreeR.lt_of_le_of_lt hl h
    have hzero := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hl')
    rw [mul_zero] at hzero
    rw [residualStep,fraction_zero hzero,mul_zero,neg_zero,add_zero] at h
    exact TreeR.not_lt_of_le hx h
  · have hs := TreeR.add_le_add_right (-P) hu
    rw [add_assoc,add_neg_cancel,add_zero] at hs
    have hz := TreeR.mul_le_mul_of_nonneg_left hk hs
    rw [hgain] at hz
    have hf := TreeR.le_trans (clamp_dominates hz) (fraction_ge_response (K*(X+ -P)))
    have hm := TreeR.mul_le_mul_of_nonneg_left hp hf
    rw [← mul_assoc,mul_comm P K,hgain,one_mul] at hm
    have ht := TreeR.add_le_add_left X (TreeR.neg_le_neg hm)
    have he : X + -(X + -P) = P := by rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [he] at ht
    exact ht

theorem unit_backlog (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F)
    (hp : 𝟘 ≤ P) (hk : 𝟘 ≤ K) (hgain : K*P = 𝟙)
    (hy : Y o = 𝟘) (hstep : ∀ t, 𝟘 ≤ Y (s t) + -Y t ∧ Y (s t) + -Y t ≤ P)
    (t : TreeN) : 𝟘 ≤ backlog p g P K Y t ∧ backlog p g P K Y t ≤ P := by
  induction t with
  | nil =>
    change 𝟘 ≤ Y o + -(P*𝟘) ∧ Y o + -(P*𝟘) ≤ P
    rw [hy,mul_zero,neg_zero,add_zero]
    exact ⟨TreeR.le_refl _,hp⟩
  | cons d t ih =>
    cases d
    change 𝟘 ≤ backlog p g P K Y (s t) ∧ backlog p g P K Y (s t) ≤ P
    rw [backlog_step]
    have h₁ := TreeR.add_le_add ih.1 (hstep t).1
    rw [zero_add] at h₁
    exact unit_invariant P K _ hp hk hgain h₁ (TreeR.add_le_add ih.2 (hstep t).2)

theorem no_complete_at_unit_gain (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F)
    (hp : 𝟘 ≤ P) (hk : 𝟘 < K) (hgain : K*P = 𝟙)
    (hy : Y o = 𝟘) (hstep : ∀ t, 𝟘 ≤ Y (s t) + -Y t ∧ Y (s t) + -Y t < P)
    (t : TreeN) : lamp p g (output p g P K Y t) < 𝟙 := by
  have hb := (unit_backlog p g P K Y hp (TreeR.le_of_lt hk) hgain hy
    (fun t => ⟨(hstep t).1,TreeR.le_of_lt (hstep t).2⟩) t).2
  have hu : backlog p g P K Y t + (Y (s t) + -Y t) < P+P := by
    exact TreeR.lt_of_le_of_lt (TreeR.add_le_add_right (Y (s t) + -Y t) hb)
      (by have h := TreeR.add_lt_add_right P (hstep t).2
          rw [add_comm _ P] at h
          exact h)
  have hh := TreeR.add_lt_add_right (-P) hu
  rw [add_assoc P P (-P),add_neg_cancel,add_zero] at hh
  have hprod := TreeR.mul_lt_mul_of_pos_left hk hh
  rw [hgain] at hprod
  have hform : Y (s t) + -((mass p g (walk p g P K Y t)+𝟙)*P) =
      backlog p g P K Y t + (Y (s t) + -Y t) + -P := by
    unfold backlog
    let A := PE.var o
    let B := PE.var (s o)
    let C := PE.var (s (s o))
    let P' := PE.var (s (s (s o)))
    let U := PE.one
    exact polyCheck_sound (lookup [Y t,Y (s t),mass p g (walk p g P K Y t),P])
      (show polyCheck (B+ -((C+U)*P')) (A+ -(P'*C)+(B+ -A)+ -P') = true from by decide +kernel)
  rw [output,fresh,lamp_fresh,hform]
  exact fraction_strict hprod

theorem shifted_dark_fraction (p : N) (g : FFLateralSite) (xs : List (OmegaHaarNamedEnergyCompletion p))
    (h : Packed p g xs) (hl : ∀ v ∈ xs, lamp p g v < 𝟙) :
    ∀ v ∈ shift p g xs, lamp p g v < 𝟙 := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  have hp : ∃ (r b : F) (n : TreeN),
    w = omegaHaarCompletion_add p (omegaHaarCompletion_scale p r (ffDRPPhaseReady p g))
      (omegaHaarCompletion_scale p b (ffDRPPhaseRecord p g (s n))) := by
    induction xs with
    | nil => cases hw
    | cons x xs ih =>
      rw [Packed] at h
      rcases List.mem_cons.mp hw with e|e
      · rw [e]; exact h.1
      · exact ih h.2 (fun v hv => hl v (List.mem_cons_of_mem _ hv)) e (List.mem_map.mpr ⟨w,e,rfl⟩)
  obtain ⟨r,b,n,he⟩ := hp
  rw [he,lamp_rotate,← he]
  exact hl w hw

theorem unit_tape_no_complete (p : N) (g : FFLateralSite) (P K : F) (Y : TreeN → F)
    (hp : 𝟘 ≤ P) (hk : 𝟘 < K) (hgain : K*P = 𝟙)
    (hy : Y o = 𝟘) (hstep : ∀ t, 𝟘 ≤ Y (s t) + -Y t ∧ Y (s t) + -Y t < P)
    (t : TreeN) : ∀ v ∈ walk p g P K Y t, lamp p g v < 𝟙 := by
  induction t with
  | nil => intro v hv; cases hv
  | cons d t ih =>
    cases d
    intro v hv
    change v ∈ output p g P K Y t :: shift p g (walk p g P K Y t) at hv
    rcases List.mem_cons.mp hv with e|e
    · rw [e]
      exact no_complete_at_unit_gain p g P K Y hp hk hgain hy hstep t
    · exact shifted_dark_fraction p g _ (walk_packed p g P K Y t) ih v e

end CNNA.DotActiveDetector
