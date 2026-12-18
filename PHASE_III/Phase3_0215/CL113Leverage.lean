import Phase3_0215.CL113Inverse
import Phase3_0212.CL110Flux
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Leverage.lean, body verbatim; integrated as native module Phase3_0215.CL113Leverage; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "G" => omegaGreenUnitColumn

def gf113HullWith (a : V) (e : E) (B : List V) : List E :=
    let L := omegaComputedTerminalHullEdges a B
    if memB e L then L else e::L

theorem gf113_hull_with_nodup (a : V) (e : E) (B : List V) : NodupL (gf113HullWith a e B) := by
    unfold gf113HullWith
    dsimp only
    cases h : memB e (omegaComputedTerminalHullEdges a B)
    · exact ⟨(memB_false_iff _ _).mp h,omegaComputedTerminalHullEdges_nodup _ _⟩
    · exact omegaComputedTerminalHullEdges_nodup _ _

theorem gf113_hull_with_edge (a : V) (e : E) (B : List V) : InL e (gf113HullWith a e B) := by
    unfold gf113HullWith
    dsimp only
    cases h : memB e (omegaComputedTerminalHullEdges a B)
    · exact Or.inl rfl
    · exact (memB_iff _ _).mp h

theorem gf113_hull_contains (a : V) (e f : E) (B : List V) (y : V)
    (hy : InL y B) (hf : InL f (omegaComputedPairHullEdges a y)) :
    InL f (gf113HullWith a e B) := by
    have hh := (omegaComputedTerminalHullEdges_mem_iff_anchor a B f).mpr
      ⟨y,hy,(omegaComputedPairHullEdges_mem_iff a y f).mp hf⟩
    unfold gf113HullWith
    dsimp only
    cases h : memB e (omegaComputedTerminalHullEdges a B)
    · exact Or.inr hh
    · exact hh

theorem gf113_dot_flux (a : V) (e : E) (B : List V) (u : V → QStar) :
    gf113Dot B (gf113Chi a e) u = gf110Flux a B u e := by
    unfold gf113Dot gf110Flux
    apply sumL_congr
    intro x _
    exact mul_comm _ _

theorem gf113_dot_green (a : V) (B : List V) (u : V → QStar) :
    gf113Dot B u (gf113Act (G a) B u) = omegaGreenBalancedPairing a B B u u := by
    unfold gf113Dot gf113Act omegaGreenBalancedPairing
    apply sumL_congr
    intro x _
    congr 1
    apply sumL_congr
    intro y _
    exact mul_comm _ _

theorem gf113_actual_square_ledger (a : V) (e : E) (B : List V) (u : V → QStar) :
    gf113Dot B u (gf113Act (G a) B u) =
      sumL (gf113HullWith a e B) (fun f => gf110Flux a B u f * gf110Flux a B u f) := by
    rw [gf113_dot_green]
    exact gf110_pairing_flux a B B u u _ (gf113_hull_with_nodup _ _ _)
      (fun y hy f hf => gf113_hull_contains a e f B y hy hf)

theorem gf113_actual_square_bound (a : V) (e : E) (B : List V) (u : V → QStar) :
    let z := gf113Dot B (gf113Chi a e) u
    z*z ≤ gf113Dot B u (gf113Act (G a) B u) := by
    dsimp only
    rw [gf113_actual_square_ledger a e B u,gf113_dot_flux]
    let F := gf113HullWith a e B
    let s := fun f => gf110Flux a B u f * gf110Flux a B u f
    change s e ≤ sumL F s
    rw [← sumL_pt_mem (gf113_hull_with_nodup a e B) (gf113_hull_with_edge a e B) s]
    apply sumL_le
    intro f _
    by_cases h : f = e
    · rw [h,pt_self,one_mul]
      exact TOField.le_refl _
    · rw [pt_ne h,zero_mul]
      exact mul_self_nonneg _

theorem gf113_actual_leverage_remainder (a : V) (e : E) (B : List V) (u : V → QStar)
    (hu : ∀ x, InL x B → gf113Act (G a) B u x = gf113Chi a e x) :
    let z := gf113Dot B (gf113Chi a e) u
    𝟘 ≤ z + -(z*z) := by
    dsimp only
    have h := gf113_actual_square_bound a e B u
    have hh : gf113Dot B u (gf113Act (G a) B u) = gf113Dot B (gf113Chi a e) u := by
      unfold gf113Dot
      apply sumL_congr
      intro x hx
      rw [hu x hx,mul_comm]
    rw [hh] at h
    exact TOField.sub_nonneg_of_le h

theorem gf113_actual_leverage (a : V) (e : E) (B : List V) (u : V → QStar)
    (hu : ∀ x, InL x B → gf113Act (G a) B u x = gf113Chi a e x) :
    let z := gf113Dot B (gf113Chi a e) u
    𝟘 ≤ z ∧ z ≤ 𝟙 :=
    gf113_leverage_bound _ (gf113_actual_leverage_remainder a e B u hu)

theorem gf113_actual_denominator (a : V) (e : E) (B : List V) (u : V → QStar) (r : QStar)
    (hr : 𝟘 < r) (hu : ∀ x, InL x B → gf113Act (G a) B u x = gf113Chi a e x) :
    𝟘 < 𝟙 + (r + -𝟙)*gf113Dot B (gf113Chi a e) u :=
    gf113_terminal_denominator r _ hr (gf113_actual_leverage_remainder a e B u hu)

theorem gf113_chi_anchor (a : V) (e : E) : gf113Chi a e a = 𝟘 := by
    have h : ¬ InL e (omegaComputedPairHullEdges a a) := by
      intro h
      have hh := (omegaComputedPairHullEdges_mem_iff a a e).mp h
      exact hh.elim (fun h => h.1 h.2) (fun h => h.2 h.1)
    rw [gf113Chi,(memB_false_iff _ _).mpr h]
    rfl

def gf113BaselineSolve (a : V) (B : List V) (ha : InL a B) (f : V → QStar) (x : V) : QStar :=
    gf113Act (omegaFiniteDtNMatrix a B ha) B f x

theorem gf113_baseline_solve (a : V) (B : List V) (ha : InL a B) (hB : NodupL B)
    (f : V → QStar) (hf : f a = 𝟘) (x : V) (hx : InL x B) :
    gf113Act (G a) B (gf113BaselineSolve a B ha f) x = f x := by
    unfold gf113Act gf113BaselineSolve
    by_cases hxa : x = a
    · subst x
      rw [hf]
      apply sumL_eq_zero
      intro y _
      rw [omegaGreenUnitColumn_self_zero,zero_mul]
    · calc
        _ = sumL B (fun t => sumL B (fun v =>
                  G a x v * omegaFiniteDtNMatrix a B ha v t * f t)) := by
            rw [← sumL_swap]
            apply sumL_congr
            intro v _
            unfold gf113Act
            rw [← sumL_mul_left]
            apply sumL_congr
            intro t _
            rw [mul_assoc]
        _ = sumL B (fun t => pt x t * f t) := by
            apply sumL_congr
            intro t ht
            rw [sumL_mul_right]
            by_cases hta : t = a
            · subst t
              rw [hf,mul_zero,mul_zero]
            · rw [r190DtN_green_column_action a x B ha hB hx (Ne.symm hxa) t hta]
              by_cases h : t = x
              · subst t
                rw [omegaTerminalImpulse_self,pt_self]
              · rw [omegaTerminalImpulse_other _ _ h,pt_ne h]
        _ = f x := sumL_pt_mem hB hx f

def gf113GroundedWeightedSolve (a : V) (e : E) (r : QStar) (B : List V)
    (ha : InL a B) (f : V → QStar) (x : V) : QStar :=
    let u := gf113BaselineSolve a B ha (gf113Chi a e)
    let v := gf113BaselineSolve a B ha f
    let d := r + -𝟙
    let z := gf113Dot B (gf113Chi a e) u
    let l := gf113Dot B (gf113Chi a e) v
    v x + -(inv (𝟙 + d*z) * (d*l) * u x)

theorem gf113_grounded_weighted_solve (a : V) (e : E) (r : QStar) (hr : 𝟘 < r)
    (B : List V) (ha : InL a B) (hB : NodupL B) (f : V → QStar) (hf : f a = 𝟘)
    (x : V) (hx : InL x B) :
    gf113Act (gf113WeightedGreen a e r) B (gf113GroundedWeightedSolve a e r B ha f) x = f x := by
    let u := gf113BaselineSolve a B ha (gf113Chi a e)
    let v := gf113BaselineSolve a B ha f
    have hu := gf113_baseline_solve a B ha hB (gf113Chi a e) (gf113_chi_anchor a e)
    have hv := gf113_baseline_solve a B ha hB f hf
    exact gf113_inverse_solution a e r B u v f hu hv
      (LocalStar.ne_zero_of_pos (gf113_actual_denominator a e B u r hr hu)) x hx

end LocalStar.Rootless

#print axioms LocalStar.Rootless.gf113_actual_square_ledger
#print axioms LocalStar.Rootless.gf113_actual_square_bound
#print axioms LocalStar.Rootless.gf113_actual_leverage_remainder
#print axioms LocalStar.Rootless.gf113_actual_leverage
#print axioms LocalStar.Rootless.gf113_actual_denominator
#print axioms LocalStar.Rootless.gf113_baseline_solve
#print axioms LocalStar.Rootless.gf113_grounded_weighted_solve
