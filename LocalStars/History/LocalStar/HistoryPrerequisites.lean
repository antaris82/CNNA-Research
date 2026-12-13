module

public import LocalStar.HistoryInformation

@[expose] public section

/-!
# Task 16 — Part VIII (items 33–35). Domains of historical reconstruction

Reuses the order-level maps `HistInfo.ordResp` (final response) and `HistInfo.ordOmega` (`Ω`) of
Task 15, the strict-order theorem `omega_ord_injective` and the 24-order census `orders4`.

**H02 — exact domain statements.**
* duplicate-free orders: `(ordResp, ordOmega)` is injective (Task 15
  `complete_order_reconstruction`, restated as `final_omega_injective_nodup`);
* the duplicate-freeness hypothesis is **necessary** in the class of all child lists: the
  revisiting list `[c, c]` and the list `[c]` have the same final response and the same `Ω`
  (`revisit_collision`), so the pair map is not injective on lists with repetitions
  (`final_omega_not_injective`);
* on the 24 complete four-child orders the final response is constant
  (`ordResp_complete_const`), so `Ω` **alone** already determines the order there
  (`omega_alone_complete`), while the final response alone determines nothing
  (Task 15 `complete_order_collision`).
These are statements about the order-level maps; the ordering parameter is not time.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace HistPre

open Info HistInfo

variable {b : TreeN}

/-- Duplicate-free orders are determined by final response and `Ω` (restatement on the explicit
domain `NodupL`). -/
theorem final_omega_injective_nodup {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (h : pairMap ordResp ordOmega R₁ = pairMap ordResp ordOmega R₂) : R₁ = R₂ :=
  complete_order_reconstruction h₁ h₂ (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem addSel_idem (A : Sel b) (c : Child b) : addSel (addSel A c) c = addSel A c := by
  funext l
  show ((A l || single c l) || single c l) = (A l || single c l)
  cases A l <;> cases single c l <;> rfl

theorem opSumL_single (X : Op b) : opSumL [X] = X :=
  funext fun u => funext fun w => add_zero (X u w)

/-- `Ω` of a doubled step equals `Ω` of the single step. -/
theorem omegaH_double (X : Op b) : omegaH [X, X] = omegaH [X] := by
  funext u w
  show comm X (opSumL [X]) u w + omegaH [X] u w = omegaH [X] u w
  rw [opSumL_single, comm_self X u w, zero_add]

/-- **Necessity of duplicate-freeness**: the revisiting list `[c, c]` and `[c]` have the same
final response and the same `Ω`. -/
theorem revisit_collision (c : Child b) :
    ordResp [c, c] = ordResp [c] ∧ ordOmega [c, c] = ordOmega [c] ∧ ([c, c] : List (Child b)) ≠ [c] := by
  refine ⟨?_, omegaH_double _, fun e => nomatch (List.cons.inj e).2⟩
  show respR (addSel (addSel emptySel c) c) = respR (addSel emptySel c)
  rw [addSel_idem]

/-- The pair map is not injective on child lists with repetitions. -/
theorem final_omega_not_injective (c : Child b) :
    ¬ Function.Injective (pairMap (ordResp (b := b)) ordOmega) := fun h => by
  obtain ⟨e1, e2, hne⟩ := revisit_collision c
  exact hne (h (show pairMap ordResp ordOmega [c, c] = pairMap ordResp ordOmega [c] by
    show (ordResp [c, c], ordOmega [c, c]) = (ordResp [c], ordOmega [c])
    rw [e1, e2]))

/-- On the 24 complete orders the final response is constant. -/
theorem ordResp_complete_const {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) : ordResp R₁ = ordResp R₂ := by
  have e : ordSel R₁ = ordSel R₂ := (orders4_final Word.root h₁ h₂).2
  show respR (ordSel R₁) = respR (ordSel R₂)
  rw [e]

/-- **`Ω` alone determines a complete four-child order.** -/
theorem omega_alone_complete {R₁ R₂ : List (Child four)} (h₁ : InL R₁ orders4)
    (h₂ : InL R₂ orders4) (hΩ : ordOmega R₁ = ordOmega R₂) : R₁ = R₂ :=
  complete_order_reconstruction (orders4_valid R₁ h₁).1 (orders4_valid R₂ h₂).1
    (ordResp_complete_const h₁ h₂) hΩ

end HistPre
end LocalStar
end
