module

public import LocalStar.InformationFibers
public import LocalStar.HistorySecondOrder

@[expose] public section

/-!
# Task 15 — Part X. Construction histories: fibers of `History → FinalResponse`

Carrier: the existing local histories `LocalHistory b` (center, final selection, earlier
selections; latest first).  Maps:

* `endpointMap H = (H.center, H.final)` — the final network (center and selected star edges);
* `respMap H = H.finalResp = R_{A_m}` — the final center-retaining response on `LV b`;
* `omegaObs H = Ω(H)` — the second-order historical observable of the increments.

Results:
* the diagram `History → FinalNetwork → FinalResponse` commutes (`resp_factors_endpoint`); on
  the final selection the second map is injective (`respR_determines`), so the response retains
  exactly the final selection (`respMap_fiber`) — but **not the center** (`center_collision`);
* **mandatory obstruction** (CASE H): the two-child histories `H_{ij} : ∅ → {i} → {i,j}` and
  `H_{ji}` have the same final response and different `Ω` (`omega_collision`), hence `Ω` does not
  descend through the final response (`omega_not_descend`, `omega_no_global_factor`), and the
  complete history is not reconstructible from the final response (`history_not_from_response`);
* **reconstruction with additional data**: for complete one-child-at-a-time histories
  (`ordHist v R`, `R` duplicate-free and exhaustive) the pair (final response, `Ω`) determines the
  order (`complete_order_reconstruction`); the final response alone does not
  (`complete_order_collision`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace HistInfo

open Info

variable {b : TreeN}

/-- The final network of a history. -/
def endpointMap (H : LocalHistory b) : Word (Child b) × Sel b := (H.center, H.final)

/-- The final response of a history. -/
def respMap (H : LocalHistory b) : Op b := H.finalResp

/-- The second-order historical observable. -/
def omegaObs (H : LocalHistory b) : Op b := omegaH (incs respR H.final H.earlier)

/-- The diagram `History → FinalNetwork → FinalResponse` commutes. -/
theorem resp_factors_endpoint (H : LocalHistory b) : respMap H = respR (endpointMap H).2 := rfl

/-- The final response retains exactly the final selection. -/
theorem respMap_fiber (H₁ H₂ : LocalHistory b) : FiberEq respMap H₁ H₂ ↔ H₁.final = H₂.final := by
  constructor
  · intro h
    exact respR_determines (fun u w => congrFun (congrFun h u) w)
  · intro h
    show respR H₁.final = respR H₂.final
    rw [h]

/-- The center is forgotten by the final response. -/
def center_collision {v v' : Word (Child b)} (hv : v ≠ v') (i j : Child b) :
    Collision (respMap (b := b)) LocalHistory.center :=
  ⟨twoHist v i j, twoHist v' i j, rfl, hv⟩

/-- **CASE H — mandatory obstruction**: same final response, different `Ω`. -/
def omega_collision (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    Collision (respMap (b := b)) omegaObs :=
  ⟨twoHist v i j, twoHist v j i,
   funext fun u => funext fun w => two_child_response v i j u w,
   fun h => by
     have e := two_child_omega_opposite hij (LV.leaf j) (LV.leaf i)
     have h' := congrFun (congrFun h (LV.leaf j)) (LV.leaf i)
     change omegaH (incs respR (pairSel i j) [single i, emptySel]) (LV.leaf j) (LV.leaf i) =
       omegaH (incs respR (pairSel j i) [single j, emptySel]) (LV.leaf j) (LV.leaf i) at h'
     rw [← h', two_child_omega_entry hij] at e
     exact one_ne_zero' (eq_zero_of_eq_neg e)⟩

theorem omega_not_descend (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ¬ Factors (respMap (b := b)) omegaObs :=
  (omega_collision v hij).not_factors

theorem omega_no_global_factor (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ¬ ∃ g : Op b → Op b, ∀ H, omegaObs H = g (respMap H) :=
  (omega_collision v hij).not_global

theorem history_not_from_response (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ¬ ∃ g : Op b → LocalHistory b, ∀ H, g (respMap H) = H :=
  (omega_collision v hij).no_leftInv

/-! ## Complete one-child-at-a-time histories -/

/-- The order-level maps. -/
def ordResp (R : List (Child b)) : Op b := respR (ordSel R)
def ordOmega (R : List (Child b)) : Op b := omegaH (mapL (fun c => respR (single c)) R)

/-- **Reconstruction**: final response plus `Ω` determine a duplicate-free order. -/
theorem complete_order_reconstruction {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hr : ordResp R₁ = ordResp R₂) (hΩ : ordOmega R₁ = ordOmega R₂) : R₁ = R₂ :=
  omega_ord_injective h₁ h₂
    (fun l => congrFun (respR_determines (fun u w => congrFun (congrFun hr u) w)) l)
    (fun u w => congrFun (congrFun hΩ u) w)

/-- Two distinct complete orders collide under the final response. -/
theorem complete_order_collision {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hc₁ : ∀ c, InL c R₁) (hc₂ : ∀ c, InL c R₂) (hne : R₁ ≠ R₂) :
    ordResp R₁ = ordResp R₂ ∧ ordOmega R₁ ≠ ordOmega R₂ := by
  obtain ⟨hs, hΩ⟩ := complete_orders_static_vs_omega h₁ h₂ hc₁ hc₂ hne
  exact ⟨funext fun u => funext fun w => hs u w,
    fun e => hΩ (fun u w => congrFun (congrFun e u) w)⟩

end HistInfo
end LocalStar
end
