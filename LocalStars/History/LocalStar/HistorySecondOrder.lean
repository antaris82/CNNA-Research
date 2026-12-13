module

public import LocalStar.HistoryIncrements
public import LocalStar.HistoryOrders

@[expose] public section

/-!
# Task 12 — Part V (D7). Specialization of the increment algebra to local-star histories

Specialization of the generic identities of `HistoryIncrements` to the center-retaining responses
`K_i = R_{A_i}` (existing `respR`, existing selections `Sel b`).

* `incs_ord` — for a one-child-at-a-time history (`ordHist`, order `R = [c_m, …, c_1]` latest
  first) the increments are exactly the single child-edge responses:
  `D_i = R_{\{c_{i+1}\}}` (response additivity `respR_split`).
* **`ordSigma_omega`** — `Σ_C(R) = Σ_{j<i} [R_{c_i}, R_{c_j}]` (B3 with `R_∅ = 0`), and in wedge
  form each term is `σ_{c_i} ∧ σ_{c_j}`; entrywise this gives back the existing pairwise-order
  formula `ordSigma_leaf`.
* **`omega_ord_injective`** — the ordered child-edge second-order data determine a complete order
  (the existing `ordSigma_injective`, transported, not reproved).
* `sigmaR_exchange_via_increments` — the existing `sigmaR_exchange` is recovered as an instance of
  the generic increment exchange law `sigmaC_exchange_incr`; its factor `2[R_Y, R_X]` is the
  general `2[B, A]`.
* `two_child_omega`, `two_child_omega_opposite`, `two_child_omega_nonzero`,
  `two_child_omega_conj` — the mandatory two-child histories through the increment identity.
* **`cancel_example`** — the converse of the pairwise-commutation criterion fails: the
  non-monotone history `∅ → {i} → {i,j} → {i}` has `Σ_C = 0` but two nonzero pairwise increment
  commutators (which cancel), so its increments are not pairwise commuting.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## One child at a time -/

theorem diff_addSel_single {R : List (Child b)} {c : Child b} (hc : ¬ InL c R) :
    diffSel (addSel (ordSel R) c) (ordSel R) = single c :=
  funext fun l => bool_diff1 (ordSel R l) (single c l) (fun h => single_false_of_mem hc h)

theorem opSub_ord_step {R : List (Child b)} {c : Child b} (hc : ¬ InL c R) :
    opSub (respR (addSel (ordSel R) c)) (respR (ordSel R)) = respR (single c) :=
  funext fun u => funext fun w => by
    rw [opSub_respR (x := addSel (ordSel R) c) (m := ordSel R) (fun l h => ordSel_mono c R l h) u w,
      diff_addSel_single hc]

/-- **Increments of a one-child-at-a-time history**: `D_i = R_{\{c_{i+1}\}}` (latest first). -/
theorem incs_ord : (R : List (Child b)) → NodupL R →
    incs respR (ordSel R) (ordStages R) = mapL (fun c => respR (single c)) R
  | [], _ => rfl
  | c :: R, hR => by
    show opSub (respR (addSel (ordSel R) c)) (respR (ordSel R)) :: incs respR (ordSel R) (ordStages R) =
      respR (single c) :: mapL (fun c => respR (single c)) R
    rw [opSub_ord_step hR.1, incs_ord R hR.2]

theorem oldest_ord : (R : List (Child b)) → oldest (ordSel R) (ordStages R) = emptySel
  | [] => rfl
  | _ :: R => oldest_ord R

/-- **`Σ_C` of a one-child-at-a-time history through ordered child-edge responses**:
`Σ_C(R) = Σ_{0 ≤ j < i < m} [R_{c_{i+1}}, R_{c_{j+1}}]`. -/
theorem ordSigma_omega (R : List (Child b)) (hR : NodupL R) (u w : LV b) :
    sigmaC respR (ordSel R) (ordStages R) u w = omegaH (mapL (fun c => respR (single c)) R) u w := by
  rw [sigmaC_zero_initial respR _ _ (by rw [oldest_ord]; exact respR_empty emptySel (fun _ => rfl)),
    incs_ord R hR]

/-- Each child-edge term in wedge form: `[R_c, R_d] = σ_c ∧ σ_d`. -/
theorem comm_single_wedge (c d : Child b) (u w : LV b) :
    comm (respR (single c)) (respR (single d)) u w = wedge (sigR (single c)) (sigR (single d)) u w :=
  comm_respR_wedge (single d) (single c) u w

/-- Entry of a child-edge term at leaves:
`[R_c, R_d](e_a, e_e) = [c = a][d = e] − [d = a][c = e]`. -/
theorem comm_single_leaf (c d a e : Child b) :
    comm (respR (single c)) (respR (single d)) (LV.leaf a) (LV.leaf e) =
      ind (single c a) * ind (single d e) + -(ind (single d a) * ind (single c e)) := by
  rw [comm_single_wedge]
  rfl

/-- **Recovery of injectivity**: two complete strict orders of the same selection with the same
ordered child-edge second-order data `Ω` are equal (from the existing `ordSigma_injective`). -/
theorem omega_ord_injective {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hs : ∀ l, ordSel R₁ l = ordSel R₂ l)
    (hΩ : ∀ u w, omegaH (mapL (fun c => respR (single c)) R₁) u w =
      omegaH (mapL (fun c => respR (single c)) R₂) u w) : R₁ = R₂ :=
  ordSigma_injective h₁ h₂ hs (fun u w => by rw [ordSigma_omega R₁ h₁, ordSigma_omega R₂ h₂, hΩ])

/-- **Static versus historical information for complete orders**: all complete orders share the
final response `R_all`, while `Ω` separates distinct orders. -/
theorem complete_orders_static_vs_omega {R₁ R₂ : List (Child b)} (h₁ : NodupL R₁) (h₂ : NodupL R₂)
    (hc₁ : ∀ c, InL c R₁) (hc₂ : ∀ c, InL c R₂) (hne : R₁ ≠ R₂) :
    (∀ u w, respR (ordSel R₁) u w = respR (ordSel R₂) u w) ∧
      ¬ (∀ u w, omegaH (mapL (fun c => respR (single c)) R₁) u w =
        omegaH (mapL (fun c => respR (single c)) R₂) u w) := by
  have hs : ∀ l, ordSel R₁ l = ordSel R₂ l := fun l => by
    rw [ordSel_complete hc₁, ordSel_complete hc₂]
  exact ⟨fun u w => by rw [ordSel_complete hc₁, ordSel_complete hc₂],
    fun h => hne (omega_ord_injective h₁ h₂ hs h)⟩

/-! ## The exchange theorem as an instance of the increment exchange law -/

/-- **General algebraic origin of `sigmaR_exchange`**: for pairwise disjoint `A, X, Y`, the two
histories `A → A ∪ X → A ∪ X ∪ Y` and `A → A ∪ Y → A ∪ X ∪ Y` have increment lists
`[R_Y, R_X, …]` and `[R_X, R_Y, …]` (latest first, response additivity) and the same endpoints;
the generic increment exchange law then gives the factor `2[R_Y, R_X]`.  (Same statement as the
existing `sigmaR_exchange`, obtained here from `sigmaC_exchange_incr`.) -/
theorem sigmaR_exchange_via_increments {A X Y : Sel b} (hAX : ∀ i, A i = true → X i = false)
    (hAY : ∀ i, A i = true → Y i = false) (hXY : ∀ i, X i = true → Y i = false)
    (l : List (Sel b)) (u w : LV b) :
    sigmaC respR (unionSel (unionSel A X) Y) (unionSel A X :: A :: l) u w =
      sigmaC respR (unionSel (unionSel A X) Y) (unionSel A Y :: A :: l) u w +
        (comm (respR Y) (respR X) u w + comm (respR Y) (respR X) u w) := by
  have d1 : diffSel (unionSel (unionSel A X) Y) (unionSel A X) = Y :=
    funext fun i => bool_dz1 _ _ _ (hAX i) (hAY i) (hXY i)
  have d2 : diffSel (unionSel A X) A = X := funext fun i => bool_dz2 _ _ (hAX i)
  have d3 : diffSel (unionSel (unionSel A X) Y) (unionSel A Y) = X :=
    funext fun i => bool_dz3 _ _ _ (hAX i) (hAY i) (hXY i)
  have d4 : diffSel (unionSel A Y) A = Y := funext fun i => bool_dz2 _ _ (hAY i)
  have e1 : opSub (respR (unionSel (unionSel A X) Y)) (respR (unionSel A X)) = respR Y :=
    funext fun u => funext fun w => by
      rw [opSub_respR (x := unionSel (unionSel A X) Y) (m := unionSel A X)
        (fun i h => bool_sub2 (A i) (X i) (Y i) h) u w, d1]
  have e2 : opSub (respR (unionSel A X)) (respR A) = respR X :=
    funext fun u => funext fun w => by
      rw [opSub_respR (x := unionSel A X) (m := A) (fun i h => bool_sub1 _ (X i) h) u w, d2]
  have e3 : opSub (respR (unionSel (unionSel A X) Y)) (respR (unionSel A Y)) = respR X :=
    funext fun u => funext fun w => by
      rw [opSub_respR (x := unionSel (unionSel A X) Y) (m := unionSel A Y)
        (fun i h => bool_sub3 (A i) (X i) (Y i) h) u w, d3]
  have e4 : opSub (respR (unionSel A Y)) (respR A) = respR Y :=
    funext fun u => funext fun w => by
      rw [opSub_respR (x := unionSel A Y) (m := A) (fun i h => bool_sub1 _ (Y i) h) u w, d4]
  refine sigmaC_exchange_incr respR (unionSel (unionSel A X) Y) (unionSel A X :: A :: l)
    (unionSel (unionSel A X) Y) (unionSel A Y :: A :: l) rfl rfl [] (respR X) (respR Y) (incs respR A l) ?_ ?_ u w
  · show opSub _ _ :: opSub _ _ :: incs respR A l = respR Y :: respR X :: incs respR A l
    rw [e1, e2]
  · show opSub _ _ :: opSub _ _ :: incs respR A l = respR X :: respR Y :: incs respR A l
    rw [e3, e4]

/-! ## The mandatory two-child control through increments -/

/-- `Ω(H_{ij}) = [R_j, R_i]` for `H_{ij} : ∅ → {i} → {i,j}` (increments `R_i`, then `R_j`). -/
theorem two_child_omega {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    omegaH (incs respR (pairSel i j) [single i, emptySel]) u w =
      comm (respR (single j)) (respR (single i)) u w := by
  rw [← sigmaC_zero_initial respR (pairSel i j) [single i, emptySel] (respR_empty emptySel (fun _ => rfl))]
  exact (two_child_sigma [] i j u w).trans ((twoHist_last_wedge hij u w).trans
    (comm_respR_wedge _ _ u w).symm)

/-- Opposite second-order observables: `Ω(H_{ij}) = −Ω(H_{ji})`. -/
theorem two_child_omega_opposite {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    omegaH (incs respR (pairSel i j) [single i, emptySel]) u w =
      -omegaH (incs respR (pairSel j i) [single j, emptySel]) u w := by
  rw [two_child_omega hij, two_child_omega (fun e => hij e.symm), comm_antisymm]

/-- `Ω(H_{ij})(e_j, e_i) = 1`; in particular `Ω(H_{ij}) ≠ 0`. -/
theorem two_child_omega_entry {i j : Child b} (hij : i ≠ j) :
    omegaH (incs respR (pairSel i j) [single i, emptySel]) (LV.leaf j) (LV.leaf i) = 𝟙 := by
  rw [two_child_omega hij, comm_single_leaf, single_self, single_self, single_ne (fun e => hij e.symm),
    single_ne hij]
  show (𝟙 : QStar) * 𝟙 + -(𝟘 * 𝟘) = 𝟙
  rw [mul_one, zero_mul, sub_zero']

theorem two_child_omega_nonzero {i j : Child b} (hij : i ≠ j) :
    ∃ u w, omegaH (incs respR (pairSel i j) [single i, emptySel]) u w ≠ 𝟘 :=
  ⟨LV.leaf j, LV.leaf i, by rw [two_child_omega_entry hij]; exact one_ne_zero'⟩

/-- **Behaviour under the transposition** `σ = (i j)`: `Ω(H_{ji})(σu, σw) = Ω(H_{ij})(u, w)`. -/
theorem two_child_omega_conj {i j : Child b} (hij : i ≠ j) (u w : LV b) :
    omegaH (incs respR (pairSel j i) [single j, emptySel]) (lvMap (CPerm.swap i j) u)
        (lvMap (CPerm.swap i j) w) =
      omegaH (incs respR (pairSel i j) [single i, emptySel]) u w := by
  rw [two_child_omega (fun e => hij e.symm), two_child_omega hij]
  have key := commR_relabel (CPerm.swap i j) (single j) (single i) u w
  have e1 : relabelSel (CPerm.swap i j) (single j) = single i := funext fun l => single_swap' hij l
  have e2 : relabelSel (CPerm.swap i j) (single i) = single j := funext fun l => single_swap hij l
  rw [e1, e2] at key
  exact key

/-! ## The converse of the pairwise-commutation criterion fails -/

/-- **Cancellation example** (`i ≠ j`, any arity).  For the non-monotone local history
`∅ → {i} → {i,j} → {i}` (stored `single i :: [pairSel i j, single i, emptySel]`), with increments
`D₀ = R_i`, `D₁ = R_{i,j} − R_i`, `D₂ = R_i − R_{i,j}`:
* `Σ_C = 0` and `Ω = 0`;
* `[D₁, D₀] ≠ 0` and `[D₂, D₀] = −[D₁, D₀]` (two nonzero pairwise terms cancel);
* hence the increments are **not** pairwise commuting. -/
theorem cancel_example {i j : Child b} (hij : i ≠ j) :
    IsZeroOp (sigmaC respR (single i) [pairSel i j, single i, emptySel]) ∧
      IsZeroOp (omegaH (incs respR (single i) [pairSel i j, single i, emptySel])) ∧
      (∃ u w, comm (opSub (respR (pairSel i j)) (respR (single i)))
        (opSub (respR (single i)) (respR emptySel)) u w ≠ 𝟘) ∧
      (∀ u w, comm (opSub (respR (single i)) (respR (pairSel i j)))
          (opSub (respR (single i)) (respR emptySel)) u w =
        -comm (opSub (respR (pairSel i j)) (respR (single i)))
          (opSub (respR (single i)) (respR emptySel)) u w) ∧
      ¬ PairComm (incs respR (single i) [pairSel i j, single i, emptySel]) := by
  have h0 : IsZeroOp (respR (emptySel : Sel b)) := respR_empty emptySel (fun _ => rfl)
  have hS : IsZeroOp (sigmaC respR (single i) [pairSel i j, single i, emptySel]) := fun u w => by
    show comm (respR (single i)) (respR (pairSel i j)) u w + (comm (respR (pairSel i j)) (respR (single i)) u w +
      (comm (respR (single i)) (respR emptySel) u w + 𝟘)) = 𝟘
    rw [comm_antisymm (respR (pairSel i j)) (respR (single i)), comm_zero_right h0 u w, add_zero, add_zero,
      neg_add_cancel]
  have hne : ∃ u w, comm (opSub (respR (pairSel i j)) (respR (single i)))
      (opSub (respR (single i)) (respR emptySel)) u w ≠ 𝟘 := by
    obtain ⟨u, w, h⟩ := mandatory_RR_nonzero hij
    refine ⟨u, w, ?_⟩
    rw [comm_triangle, comm_zero_right h0 u w, comm_zero_right h0 u w, add_zero, neg_zero, add_zero]
    exact h
  refine ⟨hS, fun u w => ?_, hne, fun u w => ?_, fun h => ?_⟩
  · rw [← sigmaC_zero_initial respR (single i) [pairSel i j, single i, emptySel] h0]
    exact hS u w
  · rw [comm_sub_left, comm_sub_left]
    exact (neg_sub_eq _ _).symm
  · obtain ⟨u, w, hn⟩ := hne
    exact hn (h.2.1 _ (Or.inl rfl) u w)

end LocalStar
end
