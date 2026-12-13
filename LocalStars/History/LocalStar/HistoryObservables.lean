module

public import LocalStar.ZornPrerequisites
public import LocalStar.HistoryPrerequisites
public import LocalStar.FiberPairing

@[expose] public section

/-!
# Task 17 — Part VI (items 21–24). Reconstruction power of the established historical
observables on the 24 complete four-child orders

Domain: `Complete R :⇔ R` is one of the 24 complete orders of the four children (`orders4`,
Task 13/14).  The ordering parameter is additional ordered data over the fixed tree; it is not
time and it is not a word address.

**Observables compared** (all already defined): final response `ordResp`, final network
`finalNet v`, orientation `histVol`, oriented product `prodH`, last commutator
`lastC v R := (ordHist v R).lastComm`, and `Ω = ordOmega`.

* `Ω` alone is injective on the domain (`omega_injOn`, from Task 16 `omega_alone_complete`).
* **Restricted minimality.**  Let `weakObs v R` be the tuple of the five other observables.  All
  five agree on the two distinct complete orders `ordId`, `ordAlt` (`weak_observables_agree`).
  Hence **every** observable that factors through `weakObs v` fails to be injective on the domain
  (`weak_family_not_injOn`), while every observable that contains `Ω` as a component is injective
  (`omega_family_injOn`).  Within the class of observables built from the established ones, the
  injective ones are exactly those from which `Ω`-distinctions are not removed; no claim is made
  about arbitrary functions on the 24-element set.
* **Refinement (item 34).**  The final response adds nothing to `Ω` (identical fibers,
  `resp_adds_nothing`); orientation also adds nothing to `Ω` (`orientation_adds_nothing`), but
  `Ω` strictly refines orientation (`omega_strictly_refines_orientation`).
* **Numeric data (item 24).**  Every numeric datum computed from the final response — e.g. any
  canonical numeric representation of the final static carrier's operator — is constant on the
  domain (`final_numeric_const`), so it cannot distinguish any two complete histories.
-/

open CSR CRing TField TOField FinSum ChildModule ListOps

namespace LocalStar
namespace HistObs

open Info HistInfo HistPre ZornInfo ZornPre Zorn

/-- The last commutator of the order history centred at `v`. -/
def lastC (v : Word (Child four)) (R : List (Child four)) : Op four := (ordHist v R).lastComm

/-- The tuple of the established observables other than `Ω`. -/
def weakObs (v : Word (Child four)) (R : List (Child four)) :=
  (ordResp R, finalNet v R, histVol R, prodH R, lastC v R)

/-- `Ω` alone separates the 24 complete orders. -/
theorem omega_injOn : InjOn Complete (ordOmega (b := four)) := fun _ _ h h' e =>
  omega_alone_complete h h' e

/-- **The five weaker observables agree on two distinct complete orders.** -/
theorem weak_observables_agree (v : Word (Child four)) :
    weakObs v ordId = weakObs v ordAlt ∧ ordId ≠ ordAlt := by
  obtain ⟨⟨hc, hf⟩, hv, hl, hne⟩ := endpoint_orientation_last_insufficient v
  have e1 : ordResp ordId = ordResp ordAlt := ordResp_complete_const ordId_mem ordAlt_mem
  have e2 : finalNet v ordId = finalNet v ordAlt := by
    unfold finalNet
    rw [hc, hf]
  have e3 : prodH ordId = prodH ordAlt := product_from_orientation ordId_mem ordAlt_mem hv
  have e4 : lastC v ordId = lastC v ordAlt := funext fun u => funext fun w => hl u w
  refine ⟨?_, hne⟩
  show (ordResp ordId, finalNet v ordId, histVol ordId, prodH ordId, lastC v ordId) =
    (ordResp ordAlt, finalNet v ordAlt, histVol ordAlt, prodH ordAlt, lastC v ordAlt)
  rw [e1, e2, hv, e3, e4]

/-- **Every observable factoring through the weaker observables fails** on the domain. -/
theorem weak_family_not_injOn {Z : Type} (v : Word (Child four)) (G : _ → Z) :
    ¬ InjOn Complete (fun R => G (weakObs v R)) := fun h =>
  (weak_observables_agree v).2 (h _ _ ordId_mem ordAlt_mem (by
    show G (weakObs v ordId) = G (weakObs v ordAlt)
    rw [(weak_observables_agree v).1]))

/-- Every observable containing `Ω` as a component is injective on the domain. -/
theorem omega_family_injOn {Z : Type} (G : List (Child four) → Z) :
    InjOn Complete (pairMap ordOmega G) := fun R R' h h' e =>
  omega_injOn R R' h h' (congrArg Prod.fst e)

/-- The final response adds nothing to `Ω` on the domain. -/
theorem resp_adds_nothing : SameFibersOn Complete (pairMap ordOmega ordResp) ordOmega :=
  (pair_same_on_iff Complete ordOmega ordResp).mpr fun _ _ h h' _ => ordResp_complete_const h h'

/-- Orientation adds nothing to `Ω` on the domain. -/
theorem orientation_adds_nothing : SameFibersOn Complete (pairMap ordOmega histVol) ordOmega :=
  (pair_same_on_iff Complete ordOmega histVol).mpr fun R R' h h' e => by
    rw [omega_injOn R R' h h' e]

/-- `Ω` strictly refines orientation: an explicit pair with equal orientation and different `Ω`. -/
theorem omega_strictly_refines_orientation :
    Complete ordId ∧ Complete ordAlt ∧ histVol ordId = histVol ordAlt ∧
      ordOmega ordId ≠ ordOmega ordAlt := by
  refine ⟨ordId_mem, ordAlt_mem, congrArg (fun x => x.2.2.1) (weak_observables_agree Word.root).1,
    fun e => ?_⟩
  exact (weak_observables_agree Word.root).2 (omega_injOn _ _ ordId_mem ordAlt_mem e)

/-- **Numeric data of the final carrier are constant** on the 24 complete orders. -/
theorem final_numeric_const {W : Type} (N : Op four → W) {R R' : List (Child four)}
    (h : Complete R) (h' : Complete R') : N (ordResp R) = N (ordResp R') := by
  rw [ordResp_complete_const h h']

end HistObs
end LocalStar
end
