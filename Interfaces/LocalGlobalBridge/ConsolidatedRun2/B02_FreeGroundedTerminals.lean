import LocalStar.FreeTrace
import LocalStar.GroundedLimit

open CSR CRing TField TOField ListOps

namespace LocalStar.Run2B02

theorem free_constant_energy_zero {b : TreeN} (B : Ground.Terminals b) :
    Ground.QB B (FTree.freeResp B) (fun _ => 𝟙) = 𝟘 := by
  have hB := FTree.hull_bnonempty B
  have hmem : ∀ y, InL y B.list ↔ InL y (FTree.hull B).verts ∧ B.memB y = true := by
    intro y
    exact ⟨fun h => ⟨FTree.hull_contains B h, Ground.Terminals.memB_true h⟩,
      fun h => FTree.terminal_mem_list h.2⟩
  have hconst := (FTree.dtn_kernel (FTree.hull B) hB (fun _ => (𝟙 : QStar))).mpr
    (fun _ _ _ _ _ _ => rfl)
  unfold Ground.QB
  apply sumL_eq_zero
  intro x hx
  change 𝟙 * sumL B.list (fun y => FTree.dtnMat (FTree.hull B) B.memB x y * 𝟙) = 𝟘
  rw [one_mul, ← FTree.dtn_terminal_carrier (FTree.hull B) hB B.nodup hmem (fun _ => 𝟙) x]
  exact hconst x (FTree.hull_contains B hx) (Ground.Terminals.memB_true hx)

theorem free_grounded_constant_energy_gap {b : TreeN} (hb : TreeN.PathLT TreeN.one b)
    (B : Ground.Terminals b) :
    Ground.QB B (FTree.freeResp B) (fun _ => 𝟙) <
      Ground.QB B (Ground.Klim B) (fun _ => 𝟙) := by
  obtain ⟨x, hx⟩ := B.nonempty
  rw [free_constant_energy_zero B]
  exact Ground.Klim_pos_def hb B (f := fun _ => 𝟙) hx (one_ne_zero' (K := QStar))

theorem free_grounded_differ_on_terminals {b : TreeN} (hb : TreeN.PathLT TreeN.one b)
    (B : Ground.Terminals b) :
    ¬ ∀ x y, InL x B.list → InL y B.list → FTree.freeResp B x y = Ground.Klim B x y := by
  intro heq
  have hforms : Ground.QB B (FTree.freeResp B) (fun _ => 𝟙) =
      Ground.QB B (Ground.Klim B) (fun _ => 𝟙) := by
    unfold Ground.QB
    apply sumL_congr
    intro x hx
    rw [one_mul, one_mul]
    apply sumL_congr
    intro y hy
    rw [heq x y hx hy]
  have hlt := free_grounded_constant_energy_gap hb B
  rw [hforms] at hlt
  exact TOField.lt_irrefl _ hlt

#print axioms free_constant_energy_zero
#print axioms free_grounded_constant_energy_gap
#print axioms free_grounded_differ_on_terminals

end LocalStar.Run2B02
