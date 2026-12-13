import LocalStar.FreeTrace
import TreeFoundation.ArityEmbeddings

open ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN}

def liftTerminalsSucc (B : Ground.Terminals b) : Ground.Terminals (TreeN.succ b) :=
  { list := mapL ArityEmbedding.wordSucc B.list
    nodup := nodup_mapL_inj ArityEmbedding.wordSucc
      (fun _ _ h => ArityEmbedding.wordSucc_injective h) B.list B.nodup
    nonempty := by
      obtain ⟨u, hu⟩ := B.nonempty
      exact ⟨ArityEmbedding.wordSucc u, inL_mapL ArityEmbedding.wordSucc hu⟩ }

theorem liftTerminalsSucc_mem_iff (B : Ground.Terminals b) (u : Word (Child b)) :
    InL (ArityEmbedding.wordSucc u) (liftTerminalsSucc B).list ↔ InL u B.list := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := inL_mapL_inv h
    have huv : u = v := ArityEmbedding.wordSucc_injective e
    rw [huv]
    exact hv
  · intro h
    exact inL_mapL ArityEmbedding.wordSucc h

theorem liftTerminalsSucc_memB_iff (B : Ground.Terminals b) (u : Word (Child b)) :
    (liftTerminalsSucc B).memB (ArityEmbedding.wordSucc u) = true ↔
      B.memB u = true := by
  constructor
  · intro h
    exact LocalStar.memB_true
      ((liftTerminalsSucc_mem_iff B u).mp ((LocalStar.memB_iff _ _).mp h))
  · intro h
    exact LocalStar.memB_true
      ((liftTerminalsSucc_mem_iff B u).mpr ((LocalStar.memB_iff _ _).mp h))

theorem liftTerminalsSucc_no_new (B : Ground.Terminals b)
    {z : Word (Child (TreeN.succ b))}
    (hz : (liftTerminalsSucc B).memB z = true) :
    ∃ u : Word (Child b), B.memB u = true ∧ ArityEmbedding.wordSucc u = z := by
  obtain ⟨u, hu, e⟩ := inL_mapL_inv ((LocalStar.memB_iff _ _).mp hz)
  exact ⟨u, LocalStar.memB_true hu, e.symm⟩

theorem liftTerminalsSucc_off_image (B : Ground.Terminals b)
    (z : Word (Child (TreeN.succ b)))
    (hn : ∀ u : Word (Child b), ArityEmbedding.wordSucc u ≠ z) :
    (liftTerminalsSucc B).memB z = false := by
  apply LocalStar.memB_false
  intro hz
  obtain ⟨u, _, e⟩ := inL_mapL_inv hz
  exact hn u e.symm

theorem liftTerminalsSucc_supported (T : FTree b) (B : Ground.Terminals b)
    (hB : ∀ u, InL u B.list → InL u T.verts)
    (z : Word (Child (TreeN.succ b)))
    (hz : InL z (liftTerminalsSucc B).list) :
    InL z (mapL ArityEmbedding.wordSucc T.verts) := by
  obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
  rw [e]
  exact inL_mapL ArityEmbedding.wordSucc (hB u hu)

theorem liftTerminalsSucc_bnonempty_on_mapped (T : FTree b) (B : Ground.Terminals b)
    (hB : FTree.BNonempty T B.memB) :
    ∃ z : Word (Child (TreeN.succ b)),
      InL z (mapL ArityEmbedding.wordSucc T.verts) ∧
      (liftTerminalsSucc B).memB z = true := by
  obtain ⟨u, hu, hterm⟩ := hB
  exact ⟨ArityEmbedding.wordSucc u, inL_mapL ArityEmbedding.wordSucc hu,
    (liftTerminalsSucc_memB_iff B u).mpr hterm⟩

theorem liftTerminalsSucc_admissible (B : Ground.Terminals b) (N : TreeN)
    (hN : Ground.Admissible B N) :
    Ground.Admissible (liftTerminalsSucc B) N := by
  intro z hz
  obtain ⟨u, hu, e⟩ := inL_mapL_inv hz
  rw [e]
  have hd : Word.depth (ArityEmbedding.wordSucc u) = Word.depth u :=
    ArityEmbedding.depth_mapWord ArityEmbedding.letterSucc u
  rw [hd]
  exact hN u hu

theorem liftTerminalsSucc_admissible_iff (B : Ground.Terminals b) (N : TreeN) :
    Ground.Admissible (liftTerminalsSucc B) N ↔ Ground.Admissible B N := by
  constructor
  · intro hN u hu
    have hmap : InL (ArityEmbedding.wordSucc u) (liftTerminalsSucc B).list :=
      (liftTerminalsSucc_mem_iff B u).mpr hu
    have h := hN (ArityEmbedding.wordSucc u) hmap
    have hd : Word.depth (ArityEmbedding.wordSucc u) = Word.depth u :=
      ArityEmbedding.depth_mapWord ArityEmbedding.letterSucc u
    rw [hd] at h
    exact h
  · exact liftTerminalsSucc_admissible B N

end Rootless
end LocalStar

