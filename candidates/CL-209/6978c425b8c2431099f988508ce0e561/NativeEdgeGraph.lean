import NativeMixQuadrants

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeEdgeGraph
local notation "N" => OmegaNode TreeN.zero
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "o" => TreeN.zero

inductive Reach : Edge → Edge → Prop where
    | row (v : N) (i j : TreeN) : Reach (v,i) (v,j)
    | child (v : N) (j i : TreeN) : Reach (v,j) (omegaStep o v j,i)
    | refl (a : Edge) : Reach a a
    | symm {a b : Edge} : Reach a b → Reach b a
    | trans {a b c : Edge} : Reach a b → Reach b c → Reach a c

theorem descend (v : N) (w : Word TreeN) (i j : TreeN) :
    Reach (v,i) (omegaDescend o v w,j) := by
    induction w generalizing j with
    | nil => exact .row v i j
    | cons c w ih =>
      change Reach (v,i) (omegaStep o (omegaDescend o v w) c,j)
      exact .trans (ih c) (.child _ _ _)

theorem connected (a b : Edge) : Reach a b := by
    rcases a with ⟨v,i⟩
    rcases b with ⟨w,j⟩
    obtain ⟨z,hz⟩ := omega_finite_common_ancestor [v,w]
    obtain ⟨p,hp⟩ := hz v (Or.inl rfl)
    obtain ⟨q,hq⟩ := hz w (Or.inr (Or.inl rfl))
    have ha := descend (OmegaNode.spine z) p o i
    have hb := descend (OmegaNode.spine z) q o j
    rw [hp] at ha
    rw [hq] at hb
    exact .trans (.symm ha) hb

end LocalStar.Rootless.NativeEdgeGraph
