import Rootless_Global.G707HaarDirectedResponseConvergence
import Phase3_0124.RecordMonotonicity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3dotSpineAnchor (z : TreeZ) (b : TreeN) : OmegaHaarAnchorIndex := ⟨.spine z, b⟩

theorem p3dot_same_root_arity (v : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) : OmegaHaarAnchorLE ⟨v,b⟩ ⟨v,d⟩ :=
  ⟨h, OmegaSelectedWordReach.origin⟩

theorem p3dot_arity_projector_absorption (o v : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (x : OmegaHaarNamedEnergyCompletion o) :
    omegaHaarCompletion_reminimize o ⟨v,b⟩ (omegaHaarCompletion_reminimize o ⟨v,d⟩ x)
      = omegaHaarCompletion_reminimize o ⟨v,b⟩ x ∧
    omegaHaarCompletion_reminimize o ⟨v,d⟩ (omegaHaarCompletion_reminimize o ⟨v,b⟩ x)
      = omegaHaarCompletion_reminimize o ⟨v,b⟩ x :=
  ⟨omegaHaarCompletion_reminimize_nested_down o _ _ (p3dot_same_root_arity v b d h) x,
   omegaHaarCompletion_reminimize_nested_up o _ _ (p3dot_same_root_arity v b d h) x⟩

theorem p3dot_spine_cofinal (a : OmegaHaarAnchorIndex) :
    ∃ (z : TreeZ) (b : TreeN), OmegaHaarAnchorLE a (p3dotSpineAnchor z b) := by
  obtain ⟨z,hz⟩ := omega_finite_common_ancestor [a.root]
  obtain ⟨w,hw⟩ := hz a.root (Or.inl rfl)
  let b := TreeN.maxN a.b (ArityEmbedding.bound w)
  let q := TreeN.succ (TreeN.succ b)
  have hb : TreeN.PathLE b q :=
    TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self b))
      (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ b)))
  have hq : TreeN.PathLE (ArityEmbedding.bound w) q :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) hb
  let W := ArityEmbedding.liftWord q w
    (fun c hc => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hq)
  refine ⟨z,b,TreeN.le_maxN_left _ _,?_⟩
  apply (omegaSelectedWordReach_iff_image TreeN.zero (.spine z) q a.root).mpr
  refine ⟨W,?_⟩
  unfold omegaSelectedWordNode
  dsimp only [W]
  rw [ArityEmbedding.wordOmega_liftWord]
  exact hw

theorem p3dot_spine_response_modulus (o : OmegaNode TreeN.zero)
    (x : OmegaHaarNamedEnergyCompletion o) (k : TreeN) :
    ∃ (z : TreeZ) (b : TreeN), ∀ d : OmegaHaarAnchorIndex,
      OmegaHaarAnchorLE (p3dotSpineAnchor z b) d →
      omegaHaarCompletion_energy o (omegaHaarCompletion_residual o d x)
        ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨a,ha⟩ := r185Directed_response_energy o x k
  obtain ⟨z,b,hb⟩ := p3dot_spine_cofinal a
  exact ⟨z,b,fun d hd => ha d (omegaHaarAnchorLE_trans _ _ _ hb hd)⟩

def p3dotOut (n : TreeN) : OmegaHaarAnchorIndex := p3dotSpineAnchor (-TreeZ.ofN n) n

private theorem p3dot_same_arity_stepN (z : TreeZ) (b n : TreeN) :
    OmegaHaarAnchorLE (p3dotSpineAnchor (z + TreeZ.ofN n) b) (p3dotSpineAnchor z b) := by
  induction n with
  | nil =>
    change OmegaHaarAnchorLE (p3dotSpineAnchor (z + TreeZ.ofN TreeN.zero) b) (p3dotSpineAnchor z b)
    rw [TreeZ.ofN_zero,add_zero]
    exact omegaHaarAnchorLE_refl _
  | cons c n ih =>
    cases c
    change OmegaHaarAnchorLE (p3dotSpineAnchor (z + TreeZ.ofN (TreeN.succ n)) b) (p3dotSpineAnchor z b)
    rw [← TreeN.add_one n,TreeZ.ofN_add,TreeZ.ofN_one,← TreeZ.add_assoc']
    exact omegaHaarAnchorLE_trans _ _ _ (p3dz_spine_step_order _ b) ih

theorem p3dot_spine_order (x y : TreeZ) (b : TreeN) (h : TreeZ.LE x y) :
    OmegaHaarAnchorLE (p3dotSpineAnchor y b) (p3dotSpineAnchor x b) := by
  have he := TreeZ.nonNeg_eq h
  have hh : x + (y + -x) = y := by
    rw [TreeZ.add_comm' y (-x),← TreeZ.add_assoc',add_neg_cancel,zero_add]
  rw [← hh,he]
  exact p3dot_same_arity_stepN x b _

theorem p3dot_out_monotone (m n : TreeN) (h : TreeN.PathLE m n) :
    OmegaHaarAnchorLE (p3dotOut m) (p3dotOut n) := by
  have hz : TreeZ.LE (-TreeZ.ofN n) (-TreeZ.ofN m) := by
    unfold TreeZ.LE
    rw [neg_neg,TreeZ.add_comm']
    exact TreeZ.ofN_le_ofN h
  exact omegaHaarAnchorLE_trans _ (p3dotSpineAnchor (-TreeZ.ofN n) m) _
    (p3dot_spine_order _ _ m hz) (p3dot_same_root_arity _ m n h)

theorem p3dot_out_cofinal (a : OmegaHaarAnchorIndex) :
    ∃ n, ∀ m, TreeN.PathLE n m → OmegaHaarAnchorLE a (p3dotOut m) := by
  obtain ⟨z,b,hb⟩ := p3dot_spine_cofinal a
  let n := TreeN.maxN b z.neg
  have hn : TreeZ.LE (-TreeZ.ofN z.neg) z := by
    unfold TreeZ.LE
    rw [neg_neg]
    have he : z + TreeZ.ofN z.neg = TreeZ.ofN z.pos := by
      calc
        _ = TreeZ.mkZ z.pos z.neg + TreeZ.ofN z.neg :=
          congrArg (fun x => x + TreeZ.ofN z.neg) (TreeZ.mkZ_self z).symm
        _ = _ := by
          rw [TreeZ.mkZ_eq_sub,TreeZ.add_assoc',neg_add_cancel,add_zero]
    rw [he]
    exact TreeZ.nonNeg_ofN _
  have hz : TreeZ.LE (-TreeZ.ofN n) z := by
    apply TreeZ.le_trans _ hn
    unfold TreeZ.LE
    rw [neg_neg,TreeZ.add_comm']
    exact TreeZ.ofN_le_ofN (TreeN.le_maxN_right _ _)
  have hc : OmegaHaarAnchorLE a (p3dotOut n) :=
    omegaHaarAnchorLE_trans _ _ _ hb (omegaHaarAnchorLE_trans _
      (p3dotSpineAnchor (-TreeZ.ofN n) b) _ (p3dot_spine_order _ _ b hz)
      (p3dot_same_root_arity _ b n (TreeN.le_maxN_left _ _)))
  exact ⟨n,fun m hm => omegaHaarAnchorLE_trans _ _ _ hc (p3dot_out_monotone n m hm)⟩

theorem p3dot_out_energy_modulus (o : OmegaNode TreeN.zero)
    (x : OmegaHaarNamedEnergyCompletion o) (k : TreeN) :
    ∃ n, ∀ m, TreeN.PathLE n m →
      omegaHaarCompletion_energy o (omegaHaarCompletion_residual o (p3dotOut m) x)
        ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨a,ha⟩ := r185Directed_response_energy o x k
  obtain ⟨n,hn⟩ := p3dot_out_cofinal a
  exact ⟨n,fun m hm => ha _ (hn m hm)⟩


end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_same_root_arity
#print axioms LocalStar.Rootless.p3dot_arity_projector_absorption
#print axioms LocalStar.Rootless.p3dot_spine_cofinal
#print axioms LocalStar.Rootless.p3dot_spine_response_modulus
#print axioms LocalStar.Rootless.p3dot_spine_order
#print axioms LocalStar.Rootless.p3dot_out_monotone
#print axioms LocalStar.Rootless.p3dot_out_cofinal
#print axioms LocalStar.Rootless.p3dot_out_energy_modulus
