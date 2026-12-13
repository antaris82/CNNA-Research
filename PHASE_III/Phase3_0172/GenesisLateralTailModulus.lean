import Phase3_0172.GenesisLateralNormObstruction
import Phase3_0053.FiniteDensity

open CSR CRing TreeR TOField ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "L" => p3dsLayerSum
local notation "En" => omegaHaarCompletion_energy
local notation "q" => r248Arity
local notation "w" => p3jdSpineWord

def ffTailEdgeDepth : List E → TreeN
  | [] => o
  | e::F => TreeN.maxN (ffSideDepth e.1) (ffTailEdgeDepth F)

theorem ff_tail_edge_depth_bound (F : List E) (e : E) (he : InL e F) :
    TreeN.PathLE (ffSideDepth e.1) (ffTailEdgeDepth F) := by
  induction F with
  | nil => exact he.elim
  | cons f F ih =>
    rcases he with h | h
    · subst e
      exact TreeN.le_maxN_left _ _
    · exact TreeN.le_trans (ih h) (TreeN.le_maxN_right _ _)

private theorem ff_tail_word_append_depth {α : Type} (u v : Word α) :
    Word.depth (u ++ v) = Word.depth u + Word.depth v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change s (Word.depth (u ++ v)) = s (Word.depth u + Word.depth v)
    rw [ih]

theorem ff_tail_sector_edges_deep (r : OmegaHaarAnchorIndex) (e : E) (k n : TreeN)
    (hk : TreeN.PathLT k (ffSideDepth r.root))
    (he : InL e (omegaSectorEdgeCut o r.root (q r.b) n)) :
    TreeN.PathLT k (ffSideDepth e.1) := by
  obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image o _ _ _).mp (r251_edge_source_reach r e n he)
  change omegaDescend o r.root (ArityEmbedding.wordOmega v) = e.1 at hv
  obtain ⟨a,b⟩ := r
  cases a with
  | spine z => exact False.elim (TreeN.not_lt_zero k hk)
  | side z c hc u =>
    change omegaDescend o (OmegaNode.side z c hc u) (ArityEmbedding.wordOmega v) = e.1 at hv
    rw [p3sel_side_descend_base] at hv
    rw [← hv]
    change TreeN.PathLT k (Word.depth (ArityEmbedding.wordOmega v ++ u))
    rw [ff_tail_word_append_depth,TreeN.add_comm]
    exact TreeN.lt_of_lt_of_le hk (TreeN.le_add _ _)

theorem ff_tail_layer_packet_zero (p : N) (F : List E) (R : List OmegaHaarAnchorIndex)
    (hR : ∀ a, InL a R → TreeN.PathLT (ffTailEdgeDepth F) (ffSideDepth a.root)) (x : H p) :
    L p R (r164EdgeProjection p F x) = Z p := by
  unfold r164EdgeProjection
  apply p3dt_layer_edge_packet_zero
  intro e he
  apply p3ds_layer_edge_zero
  intro a ha n h
  exact TreeN.not_lt_of_le (ff_tail_edge_depth_bound F e he) (ff_tail_sector_edges_deep a e _ n (hR a ha) h)

theorem ff_tail_layer_projection_bound (p : N) (F : List E) (R : List OmegaHaarAnchorIndex)
    (hD : p3dsLayerDisjoint R)
    (hR : ∀ a, InL a R → TreeN.PathLT (ffTailEdgeDepth F) (ffSideDepth a.root)) (x : H p) :
    En p (L p R x) ≤ r73HaarSqDist p x (r164EdgeProjection p F x) := by
  have hh := p3ds_layer_dist_contract p R hD x (r164EdgeProjection p F x)
  rw [ff_tail_layer_packet_zero p F R hR x] at hh
  change En p (D p (L p R x) (Z p)) ≤ _ at hh
  rw [p3gp_difference_zero_right] at hh
  exact hh

theorem ff_tail_uniform_layer (p : N) (x : H p) (k : TreeN) :
    ∃ m : TreeN, ∀ R : List OmegaHaarAnchorIndex, p3dsLayerDisjoint R →
      (∀ a, InL a R → TreeN.PathLT m (ffSideDepth a.root)) →
      En p (L p R x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨F,_,_,hF⟩ := p3bc_finite_density p x k
  exact ⟨ffTailEdgeDepth F,fun R hD hR => TreeR.le_trans (ff_tail_layer_projection_bound p F R hD hR x) hF⟩

def ffTailNamedModulus (p : N) (x : OmegaHaarNamedEnergyCauchy p) (k : TreeN) : TreeN :=
  ffTailEdgeDepth ((omegaHaarNamedEnergyLimit_truncation p x).cuts k)

theorem ff_tail_named_layer (p : N) (x : OmegaHaarNamedEnergyCauchy p) (k : TreeN)
    (R : List OmegaHaarAnchorIndex) (hD : p3dsLayerDisjoint R)
    (hR : ∀ a, InL a R → TreeN.PathLT (ffTailNamedModulus p x k) (ffSideDepth a.root)) :
    En p (L p R (omegaHaarNamedEnergy_class p x)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let F := (omegaHaarNamedEnergyLimit_truncation p x).cuts k
  have h := ff_tail_layer_projection_bound p F R hD hR (omegaHaarNamedEnergy_class p x)
  have he := p3bc_named_density p x k
  have hprec : TreeN.PathLE k (s (k+k)) := TreeN.le_trans (TreeN.le_add k k) (TreeN.le_succ _)
  exact TreeR.le_trans h (TreeR.le_trans he (TreeR.ofQ_le_ofQ (eps_le_eps hprec)))

theorem ff_tail_uniform_sector (p : N) (x : H p) (k : TreeN) :
    ∃ m : TreeN, ∀ a : OmegaHaarAnchorIndex, TreeN.PathLT m (ffSideDepth a.root) →
      En p (P p a x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨m,hm⟩ := ff_tail_uniform_layer p x k
  refine ⟨m,fun a ha => ?_⟩
  have h := hm [a] ⟨fun _ h => h.elim,True.intro⟩ (fun b hb => by
    rcases hb with hh | hh
    · rw [hh]; exact ha
    · exact hh.elim)
  change En p (omegaHaarCompletion_add p (P p a x) (Z p)) ≤ _ at h
  rw [omegaHaarCompletion_add_zero] at h
  exact h

def ffTailArm (v : N) (b : TreeN) (c : Child (q b)) (j : TreeN) : OmegaHaarAnchorIndex :=
  r249Deep v b b (ffBufferWord b c j).tail

private theorem ff_tail_primitive_emb_depth (b : TreeN) (t : R248Word b) :
    Word.depth (ArityEmbedding.wordOmega t) = Word.depth t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    change s (Word.depth (ArityEmbedding.wordOmega t)) = s (Word.depth t)
    rw [ih]

theorem ff_tail_arm_depth (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (b : TreeN) (c : Child (q b)) (j : TreeN) :
    ffSideDepth (ffTailArm (OmegaNode.side z h hn a) b c j).root = s j + Word.depth a := by
  change ffSideDepth (omegaDescend o (OmegaNode.side z h hn a)
    (ArityEmbedding.wordOmega (ffBufferWord b c j).tail)) = _
  rw [p3sel_side_descend_base]
  change Word.depth (ArityEmbedding.wordOmega (ffBufferWord b c j).tail ++ a) = _
  rw [ff_tail_word_append_depth,ff_tail_primitive_emb_depth]
  change Word.depth (appL (w b j) [c]) + Word.depth a = _
  rw [LocalStar.WordAlg.depth_appL,p3jd_word_depth]
  change (j+TreeN.one)+Word.depth a = _
  rw [TreeN.add_one]

private theorem ff_tail_child_to_arm (v : N) (b : TreeN) (c : Child (q b)) (j : TreeN) :
    omegaDescend o (omegaStep o v c.idx) (ArityEmbedding.wordOmega (w b j)) =
      (ffTailArm v b c j).root := by
  change omegaDescend o (omegaDescend o v [c.idx]) (ArityEmbedding.wordOmega (w b j)) =
    omegaDescend o v (ArityEmbedding.wordOmega (appL (w b j) [c]))
  rw [omega_descend_comp,r248_wordOmega_append]
  congr 1
  generalize ArityEmbedding.wordOmega (w b j) = t
  change t ++ [c.idx] = appL t [c.idx]
  induction t with
  | nil => rfl
  | cons x t ih =>
    change x :: (t ++ [c.idx]) = x :: appL t [c.idx]
    rw [ih]

private theorem ff_tail_arm_subcone (v : N) (b : TreeN) (c : Child (q b)) (j : TreeN)
    (x : N) (hx : OmegaInCone o (ffTailArm v b c j).root x) :
    OmegaInCone o (omegaStep o v c.idx) x := by
  obtain ⟨t,ht⟩ := hx
  refine ⟨t ++ ArityEmbedding.wordOmega (w b j),?_⟩
  rw [← omega_descend_comp,ff_tail_child_to_arm]
  exact ht

theorem ff_tail_arms_disjoint (v : N) (b f : TreeN) (c : Child (q b)) (d : Child (q f))
    (hc : c.idx ≠ d.idx) (j l : TreeN) :
    R251EdgeDisjoint (ffTailArm v b c j) (ffTailArm v f d l) := by
  apply r188SeparatedCones_disjoint
  intro x hx
  exact omega_distinct_child_cones o v c.idx d.idx hc x
    ⟨ff_tail_arm_subcone v b c j x hx.1,ff_tail_arm_subcone v f d l x hx.2⟩

private theorem ff_tail_arms_list_disjoint (v : N) (b f : TreeN) (c : Child (q b)) (d : Child (q f))
    (hc : c.idx ≠ d.idx) (j l : TreeN) :
    p3dsLayerDisjoint [ffTailArm v b c j,ffTailArm v f d l] := by
  refine ⟨fun r hr => ?_,⟨fun _ h => h.elim,True.intro⟩⟩
  rcases hr with h | h
  · rw [h]; exact ff_tail_arms_disjoint v b f c d hc j l
  · exact h.elim

theorem ff_tail_named_two_arms (p : N) (x : OmegaHaarNamedEnergyCauchy p) (k : TreeN)
    (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (b f : TreeN) (c : Child (q b)) (d : Child (q f)) (hc : c.idx ≠ d.idx) (j l : TreeN)
    (hj : TreeN.PathLE (ffTailNamedModulus p x k) j)
    (hl : TreeN.PathLE (ffTailNamedModulus p x k) l) :
    let v := OmegaNode.side z h hn a
    En p (L p [ffTailArm v b c j,ffTailArm v f d l] (omegaHaarNamedEnergy_class p x)) ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  let v : N := OmegaNode.side z h hn a
  apply ff_tail_named_layer p x k _ (ff_tail_arms_list_disjoint v b f c d hc j l)
  intro r hr
  rcases hr with he | he
  · rw [he,ff_tail_arm_depth]
    exact TreeN.lt_of_le_of_lt hj
      (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) (TreeN.le_add _ _))
  · rcases he with he | he
    · rw [he,ff_tail_arm_depth]
      exact TreeN.lt_of_le_of_lt hl
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self l) (TreeN.le_add _ _))
    · exact he.elim

theorem ff_tail_two_arms_strong_zero (p : N) (x : H p) (z : TreeZ) (h : TreeN)
    (hn : h ≠ o) (a : Word TreeN) (b f : TreeN) (c : Child (q b)) (d : Child (q f)) (hc : c.idx ≠ d.idx) :
    let v := OmegaNode.side z h hn a
    OmegaHaarCompletionConverges p (fun j => L p [ffTailArm v b c j,ffTailArm v f d j] x) (Z p) := by
  let v : N := OmegaNode.side z h hn a
  apply (r73_haarConverges_iff_sqDist p (fun j => L p [ffTailArm v b c j,ffTailArm v f d j] x) (Z p)).2
  intro k
  obtain ⟨m,hm⟩ := ff_tail_uniform_layer p x k
  refine ⟨m,fun j hj => ?_⟩
  rw [p3g_sqdist_symm]
  change En p (D p (L p [ffTailArm v b c j,ffTailArm v f d j] x) (Z p)) ≤ _
  rw [p3gp_difference_zero_right]
  apply hm _ (ff_tail_arms_list_disjoint v b f c d hc j j)
  intro r hr
  have hd : TreeN.PathLT m (s j + Word.depth a) :=
    TreeN.lt_of_le_of_lt hj (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) (TreeN.le_add _ _))
  rcases hr with he | he
  · rw [he,ff_tail_arm_depth]; exact hd
  · rcases he with he | he
    · rw [he,ff_tail_arm_depth]; exact hd
    · exact he.elim

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_tail_edge_depth_bound
#print axioms LocalStar.Rootless.ff_tail_sector_edges_deep
#print axioms LocalStar.Rootless.ff_tail_layer_packet_zero
#print axioms LocalStar.Rootless.ff_tail_layer_projection_bound
#print axioms LocalStar.Rootless.ff_tail_uniform_layer
#print axioms LocalStar.Rootless.ff_tail_named_layer
#print axioms LocalStar.Rootless.ff_tail_uniform_sector
#print axioms LocalStar.Rootless.ff_tail_arm_depth
#print axioms LocalStar.Rootless.ff_tail_arms_disjoint
#print axioms LocalStar.Rootless.ff_tail_named_two_arms
#print axioms LocalStar.Rootless.ff_tail_two_arms_strong_zero
