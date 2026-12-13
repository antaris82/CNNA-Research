import Phase3_0122.SideLayerModulus

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (c b : TreeN) (hc : c ≠ TreeN.zero)

def p3iwSideAnchor (z : TreeZ) : OmegaHaarAnchorIndex := ⟨.side z c hc [], b⟩

def p3iwSidePair (n : TreeN) : List OmegaHaarAnchorIndex :=
  [p3iwSideAnchor c b hc (TreeZ.ofN (TreeN.succ n)),
    p3iwSideAnchor c b hc (-TreeZ.ofN (TreeN.succ n))]

def p3iwSideCuts : TreeN → List OmegaHaarAnchorIndex
  | [] => [p3iwSideAnchor c b hc (TreeZ.ofN TreeN.zero)]
  | _::n => appL (p3iwSideCuts n) (p3iwSidePair c b hc n)

theorem p3iw_side_disjoint (z t : TreeZ) (h : z ≠ t) :
    R251EdgeDisjoint (p3iwSideAnchor c b hc z) (p3iwSideAnchor c b hc t) := by
  intro e
  by_cases he : omegaBase e.1 = z
  · exact Or.inr (fun n => p3dt_side_edge_omitted _ t c hc [] rfl e (by rw [he]; exact h) n)
  · exact Or.inl (fun n => p3dt_side_edge_omitted _ z c hc [] rfl e he n)

theorem p3iw_side_pair_disjoint (n : TreeN) : p3dsLayerDisjoint (p3iwSidePair c b hc n) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases hj with hj | hj
    · subst j
      apply p3iw_side_disjoint
      intro h
      have hh := congrArg TreeZ.pos h
      exact TreeN.ne_zero_of_pos (TreeN.zero_lt_succ n) hh
    · exact hj.elim
  · exact ⟨fun _ h => h.elim, True.intro⟩

private theorem sidePairRadius (n : TreeN) (a : OmegaHaarAnchorIndex)
    (h : InL a (p3iwSidePair c b hc n)) :
    (∃ z, a.root = .side z c hc []) ∧ TreeZ.absN (omegaBase a.root) = TreeN.succ n := by
  rcases h with h | h
  · subst a
    exact ⟨⟨_,rfl⟩, TreeZ.absN_ofN _⟩
  · rcases h with h | h
    · subst a
      refine ⟨⟨_,rfl⟩, ?_⟩
      change TreeZ.absN (-TreeZ.ofN (TreeN.succ n)) = _
      rw [TreeZ.absN_neg, TreeZ.absN_ofN]
    · exact h.elim

private theorem inAppSplit {a : OmegaHaarAnchorIndex} {u v : List OmegaHaarAnchorIndex}
    (h : InL a (appL u v)) : InL a u ∨ InL a v := by
  induction u with
  | nil => exact Or.inr h
  | cons j u ih =>
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (ih h).elim (fun k => Or.inl (Or.inr k)) Or.inr

private theorem disjointAppend (u v : List OmegaHaarAnchorIndex)
    (hu : p3dsLayerDisjoint u) (hv : p3dsLayerDisjoint v)
    (h : ∀ a d, InL a u → InL d v → R251EdgeDisjoint a d) :
    p3dsLayerDisjoint (appL u v) := by
  induction u with
  | nil => exact hv
  | cons j u ih =>
    refine ⟨?_, ih hu.2 (fun a d ha hd => h a d (Or.inr ha) hd)⟩
    intro d hd
    exact (inAppSplit hd).elim (hu.1 d) (h j d (Or.inl rfl))

private theorem sideTail (n k : TreeN) : ∃ v,
    p3iwSideCuts c b hc (n + k) = appL (p3iwSideCuts c b hc n) v ∧
    p3dsLayerDisjoint v ∧ ∀ a, InL a v →
      (∃ z, a.root = .side z c hc []) ∧
      TreeN.PathLT n (TreeZ.absN (omegaBase a.root)) ∧
      TreeN.PathLE (TreeZ.absN (omegaBase a.root)) (n + k) := by
  induction k with
  | nil =>
    refine ⟨[], ?_, True.intro, fun _ h => h.elim⟩
    change p3iwSideCuts c b hc (n + TreeN.zero) = appL (p3iwSideCuts c b hc n) []
    rw [TreeN.add_zero, appL_nil]
  | cons d k ih =>
    rw [UnaryPath.cons_eq_extend, TreeN.add_succ]
    obtain ⟨v, he, hv, hb⟩ := ih
    refine ⟨appL v (p3iwSidePair c b hc (n+k)), ?_, ?_, ?_⟩
    · change appL (p3iwSideCuts c b hc (n+k)) _ = _
      rw [he, appL_assoc]
    · apply disjointAppend v _ hv (p3iw_side_pair_disjoint c b hc _)
      intro a t ha ht
      obtain ⟨⟨za, hra⟩, _, hba⟩ := hb a ha
      obtain ⟨⟨zt, hrt⟩, hbt⟩ := sidePairRadius c b hc _ t ht
      have hne : za ≠ zt := by
        intro h
        have hbase : omegaBase a.root = omegaBase t.root := by
          rw [hra, hrt, h]
        rw [hbase, hbt] at hba
        exact TreeN.not_lt_of_le hba (TreeN.lt_succ_self _)
      have ea : a = p3iwSideAnchor c a.b hc za := by
        cases a
        cases hra
        rfl
      have et : t = p3iwSideAnchor c t.b hc zt := by
        cases t
        cases hrt
        rfl
      rw [ea,et]
      intro e
      by_cases he' : omegaBase e.1 = za
      · exact Or.inr (fun l => p3dt_side_edge_omitted _ zt c hc [] rfl e (by rw [he']; exact hne) l)
      · exact Or.inl (fun l => p3dt_side_edge_omitted _ za c hc [] rfl e he' l)
    · intro a ha
      rcases inAppSplit ha with ha | ha
      · obtain ⟨hs, hl, hh⟩ := hb a ha
        exact ⟨hs,hl,TreeN.le_trans hh (TreeN.le_succ _)⟩
      · obtain ⟨hs,he'⟩ := sidePairRadius c b hc _ a ha
        rw [he']
        exact ⟨hs,TreeN.lt_succ_of_le (TreeN.le_add n k),TreeN.le_refl _⟩

theorem p3iw_side_schedule : P3dtSideSchedule (p3iwSideCuts c b hc) := by
  intro n m h
  obtain ⟨k, hk⟩ := TreeN.exists_of_le h
  cases hk
  obtain ⟨v,he,hd,hb⟩ := sideTail c b hc n k
  refine ⟨v,he,hd,?_⟩
  intro a ha
  obtain ⟨⟨z,hr⟩,hl,_⟩ := hb a ha
  exact ⟨⟨z,c,hc,[],hr⟩,hl⟩

theorem p3iw_side_cuts_include (m n : TreeN) (h : TreeN.PathLE m n)
    (a : OmegaHaarAnchorIndex) (ha : InL a (p3iwSideCuts c b hc m)) :
    InL a (p3iwSideCuts c b hc n) := by
  obtain ⟨v, he, _, _⟩ := p3iw_side_schedule c b hc m n h
  rw [he]
  exact inL_appL_left v ha

theorem p3iw_side_cuts_cover (z : TreeZ) (n : TreeN)
    (h : TreeN.PathLE (TreeZ.absN z) n) :
    InL (p3iwSideAnchor c b hc z) (p3iwSideCuts c b hc n) := by
  apply p3iw_side_cuts_include c b hc (TreeZ.absN z) n h
  cases TreeZ.sign z with
  | zero hz =>
    subst z
    exact Or.inl rfl
  | pos k hz =>
    rw [hz, TreeZ.absN_ofN]
    change InL _ (appL (p3iwSideCuts c b hc k) (p3iwSidePair c b hc k))
    exact inL_appL_right _ (Or.inl rfl)
  | neg k hz =>
    rw [hz, TreeZ.absN_neg, TreeZ.absN_ofN]
    change InL _ (appL (p3iwSideCuts c b hc k) (p3iwSidePair c b hc k))
    exact inL_appL_right _ (Or.inr (Or.inl rfl))

theorem p3iw_side_limit (g : OmegaNode TreeN.zero) (x : OmegaHaarNamedEnergyCauchy g) :
    ∃ U : OmegaHaarNamedEnergyCompletion g, OmegaHaarCompletionConverges g
      (fun n => p3dsLayerSum g (p3iwSideCuts c b hc n) (omegaHaarNamedEnergy_class g x)) U :=
  p3dt_side_named_limit g x (p3iwSideCuts c b hc) (p3iw_side_schedule c b hc)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iwSideAnchor
#print axioms LocalStar.Rootless.p3iwSidePair
#print axioms LocalStar.Rootless.p3iwSideCuts
#print axioms LocalStar.Rootless.p3iw_side_disjoint
#print axioms LocalStar.Rootless.p3iw_side_pair_disjoint
#print axioms LocalStar.Rootless.p3iw_side_schedule
#print axioms LocalStar.Rootless.p3iw_side_cuts_include
#print axioms LocalStar.Rootless.p3iw_side_cuts_cover
#print axioms LocalStar.Rootless.p3iw_side_limit
