import Phase3_0129.SpineCofinality

/-! Host test (Claude, 3.0129). A state-independent, monotone diagonal window family
  inner anchor  ι n = (spine (+n), arity 0),  outer anchor  ω n = (spine (-n), arity n)
which exhausts every state:  for every x and k there is N with E(x - W_n x) ≤ 2 eps k for all n ≥ N.
The inner arity is held fixed, so both boundary anchors are monotone in the anchor order (inner
anchor decreasing, outer anchor increasing; p3egHost_diagonal_monotone). For same-arity windows with
growing arity the inner anchor is not monotone in the anchor order, so this route to window
monotonicity is unavailable there (which does not by itself mean those windows fail to be monotone). -/

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

theorem p3egHost_spine_descend (z : TreeZ) (b : TreeN) (m : TreeN) :
    OmegaHaarAnchorLE ⟨.spine (z + TreeZ.ofN m),b⟩ ⟨.spine z,b⟩ := by
  induction m with
  | nil =>
    show OmegaHaarAnchorLE ⟨.spine (z + TreeZ.ofN TreeN.zero),b⟩ ⟨.spine z,b⟩
    have h : z + TreeZ.ofN TreeN.zero = z := by rw [TreeZ.ofN_zero, add_zero]
    rw [h]; exact omegaHaarAnchorLE_refl _
  | cons c m ih =>
    cases c
    show OmegaHaarAnchorLE ⟨.spine (z + TreeZ.ofN (TreeN.succ m)),b⟩ ⟨.spine z,b⟩
    have h : z + TreeZ.ofN (TreeN.succ m) = z + TreeZ.ofN m + TreeZ.oneZ := by
      rw [← TreeN.add_one, TreeZ.ofN_add, TreeZ.ofN_one, CSR.add_assoc]; rfl
    rw [h]
    exact omegaHaarAnchorLE_trans _ _ _ (p3dz_spine_step_order (z + TreeZ.ofN m) b) ih

theorem p3egHost_spine_le (z z' : TreeZ) (b b' : TreeN) (hz : TreeZ.LE z' z) (hb : TreeN.PathLE b b') :
    OmegaHaarAnchorLE ⟨.spine z,b⟩ ⟨.spine z',b'⟩ := by
  have hn : TreeZ.NonNeg (z + -z') := hz
  have he : z = z' + TreeZ.ofN (z + -z').pos := by
    rw [← TreeZ.nonNeg_eq hn, ← CSR.add_assoc, CSR.add_comm z' z, CSR.add_assoc, CRing.add_neg_cancel, add_zero]
  have h1 := p3egHost_spine_descend z' b (z + -z').pos
  rw [← he] at h1
  exact omegaHaarAnchorLE_trans _ _ _ h1 (p3eg_arity_order (.spine z') b b' hb)

private theorem p3egHost_le_aux (p q : TreeN) : TreeZ.LE (TreeZ.ofN p + -TreeZ.ofN q) (TreeZ.ofN p) := by
  show TreeZ.NonNeg (TreeZ.ofN p + -(TreeZ.ofN p + -TreeZ.ofN q))
  rw [CRing.neg_add, CRing.neg_neg, ← CSR.add_assoc, CRing.add_neg_cancel, CSR.zero_add]
  exact TreeZ.nonNeg_ofN _

private theorem p3egHost_neg_aux (p q : TreeN) : TreeZ.LE (-TreeZ.ofN q) (TreeZ.ofN p + -TreeZ.ofN q) := by
  show TreeZ.NonNeg (TreeZ.ofN p + -TreeZ.ofN q + -(-TreeZ.ofN q))
  rw [CRing.neg_neg, CSR.add_assoc, CSR.add_comm (-TreeZ.ofN q) (TreeZ.ofN q), CRing.add_neg_cancel, add_zero]
  exact TreeZ.nonNeg_ofN _

private theorem p3egHost_le_ofN_pos (z : TreeZ) : TreeZ.LE z (TreeZ.ofN z.pos) := by
  have h := p3egHost_le_aux z.pos z.neg
  rwa [← TreeZ.mkZ_eq_sub, TreeZ.mkZ_self] at h

private theorem p3egHost_neg_ofN_le (z : TreeZ) : TreeZ.LE (-TreeZ.ofN z.neg) z := by
  have h := p3egHost_neg_aux z.pos z.neg
  rwa [← TreeZ.mkZ_eq_sub, TreeZ.mkZ_self] at h

private theorem p3egHost_neg_ofN_anti {m n : TreeN} (h : TreeN.PathLE m n) :
    TreeZ.LE (-TreeZ.ofN n) (-TreeZ.ofN m) := by
  have h1 := TreeZ.ofN_le_ofN h
  show TreeZ.NonNeg (-TreeZ.ofN m + -(-TreeZ.ofN n))
  rw [CRing.neg_neg, CSR.add_comm]
  exact h1

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "E" => omegaHaarCompletion_energy o
local notation "D" => omegaHaarCompletion_difference o
local notation "W" => p3ebIncrement o

/-- inner and outer anchors of the diagonal family -/
def p3egHostInner (n : TreeN) : OmegaHaarAnchorIndex := ⟨.spine (TreeZ.ofN n),TreeN.zero⟩
def p3egHostOuter (n : TreeN) : OmegaHaarAnchorIndex := ⟨.spine (-TreeZ.ofN n),n⟩

theorem p3egHost_diagonal_nested (n : TreeN) : OmegaHaarAnchorLE (p3egHostInner n) (p3egHostOuter n) :=
  p3egHost_spine_le _ _ _ _ (TreeZ.le_trans (p3egHost_neg_ofN_anti (TreeN.zero_le n))
    (by rw [TreeZ.ofN_zero]; show TreeZ.NonNeg (TreeZ.ofN n + -(-(𝟘 : TreeZ))); rw [CRing.neg_neg, add_zero]; exact TreeZ.nonNeg_ofN n))
    (TreeN.zero_le n)

theorem p3egHost_diagonal_monotone {m n : TreeN} (h : TreeN.PathLE m n) :
    OmegaHaarAnchorLE (p3egHostInner n) (p3egHostInner m) ∧
      OmegaHaarAnchorLE (p3egHostOuter m) (p3egHostOuter n) :=
  ⟨p3egHost_spine_le _ _ _ _ (TreeZ.ofN_le_ofN h) (TreeN.le_refl _),
   p3egHost_spine_le _ _ _ _ (p3egHost_neg_ofN_anti h) h⟩

theorem p3egHost_diagonal_exhaustion (x : H) (k : TreeN) :
    ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      E (D x (W (p3egHostInner n) (p3egHostOuter n) x)) ≤
        TreeR.ofQ (eps (K := QStar) k) + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨z,hz⟩ := p3eg_inner_tail o x k
  obtain ⟨a,ha⟩ := r185Directed_response_energy o x k
  obtain ⟨t,b,hat,_⟩ := p3eg_spine_common a a
  refine ⟨TreeN.maxN (TreeN.maxN z.pos t.neg) b,?_⟩
  intro n hn
  have hzn : TreeN.PathLE z.pos n := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _)) hn
  have htn : TreeN.PathLE t.neg n := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _)) hn
  have hbn : TreeN.PathLE b n := TreeN.le_trans (TreeN.le_maxN_right _ _) hn
  rw [p3ed_window_error o _ _ (p3egHost_diagonal_nested n)]
  apply TreeR.add_le_add
  · exact hz _ (TreeZ.le_trans (p3egHost_le_ofN_pos z) (TreeZ.ofN_le_ofN hzn)) TreeN.zero
  · apply ha
    apply omegaHaarAnchorLE_trans _ _ _ hat
    exact p3egHost_spine_le _ _ _ _ (TreeZ.le_trans (p3egHost_neg_ofN_anti htn) (p3egHost_neg_ofN_le t)) hbn

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3egHost_spine_descend
#print axioms LocalStar.Rootless.p3egHost_spine_le
#print axioms LocalStar.Rootless.p3egHost_diagonal_nested
#print axioms LocalStar.Rootless.p3egHost_diagonal_monotone
#print axioms LocalStar.Rootless.p3egHost_diagonal_exhaustion
