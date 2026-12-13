module

public import LocalStar.PrefixTreeIsomorphisms
public import LocalStar.GlobalResistance

@[expose] public section

/-!
# Task 27 — algebraic tree distance and the bridge to the global resistance `FTree.globalR`

This higher bridge module imports the existing resistance theory (`LocalStar.GlobalResistance`)
and the scalar-free reconstruction (`LocalStar.PrefixTreeIsomorphisms`).  No second resistance is
defined: the only scalar quantity is the existing `FTree.globalR`, compared with the `TreeN`-valued
combinatorial distance through the existing embedding `natCast : TreeN → QStar`.

* The combinatorial distance is the generic `RootedRel.RDist P` (nearest common ancestor and two
  counted ancestries, values in `TreeN`), applied to three parent relations: the original growth
  relation `Word.IsParent`, the full-domain relation `ParentFDS` and the idempotent relation
  `EParent f e :↔ ECovers e f`.
* `rdist_isParent_iff`: the word distance is `depth a + depth a'` for the LCA decomposition;
  `rdist_globalR` (**the bridge**): `RDist Word.IsParent u v n ↔ natCast n = globalR u v`.
* M1–M6 (zero iff equal, symmetry, triangle inequality, parent–child distance one, number of
  edges of the unique path, invariance under isomorphisms).
* R1–R4 for the full-domain route (literal addresses, `rdist_fd_globalR`) and for the idempotent
  route (reversed addresses, `rdist_e_globalR`), and invariance of `globalR` under every algebra
  isomorphism (`globalR_iso_invariant`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace PrefixPartial

open PrefixWord RootedRel FTree

variable {b : TreeN}

/-! ## The word distance in the original growth tree -/

theorem rdist_isParent_iff (u v : Word (Child b)) (n : TreeN) :
    RDist Word.IsParent u v n ↔ ∃ a a' m, DivergeAt u v a a' m ∧ n = Word.depth a + Word.depth a' := by
  constructor
  · intro ⟨m0, k, k', ⟨_, _, hnca⟩, h1, h2, hn⟩
    obtain ⟨l, hl, hk⟩ := (anc_isParent_iff m0 u k).mp h1
    obtain ⟨l', hl', hk'⟩ := (anc_isParent_iff m0 v k').mp h2
    obtain ⟨a, a', m, h⟩ := lca_exists u v
    have hm1 : Word.IsDesc m m0 := by
      have e := hnca m ((isAnc_isParent_iff m u).mpr ⟨a, h.left⟩) ((isAnc_isParent_iff m v).mpr ⟨a', h.right⟩)
      exact (isAnc_isParent_iff m m0).mp e
    have hm2 : Word.IsDesc m0 m := lca_greatest h hl hl'
    have em : m0 = m := WordAlg.isDesc_antisymm hm2 hm1
    rw [em] at hl hl'
    have ea : l = a := WordAlg.appL_right_cancel (hl.symm.trans h.left)
    have ea' : l' = a' := WordAlg.appL_right_cancel (hl'.symm.trans h.right)
    refine ⟨a, a', m, h, ?_⟩
    rw [hn, ← hk, ← hk', ea, ea']
  · intro ⟨a, a', m, h, hn⟩
    refine ⟨m, Word.depth a, Word.depth a', ⟨⟨_, (anc_isParent_iff m u _).mpr ⟨a, h.left, rfl⟩⟩,
      ⟨_, (anc_isParent_iff m v _).mpr ⟨a', h.right, rfl⟩⟩, fun m' h1 h2 => ?_⟩,
      (anc_isParent_iff m u _).mpr ⟨a, h.left, rfl⟩, (anc_isParent_iff m v _).mpr ⟨a', h.right, rfl⟩, hn⟩
    obtain ⟨x, hx⟩ := (isAnc_isParent_iff m' u).mp h1
    obtain ⟨x', hx'⟩ := (isAnc_isParent_iff m' v).mp h2
    exact (isAnc_isParent_iff m' m).mpr (lca_greatest h hx hx')

/-- **The bridge**: the combinatorial distance of the original word tree, embedded in `QStar`, is
the established global effective resistance. -/
theorem rdist_globalR (u v : Word (Child b)) (n : TreeN) :
    RDist Word.IsParent u v n ↔ natCast n = globalR u v := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  have hg : globalR u v = natCast (Word.depth a + Word.depth a') := by
    rw [globalR_lca h, depthQ_eq_natCast, depthQ_eq_natCast, natCast_add]
  rw [rdist_isParent_iff, hg]
  constructor
  · intro ⟨a2, a2', m2, h2, hn⟩
    obtain ⟨_, ea, ea'⟩ := lca_unique h2 h
    rw [hn, ea, ea']
  · intro hn
    exact ⟨a, a', m, h, natCast_injective hn⟩

/-- **R3**: the distance exists and is unique for every pair of word addresses. -/
theorem rdist_exists_unique (u v : Word (Child b)) :
    ∃ n, RDist Word.IsParent u v n ∧ ∀ n', RDist Word.IsParent u v n' → n' = n := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  refine ⟨Word.depth a + Word.depth a', (rdist_isParent_iff u v _).mpr ⟨a, a', m, h, rfl⟩, fun n' hn' => ?_⟩
  exact natCast_injective (((rdist_globalR u v n').mp hn').trans
    (((rdist_globalR u v _).mp ((rdist_isParent_iff u v _).mpr ⟨a, a', m, h, rfl⟩)).symm))

/-- **M1**. -/
theorem rdist_zero_iff (u v : Word (Child b)) : RDist Word.IsParent u v TreeN.zero ↔ u = v := by
  rw [rdist_globalR]
  exact ⟨fun h => (globalR_eq_zero_iff u v).mp h.symm, fun h => by rw [h, globalR_self]; rfl⟩

/-- **M2**. -/
theorem rdist_symm {u v : Word (Child b)} {n : TreeN} (h : RDist Word.IsParent u v n) :
    RDist Word.IsParent v u n := by
  rw [rdist_globalR] at h ⊢
  rw [h, globalR_symm]

theorem pathLE_of_natCast_le {m n : TreeN} (h : natCast (K := QStar) m ≤ natCast n) : TreeN.PathLE m n := by
  cases TreeN.le_or_lt m n with
  | inl h' => exact h'
  | inr h' => exact absurd (natCast_lt h') (not_lt_of_le h)

/-- **M3**: the triangle inequality. -/
theorem rdist_triangle {u v w : Word (Child b)} {n k l : TreeN} (h : RDist Word.IsParent u w n)
    (h1 : RDist Word.IsParent u v k) (h2 : RDist Word.IsParent v w l) : TreeN.PathLE n (k + l) := by
  rw [rdist_globalR] at h h1 h2
  apply pathLE_of_natCast_le
  rw [h, natCast_add, h1, h2]
  exact globalR_triangle u v w

/-- **M4**. -/
theorem rdist_parent {u v : Word (Child b)} (h : Word.IsParent u v) : RDist Word.IsParent u v TreeN.one := by
  rw [rdist_globalR]
  obtain ⟨c, hc⟩ := h
  rw [hc, globalR_parent_child, natCast_one]

/-- **M5**: the distance is the number of primitive edges of the unique (duplicate-free) path. -/
theorem rdist_path_length {u v : Word (Child b)} {es : List (Word.Edge (Child b))}
    (hw : Word.Walk u v es) (hnd : NodupL es) (n : TreeN) :
    RDist Word.IsParent u v n ↔ natCast n = sumL es (fun _ => 𝟙) := by
  rw [rdist_globalR, globalR_eq_path_length hw hnd]

/-! ## The full-domain route (literal word addresses) -/

/-- **R3 (full-domain route)**: the algebraic distance in the full-domain tree equals `globalR` of
the literal word addresses. -/
theorem rdist_fd_globalR (u v : Word (Child b)) (n : TreeN) :
    RDist ParentFDS (wordFD u) (wordFD v) n ↔ natCast n = globalR u v := by
  rw [← rdist_globalR]
  exact (rdist_transport wordFD fdWord fdWord_wordFD wordFD_fdWord
    (fun u v => (parentFD_pair_iff u v).symm) u v n).symm

/-- **R1 (full-domain route)**: every reconstructed edge has resistance one. -/
theorem fd_edge_resistance {u v : Word (Child b)} (h : ParentFD (pair u [] : PrefixPartial b) (pair v [])) :
    globalR u v = 𝟙 := by
  obtain ⟨c, hc⟩ := (parentFD_pair_iff u v).mp h
  rw [hc, globalR_parent_child]

/-- **R2 (full-domain route)**: along a directed path of `n` reconstructed edges the resistance is
`natCast n`. -/
theorem fd_path_resistance {u v : Word (Child b)} {n : TreeN}
    (h : Anc ParentFD (pair u [] : PrefixPartial b) (pair v []) n) : globalR u v = natCast n := by
  obtain ⟨l, hl, hn⟩ := (anc_parentFD_iff u _ n).mp h
  have e : v = appL l u := (pair_inj hl).1
  have hd : DivergeAt u v [] l u := ⟨rfl, e, diverge_nil_left l⟩
  rw [globalR_lca hd, depthQ_eq_natCast, depthQ_eq_natCast, ← natCast_add, hn]
  rfl

/-! ## The idempotent route (reversed word addresses) -/

/-- The idempotent tree as a parent relation (parent first). -/
def EParent (f e : EStar b) : Prop := ECovers e f

theorem eParent_growth (w w' : Word (Child b)) : Word.IsParent w w' ↔ EParent (growthToE w) (growthToE w') := by
  unfold EParent
  rw [eToGrowth_edges, eToGrowth_growthToE, eToGrowth_growthToE]

theorem wordE_eq_growthToE (u : Word (Child b)) : wordE u = growthToE (reverseWord u) := by
  unfold growthToE
  rw [reverse_reverse]

/-- **R3 (idempotent route)**: the algebraic distance in the idempotent tree equals `globalR` of
the **reversed** word addresses. -/
theorem rdist_e_globalR (u v : Word (Child b)) (n : TreeN) :
    RDist EParent (wordE u) (wordE v) n ↔ natCast n = globalR (reverseWord u) (reverseWord v) := by
  rw [← rdist_globalR, wordE_eq_growthToE, wordE_eq_growthToE]
  exact (rdist_transport growthToE eToGrowth eToGrowth_growthToE growthToE_eToGrowth eParent_growth
    _ _ n).symm

/-- **R1 (idempotent route)**. -/
theorem e_edge_resistance {u v : Word (Child b)} (h : ICovers (pair v v : PrefixPartial b) (pair u u)) :
    globalR (reverseWord u) (reverseWord v) = 𝟙 := by
  obtain ⟨c, hc⟩ := (covers_pair_iff v u).mp h
  rw [hc, reverse_snoc, globalR_parent_child]

/-- The literal (unreversed) addresses do **not** give the idempotent-tree distance in general:
for distinct `c, d`, the vertices `pair [c,d] [c,d]` and `pair [c] [c]` are adjacent in the
idempotent tree (distance one), while the literal addresses `[c, d]` and `[c]` lie at global
resistance `𝟙 + 𝟙 + 𝟙` (their lowest common ancestor in the growth tree is the root). -/
theorem e_literal_mismatch {c d : Child b} (h : c ≠ d) :
    RDist EParent (wordE [c, d]) (wordE [c]) TreeN.one ∧ globalR [c, d] [c] = 𝟙 + 𝟙 + 𝟙 := by
  refine ⟨(rdist_e_globalR _ _ _).mpr ?_, ?_⟩
  · show natCast TreeN.one = globalR [d, c] [c]
    rw [globalR_symm, globalR_parent_child, natCast_one]
  · have hdiv : Diverge [c, d] [c] := by
      intro x x' l h1 h2
      cases l with
      | nil => rfl
      | cons a l =>
        exfalso
        cases x' with
        | cons y x1 =>
          injection h2 with _ e2
          have e7 : (a :: l) = [] := appL_eq_nil_right e2.symm
          exact nomatch e7
        | nil =>
          injection h2 with e1 e2
          cases x with
          | nil =>
            injection h1 with _ e4
            have e8 : [d] = ([] : Word (Child b)) := e4.trans e2.symm
            exact nomatch e8
          | cons y x0 =>
            injection h1 with _ e4
            cases x0 with
            | nil =>
              injection e4 with e5 _
              exact h (e1.trans e5.symm)
            | cons z x1 =>
              injection e4 with _ e6
              have e9 : (a :: l) = [] := appL_eq_nil_right e6.symm
              exact nomatch e9
    have hd : DivergeAt [c, d] [c] [c, d] [c] [] := ⟨(appL_nil _).symm, (appL_nil _).symm, hdiv⟩
    rw [globalR_lca hd, depthQ_cons, depthQ_cons, depthQ_cons]
    show 𝟙 + (𝟙 + 𝟘) + (𝟙 + 𝟘) = (𝟙 + 𝟙 + 𝟙 : QStar)
    rw [add_zero]

/-! ## M6 / R4. Invariance under algebra isomorphisms -/

/-- **M6** (full-domain tree): distances are preserved by every inverse-monoid isomorphism. -/
theorem PIso.rdist_fd {b' : TreeN} (φ : PIso b b') (x y : FDStar b) (n : TreeN) :
    RDist ParentFDS x y n ↔ RDist ParentFDS (φ.fdMap x) (φ.fdMap y) n :=
  rdist_transport φ.fdMap φ.symm.fdMap φ.fdMap_symm φ.fdMap_symm' φ.fdMap_edges x y n

/-- **M6** (idempotent tree). -/
theorem PIso.rdist_e {b' : TreeN} (φ : PIso b b') (e f : EStar b) (n : TreeN) :
    RDist EParent e f n ↔ RDist EParent (φ.eMap e) (φ.eMap f) n :=
  rdist_transport φ.eMap φ.symm.eMap φ.eMap_symm φ.eMap_symm' (fun x y => φ.eMap_edges y x) e f n

theorem PIso.fdMap_wordFD {b' : TreeN} (φ : PIso b b') (u : Word (Child b)) :
    φ.fdMap (wordFD u) = wordFD (mapL (childMap φ) u) := FDStar.ext (iso_fwd_fd φ u)

/-- **R4**: `globalR` is invariant under every algebraically induced tree isomorphism. -/
theorem globalR_iso_invariant {b' : TreeN} (φ : PIso b b') (u v : Word (Child b)) :
    globalR (mapL (childMap φ) u) (mapL (childMap φ) v) = globalR u v := by
  obtain ⟨n, hn, _⟩ := rdist_exists_unique u v
  have h1 := (rdist_globalR u v n).mp hn
  have h2 := (rdist_fd_globalR u v n).mpr h1
  have h3 := (φ.rdist_fd _ _ n).mp h2
  rw [φ.fdMap_wordFD, φ.fdMap_wordFD] at h3
  rw [← (rdist_fd_globalR _ _ n).mp h3, h1]

end PrefixPartial

end LocalStar

end
