module

public import LocalStar.AlgebraicTreeDistance
public import LocalStar.ChildPerm

@[expose] public section

/-!
# Task 27 — kernel-checked controls for the reconstructed rooted trees

Concrete instances at arities zero, one, two and four: root and first-level nodes, nodes of depth
two and three, distinct sibling directions, words with different first and last symbols,
comparable and incomparable idempotents, empty and nonempty prefix intersections, generator
factorizations, alphabet automorphisms (via the existing `CPerm.swap`), arity invariance and the
resistance bridge.  They are regression evidence and do not replace the universal theorems.
-/

open ListOps CSR CRing TField TOField

namespace LocalStar.Task27Tests

open PrefixPartial PrefixWord RootedRel FTree

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩
def h2 : Child four := ⟨TreeN.two, by decide⟩

theorem d01 : d0 ≠ d1 := fun e => nomatch congrArg Child.idx e
theorem h01 : h0 ≠ h1 := fun e => nomatch congrArg Child.idx e

/-! ## Arity zero -/

theorem test_b0_no_irred (g : PrefixPartial TreeN.zero) : ¬ IsIrred g := fun h =>
  let ⟨c, _⟩ := irred_form h
  Child.zero_empty c

theorem test_b0_fd_carrier (p : PrefixPartial TreeN.zero) (h : FullDomain p) : p = one := by
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp h
  rw [hu, empty_alphabet_word' u]
  rfl
where
  empty_alphabet_word' (u : Word (Child TreeN.zero)) : u = [] :=
    WordAlg.empty_alphabet_word Child.zero_empty u

theorem test_b0_root_only (e : EStar TreeN.zero) : e.val = one := by
  rw [eWord_spec e, test_b0_fd_carrier.empty_alphabet_word' (eWord e)]
  rfl

theorem test_b0_no_edges (v u : Word (Child TreeN.zero)) : ¬ Word.IsParent v u ∧ ¬ PrefParent v u :=
  orientation_arity_zero v u

/-! ## Arity one -/

theorem test_b1_orientation_agree :
    ICovers (PrefixPartial.pair [u1, u1] [u1, u1] : PrefixPartial TreeN.one) (PrefixPartial.pair [u1] [u1]) ∧ Word.IsParent [u1] [u1, u1] :=
  ⟨(covers_pair_iff _ _).mpr ⟨u1, rfl⟩, ⟨u1, rfl⟩⟩

theorem test_b1_literal (x y : FDStar TreeN.one) : ParentFDS x y ↔ ECovers (rangeE y) (rangeE x) :=
  literal_index_unary x y

theorem test_b1_reverse : reverseWord [u1, u1, u1] = [u1, u1, u1] := rfl

theorem test_b1_depth3 (n : TreeN) : IDepth (PrefixPartial.pair [u1, u1, u1] [u1, u1, u1] : PrefixPartial TreeN.one) n ↔ n = three :=
  iDepth_pair_iff _ n

/-! ## Arity two -/

/-- The mandatory orientation test at `u = [d0, d1]`. -/
theorem test_b2_orientation :
    ICovers (PrefixPartial.pair [d0, d1] [d0, d1] : PrefixPartial TreeN.two) (PrefixPartial.pair [d0] [d0]) ∧
    ¬ ICovers (PrefixPartial.pair [d0, d1] [d0, d1] : PrefixPartial TreeN.two) (PrefixPartial.pair [d1] [d1]) ∧
    Word.IsParent [d1] [d0, d1] ∧ ¬ Word.IsParent [d0] [d0, d1] :=
  orientation_test d01

/-- Depth three, different first and last symbols: idempotent predecessor removes the last
symbol, growth parent removes the first. -/
theorem test_b2_depth3 :
    ICovers (PrefixPartial.pair [d0, d1, d1] [d0, d1, d1] : PrefixPartial TreeN.two) (PrefixPartial.pair [d0, d1] [d0, d1]) ∧
    ParentFD (PrefixPartial.pair [d1, d1] [] : PrefixPartial TreeN.two) (PrefixPartial.pair [d0, d1, d1] []) ∧
    (∀ n, IDepth (PrefixPartial.pair [d0, d1, d1] [d0, d1, d1] : PrefixPartial TreeN.two) n ↔ n = three) ∧
    (∀ n, Anc ParentFD (one : PrefixPartial TreeN.two) (PrefixPartial.pair [d0, d1, d1] []) n ↔ n = three) :=
  ⟨(covers_pair_iff _ _).mpr ⟨d1, rfl⟩, (parentFD_pair_iff _ _).mpr ⟨d0, rfl⟩,
    fun n => iDepth_pair_iff _ n, fun n => anc_one_iff _ n⟩

theorem test_b2_root_level :
    ICovers (PrefixPartial.pair [d0] [d0] : PrefixPartial TreeN.two) one ∧ ICovers (PrefixPartial.pair [d1] [d1] : PrefixPartial TreeN.two) one ∧
    ParentFD (one : PrefixPartial TreeN.two) (PrefixPartial.pair [d0] []) ∧ ¬ ICovers (one : PrefixPartial TreeN.two) (PrefixPartial.pair [d0] [d0]) :=
  ⟨(covers_pair_iff _ _).mpr ⟨d0, rfl⟩, (covers_pair_iff _ _).mpr ⟨d1, rfl⟩,
    (parentFD_pair_iff _ _).mpr ⟨d0, rfl⟩, one_no_pred _⟩

theorem test_b2_comparable : mulP (PrefixPartial.pair [d0, d1] [d0, d1]) (PrefixPartial.pair [d0] [d0] : PrefixPartial TreeN.two) = PrefixPartial.pair [d0, d1] [d0, d1] :=
  rfl

theorem test_b2_incomparable : mulP (PrefixPartial.pair [d0, d1] [d0, d1]) (PrefixPartial.pair [d1] [d1] : PrefixPartial TreeN.two) = PrefixPartial.zero := rfl

theorem test_b2_lcp_nonempty : lcp [d0, d1, d0] [d0, d1, d1] = [d0, d1] := rfl

theorem test_b2_lcp_empty : lcp [d0, d1] [d1, d1] = [] := rfl

theorem test_b2_lcub : IsLCUB (PrefixPartial.pair [d0, d1, d0] [d0, d1, d0]) (PrefixPartial.pair [d0, d1, d1] [d0, d1, d1])
    (PrefixPartial.pair [d0, d1] [d0, d1] : PrefixPartial TreeN.two) :=
  isLCUB_lcp [d0, d1, d0] [d0, d1, d1]

theorem test_b2_lcub_root : IsLCUB (PrefixPartial.pair [d0, d1] [d0, d1]) (PrefixPartial.pair [d1, d1] [d1, d1]) (one : PrefixPartial TreeN.two) :=
  isLCUB_lcp [d0, d1] [d1, d1]

theorem test_b2_literal_not_edge :
    ParentFD (PrefixPartial.pair [d1] [] : PrefixPartial TreeN.two) (PrefixPartial.pair [d0, d1] []) ∧
    ¬ ICovers (PrefixPartial.pair [d0, d1] [d0, d1] : PrefixPartial TreeN.two) (PrefixPartial.pair [d1] [d1]) :=
  ⟨(literal_index_not_edge d01).1, (literal_index_not_edge d01).2.1⟩

theorem test_b2_factorization :
    fdProd (genList [d0, d1, d1]) = (PrefixPartial.pair [d0, d1, d1] [] : PrefixPartial TreeN.two) ∧
    genList [d0, d1, d1] = [PrefixPartial.pair [d0] [], PrefixPartial.pair [d1] [], PrefixPartial.pair [d1] []] :=
  ⟨fdProd_genList _, rfl⟩

theorem test_b2_irred_distinct : (PrefixPartial.pair [d0] [] : PrefixPartial TreeN.two) ≠ PrefixPartial.pair [d1] [] :=
  fun e => d01 (irred_single_injective e)

theorem test_b2_not_irred : ¬ IsIrred (PrefixPartial.pair [d0, d1] [] : PrefixPartial TreeN.two) := fun h => by
  obtain ⟨c, hc⟩ := irred_form h
  have e := (pair_inj hc).1
  injection e with _ e2
  exact nomatch e2

theorem test_b2_range : rangeIdem (PrefixPartial.pair [d1] [] : PrefixPartial TreeN.two) = PrefixPartial.pair [d1] [d1] := rfl

theorem test_b2_reverse_bridge :
    eToGrowth (wordE [d0, d1, d1]) = [d1, d1, d0] ∧
    reverseWord (appL [d0] [d1]) ≠ appL (reverseWord [d0]) (reverseWord [d1]) :=
  ⟨rfl, reverse_not_hom d01⟩

theorem test_b2_resistance_mismatch :
    RDist EParent (wordE [d0, d1]) (wordE [d0]) TreeN.one ∧ globalR [d0, d1] [d0] = 𝟙 + 𝟙 + 𝟙 :=
  e_literal_mismatch d01

theorem test_b2_fd_distance : RDist ParentFDS (wordFD [d0, d1]) (wordFD [d1]) TreeN.one :=
  (rdist_fd_globalR _ _ _).mpr (by rw [globalR_symm, globalR_parent_child, natCast_one])

/-! ## Arity four -/

/-- The existing transposition `CPerm.swap h0 h1` induces an automorphism moving labels. -/
def swapIso : PIso four four :=
  permIso (CPerm.swap h0 h1).fwd (CPerm.swap h0 h1).bwd (CPerm.swap h0 h1).bf (CPerm.swap h0 h1).fb

theorem test_b4_swap_moves :
    swapIso.fwd (PrefixPartial.pair [h0] [h0]) = PrefixPartial.pair [h1] [h1] ∧ swapIso.fwd (PrefixPartial.pair [h0] []) = PrefixPartial.pair [h1] [] :=
  let r := perm_moves_label (CPerm.swap h0 h1).fwd (CPerm.swap h0 h1).bwd (CPerm.swap h0 h1).bf
    (CPerm.swap h0 h1).fb (c := h0) (d := h1) (swapC_left h0 h1) h01
  ⟨r.1, r.2.2⟩

theorem test_b4_swap_childMap : childMap swapIso h0 = h1 := by
  rw [swapIso, permIso_childMap]
  exact swapC_left h0 h1

theorem test_b4_swap_preserves_covers :
    ICovers (swapIso.fwd (PrefixPartial.pair [h0, h2] [h0, h2])) (swapIso.fwd (PrefixPartial.pair [h0] [h0])) :=
  (swapIso.covers_iff _ _).mpr ((covers_pair_iff _ _).mpr ⟨h2, rfl⟩)

theorem test_b4_automorphism_classified (p : PrefixPartial four) :
    swapIso.fwd p = mapPP (childMap swapIso) p := iso_eq_mapPP swapIso p

theorem test_b4_arity (φ : PIso four TreeN.two) : False := by
  have e := arity_invariant φ
  exact nomatch e

theorem test_b4_semilattice_extra :
    ¬ ∃ φ : PIso four four, ∀ u, φ.fwd (PrefixPartial.pair u u) =
      PrefixPartial.pair (twistWord h0 (swapC h0 h1) u) (twistWord h0 (swapC h0 h1) u) :=
  (semilattice_extra_automorphism h0 h0 (swapC h0 h1) (swapC_invol h0 h1)
    (fun e => h01 (e.symm.trans (swapC_left h0 h1)))).2.2

theorem test_b4_distance_siblings : RDist Word.IsParent [h0] [h1] TreeN.two := by
  rw [rdist_globalR]
  exact (globalR_siblings [] h01).symm.trans rfl

theorem test_b4_globalR_invariant (u v : Word (Child four)) :
    globalR (mapL (childMap swapIso) u) (mapL (childMap swapIso) v) = globalR u v :=
  globalR_iso_invariant swapIso u v

theorem test_b4_history : evalSym [GenSym.bwd h2, GenSym.fwd h2] = evalSym ([] : Word (GenSym four)) :=
  (mixed_history_lost h2).2.1

end LocalStar.Task27Tests

end
