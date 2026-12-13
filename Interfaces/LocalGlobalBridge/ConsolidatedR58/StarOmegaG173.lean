-- R57C (Claude): composes the patched R56 G173 bridge with the R57 star chart.
-- Sections 1 and 2 are verbatim copies (R56 with Claude host fix, R57 as delivered); section 3 is new.
import Rootless_Global.G0j19IntrinsicDtNEntries
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G175AnchorFreeDtNAndDualEmbedding
import Rootless_Global.G193TerminalImpulseCompleteness
import Rootless_Global.G70FiniteOrthogonality
import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence
import LocalStar.TreeStars

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

theorem r56_freeCross_eq_independentFlux
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    B = omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  obtain ⟨V, F, hV⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha h
  obtain ⟨G, hUV⟩ := omegaFiniteFreeResponse_add vs ⟨anchor,ha⟩ g h U V E F hU hV
  let H := omegaComputedTerminalHullEdges anchor vs
  have hE : omegaEnergyOn TreeN.zero U H = E :=
    omegaFreeResponse_computedHull_saturates anchor vs g U E hU
  have hF : omegaEnergyOn TreeN.zero V H = F :=
    omegaFreeResponse_computedHull_saturates anchor vs h V F hV
  have hG : omegaEnergyOn TreeN.zero (fun v => U v + V v) H = G :=
    omegaFreeResponse_computedHull_saturates anchor vs
      (fun v => g v + h v) (fun v => U v + V v) G hUV
  have hExpand := omegaEnergyOn_add_scaled TreeN.zero H U V (𝟙 : QStar)
  have hUnit : (fun v => U v + (𝟙 : QStar) * V v) = (fun v => U v + V v) := by
    funext v
    rw [one_mul]
  rw [hUnit, hG, hE, hF] at hExpand
  simp only [one_mul] at hExpand
  obtain ⟨E', F', G', hE', hF', hG', hPolar⟩ := hB
  have hE' : E' = E := omegaFiniteFreeEnergy_unique vs g E' E hE' ⟨U,hU⟩
  have hF' : F' = F := omegaFiniteFreeEnergy_unique vs h F' F hF' ⟨V,hV⟩
  have hG' : G' = G := omegaFiniteFreeEnergy_unique vs (fun v => g v + h v)
    G' G hG' ⟨_,hUV⟩
  rw [hE',hF',hG'] at hPolar
  have hCross : B = omegaFiniteCrossEnergy TreeN.zero H U V :=
    omegaFiniteFreeCrossEnergy_cancel E F G B
      (omegaFiniteCrossEnergy TreeN.zero H U V) hPolar hExpand
  have hFlux : OmegaIndependentBoundaryFlux anchor vs g h
      (omegaFiniteCrossEnergy TreeN.zero H U V) := by
    refine ⟨U, E, V, hU, ?_, rfl⟩
    intro v hv
    exact hV.1 v hv
  have hValue := omegaIndependentBoundaryCurrentValue_unique anchor vs ha g h
    (omegaFiniteCrossEnergy TreeN.zero H U V) hFlux
  exact hCross.trans hValue.symm

theorem r56_matrix_spec_intrinsic_entry
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaNode TreeN.zero) :
    OmegaFiniteDtNEntry vs x y (omegaFiniteDtNMatrix anchor vs ha x y) := by
  obtain ⟨B,hB⟩ := omegaFiniteDtNEntry_exists vs ⟨anchor,ha⟩ x y
  have hx : omegaTerminalPoint x = omegaTerminalImpulse x := by
    funext v
    exact (omegaTerminalImpulse_eq_pt x v).symm
  have hy : omegaTerminalPoint y = omegaTerminalImpulse y := by
    funext v
    exact (omegaTerminalImpulse_eq_pt y v).symm
  have hVal := r56_freeCross_eq_independentFlux anchor vs ha
    (omegaTerminalPoint x) (omegaTerminalPoint y) B hB
  rw [hx,hy] at hVal
  change B = omegaFiniteDtNMatrix anchor vs ha x y at hVal
  rw [← hVal]
  exact hB

theorem r56_actual_matrix_eq_chart_freeResp
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (x y : Word (Child b)) (hx : InL x C.terminals.list) :
    omegaFiniteDtNMatrix anchor vs ha
      (omegaChartVertex C x) (omegaChartVertex C y) =
    omegaChartResponse C x y := by
  exact omegaFiniteDtNEntry_chart vs ⟨anchor,ha⟩ C hcover x y hx _
    (r56_matrix_spec_intrinsic_entry anchor vs ha _ _)

theorem r56_actual_matrix_anchor_change
    (a b : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs) (x y : OmegaNode TreeN.zero) :
    omegaFiniteDtNMatrix a vs ha x y = omegaFiniteDtNMatrix b vs hb x y :=
  omegaFiniteDtNMatrix_anchor_independent a b vs ha hb x y

end LocalStar.Rootless


namespace LocalStar.Rootless

theorem r56_actualOmegaStar_offdiag
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (v : Word (Child b))
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ x : OmegaNode TreeN.zero,
      InL x vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = x)
    (hterm : ∀ w, InL w C.terminals.list → InL w (FTree.starTree v).verts)
    (hselection : ∀ w, InL w (FTree.starTree v).verts →
      C.terminals.memB w = FTree.dropB v w)
    (i j : Child b) (hi : InL (i :: v) C.terminals.list)
    (hij : i ≠ j) :
    omegaFiniteDtNMatrix anchor vs ha
      (omegaChartVertex C (i :: v)) (omegaChartVertex C (j :: v)) =
      -inv (natCast b) := by
  have hChart := r56_actual_matrix_eq_chart_freeResp anchor vs ha C hcover
    (i :: v) (j :: v) hi
  have hFTree := FTree.dtnMat_eq_freeResp C.terminals hterm (i :: v) (j :: v)
  have hBne : FTree.BNonempty (FTree.starTree v) C.terminals.memB :=
    ⟨i :: v, hterm _ hi, memB_true hi⟩
  calc
    omegaFiniteDtNMatrix anchor vs ha
      (omegaChartVertex C (i :: v)) (omegaChartVertex C (j :: v)) =
        omegaChartResponse C (i :: v) (j :: v) := hChart
    _ = FTree.dtnMat (FTree.starTree v) C.terminals.memB (i :: v) (j :: v) :=
      hFTree.symm
    _ = FTree.dtnMat (FTree.starTree v) (FTree.dropB v) (i :: v) (j :: v) :=
      FTree.dtnMat_congr_B _ hBne hselection _ _
    _ = -inv (natCast b) := FTree.starTree_center_elim v hb hij

end LocalStar.Rootless


-- ===== R57StarChartCorrection.lean (verbatim, without imports) =====


namespace LocalStar.Rootless

theorem r57_global_dropB_inconsistent
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (B : Ground.Terminals b)
    (hterm : ∀ w, InL w B.list → InL w (FTree.starTree v).verts)
    (hselection : B.memB = FTree.dropB v) : False := by
  let c : Child b := Child.first hb
  have hne : (c :: c :: v) ≠ v := (word_ne_grandchild v c c).symm
  have hd : FTree.dropB v (c :: c :: v) = true := FTree.dropB_ne hne
  have ht : B.memB (c :: c :: v) = true := by
    rw [hselection]
    exact hd
  have hm : InL (c :: c :: v) B.list := FTree.terminal_mem_list ht
  exact FTree.starTree_no_grandchild v c c (hterm _ hm)

def r57StarLeafTerminals {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b) (v : Word (Child b)) :
    Ground.Terminals b where
  list := mapL (fun c => c :: v) (Child.enum b)
  nodup := FTree.nodup_children v
  nonempty := ⟨Child.first hb :: v,
    (FTree.inL_children v _).mpr ⟨Child.first hb, rfl⟩⟩

theorem r57_starLeaf_contained {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b) (v : Word (Child b)) :
    ∀ w, InL w (r57StarLeafTerminals hb v).list →
      InL w (FTree.starTree v).verts := by
  intro w hw
  exact Or.inr hw

theorem r57_starLeaf_local_dropB {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b) (v : Word (Child b)) :
    ∀ w, InL w (FTree.starTree v).verts →
      (r57StarLeafTerminals hb v).memB w = FTree.dropB v w := by
  intro w hw
  cases hw with
  | inl h =>
      subst w
      have hnot : ¬ InL v (r57StarLeafTerminals hb v).list := by
        intro hm
        obtain ⟨c, hc⟩ := (FTree.inL_children v v).mp hm
        exact word_ne_child v c hc
      have hf : (r57StarLeafTerminals hb v).memB v = false :=
        Ground.Terminals.memB_false hnot
      rw [hf, FTree.dropB_self]
  | inr hw =>
      have ht : (r57StarLeafTerminals hb v).memB w = true :=
        Ground.Terminals.memB_true hw
      have hne : w ≠ v := by
        intro he
        obtain ⟨c, hc⟩ := (FTree.inL_children v w).mp hw
        exact word_ne_child v c (he.symm.trans hc)
      rw [ht, FTree.dropB_ne hne]

theorem r57_starLeaf_freeResp_offdiag {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b) (v : Word (Child b))
    (i j : Child b) (hij : i ≠ j) :
    FTree.freeResp (r57StarLeafTerminals hb v) (i :: v) (j :: v) =
      -inv (natCast b) := by
  let B := r57StarLeafTerminals hb v
  have hterm : ∀ w, InL w B.list → InL w (FTree.starTree v).verts :=
    r57_starLeaf_contained hb v
  have hB : FTree.BNonempty (FTree.starTree v) B.memB := by
    obtain ⟨w, hw⟩ := B.nonempty
    exact ⟨w, hterm w hw, Ground.Terminals.memB_true hw⟩
  have hlocal : ∀ w, InL w (FTree.starTree v).verts →
      B.memB w = FTree.dropB v w := r57_starLeaf_local_dropB hb v
  have hfree := FTree.dtnMat_eq_freeResp B hterm (i :: v) (j :: v)
  have hcongr := FTree.dtnMat_congr_B (FTree.starTree v) hB hlocal
    (i :: v) (j :: v)
  calc
    FTree.freeResp B (i :: v) (j :: v) =
      FTree.dtnMat (FTree.starTree v) B.memB (i :: v) (j :: v) := hfree.symm
    _ = FTree.dtnMat (FTree.starTree v) (FTree.dropB v) (i :: v) (j :: v) := hcongr
    _ = -inv (natCast b) := FTree.starTree_center_elim v hb hij

def r57StarChart {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ) :
    OmegaFiniteResponseChart b (zeroAxis hb) where
  origin := origin
  terminals := r57StarLeafTerminals hb v

def r57ChartTerminalImages {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) :
    List (OmegaNode TreeN.zero) :=
  mapL (omegaChartVertex C) C.terminals.list

theorem r57_chartTerminalImages_cover
    {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}
    (C : OmegaFiniteResponseChart b (zeroAxis hb)) :
    ∀ w : OmegaNode TreeN.zero,
      InL w (r57ChartTerminalImages C) ↔
        ∃ z, InL z C.terminals.list ∧ omegaChartVertex C z = w := by
  intro w
  constructor
  · intro hw
    obtain ⟨z, hz, he⟩ := inL_mapL_inv hw
    exact ⟨z, hz, he.symm⟩
  · intro ⟨z, hz, he⟩
    rw [← he]
    exact inL_mapL (omegaChartVertex C) hz

theorem r57_star_anchor_mem
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ) :
    InL (omegaChartVertex (r57StarChart hb v origin)
       (Child.first hb :: v))
       (r57ChartTerminalImages (r57StarChart hb v origin)) := by
  apply inL_mapL (omegaChartVertex (r57StarChart hb v origin))
  exact (FTree.inL_children v _).mpr ⟨Child.first hb, rfl⟩

theorem r57_starOmega_intrinsic_entry
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ)
    (i j : Child b) (hij : i ≠ j) :
    OmegaFiniteDtNEntry
      (r57ChartTerminalImages (r57StarChart hb v origin))
      (omegaChartVertex (r57StarChart hb v origin) (i :: v))
      (omegaChartVertex (r57StarChart hb v origin) (j :: v))
      (-inv (natCast b)) := by
  let C := r57StarChart hb v origin
  let vs := r57ChartTerminalImages C
  have hi : InL (i :: v) C.terminals.list :=
    (FTree.inL_children v _).mpr ⟨i, rfl⟩
  have hne : ∃ w, InL w vs :=
    ⟨omegaChartVertex C (Child.first hb :: v), r57_star_anchor_mem hb v origin⟩
  have hcover := r57_chartTerminalImages_cover C
  have hEntry := omegaFiniteDtNEntry_chart_exists vs hne C hcover (i :: v) (j :: v) hi
  have hvalue : omegaChartResponse C (i :: v) (j :: v) = -inv (natCast b) :=
    r57_starLeaf_freeResp_offdiag hb v i j hij
  rw [hvalue] at hEntry
  exact hEntry

end LocalStar.Rootless


-- ===== R57C: star value in the executable G173 matrix =====
namespace LocalStar.Rootless

/-- The concrete R57 star chart satisfies all hypotheses of the (patched)
`r56_actualOmegaStar_offdiag`; hence the executable G173 finite DtN matrix,
anchored at the first leaf, has off-diagonal entries `-1/b` on the leaves. -/
theorem r57C_starOmega_G173_offdiag
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ)
    (i j : Child b) (hij : i ≠ j) :
    omegaFiniteDtNMatrix
      (omegaChartVertex (r57StarChart hb v origin) (Child.first hb :: v))
      (r57ChartTerminalImages (r57StarChart hb v origin))
      (r57_star_anchor_mem hb v origin)
      (omegaChartVertex (r57StarChart hb v origin) (i :: v))
      (omegaChartVertex (r57StarChart hb v origin) (j :: v)) =
      -inv (natCast b) :=
  r56_actualOmegaStar_offdiag v _ _ _ (r57StarChart hb v origin)
    (r57_chartTerminalImages_cover _)
    (r57_starLeaf_contained hb v)
    (r57_starLeaf_local_dropB hb v)
    i j ((FTree.inL_children v _).mpr ⟨i, rfl⟩) hij

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r56_actualOmegaStar_offdiag
#print axioms LocalStar.Rootless.r57_global_dropB_inconsistent
#print axioms LocalStar.Rootless.r57_starLeaf_local_dropB
#print axioms LocalStar.Rootless.r57_starOmega_intrinsic_entry
#print axioms LocalStar.Rootless.r57C_starOmega_G173_offdiag
