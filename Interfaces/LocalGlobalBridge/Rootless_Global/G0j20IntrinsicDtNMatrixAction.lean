import Rootless_Global.G0j19IntrinsicDtNEntries

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

theorem omegaChartFreeCrossEnergy_terminal
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar)
    (x : Word (Child b)) (hx : InL x C.terminals.list) :
    omegaChartFreeCrossEnergy C f (pt x) =
      FTree.dtn (FTree.hull C.terminals) C.terminals.memB f x := by
  let T := FTree.hull C.terminals
  have hB : FTree.BNonempty T C.terminals.memB :=
    FTree.hull_bnonempty C.terminals
  have hX : InL x T.verts := FTree.hull_contains C.terminals hx
  have hInterior : ∀ z, InL z T.verts → C.terminals.memB z = false →
      FTree.actT T (T.harm C.terminals.memB f) z = 𝟘 :=
    (FTree.harm_spec T hB f).2
  change FTree.ebilT T (T.harm C.terminals.memB f)
      (T.harm C.terminals.memB (pt x)) = FTree.dtn T C.terminals.memB f x
  calc
    FTree.ebilT T (T.harm C.terminals.memB f)
        (T.harm C.terminals.memB (pt x)) =
      FTree.ebilT T (T.harm C.terminals.memB (pt x))
        (T.harm C.terminals.memB f) :=
      FTree.ebilT_comm T _ _
    _ = FTree.pairT T (T.harm C.terminals.memB (pt x))
        (FTree.actT T (T.harm C.terminals.memB f)) :=
      (FTree.green T _ _).symm
    _ = FTree.actT T (T.harm C.terminals.memB f) x :=
      FTree.pair_harm_pt T hB hX hInterior
    _ = FTree.dtn T C.terminals.memB f x := rfl

theorem omegaFiniteTerminalFlux_chart_matrix
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g : OmegaNode TreeN.zero → QStar)
    (x : Word (Child b)) (hx : InL x C.terminals.list)
    (A : QStar)
    (hA : OmegaFiniteTerminalFlux vs g (omegaChartVertex C x) A) :
    A = sumL C.terminals.list
      (fun y => omegaChartResponse C x y * g (omegaChartVertex C y)) := by
  let T := FTree.hull C.terminals
  have hB : FTree.BNonempty T C.terminals.memB :=
    FTree.hull_bnonempty C.terminals
  have hrep : ∀ y, InL y C.terminals.list ↔
      InL y T.verts ∧ C.terminals.memB y = true := by
    intro y
    constructor
    · intro hy
      exact ⟨FTree.hull_contains C.terminals hy, memB_true hy⟩
    · intro hy
      exact (memB_iff y C.terminals.list).mp hy.2
  have hpoint :
      (fun y => omegaTerminalPoint (omegaChartVertex C x)
        (omegaChartVertex C y)) = pt x := by
    funext y
    exact omegaTerminalPoint_chart C x y
  have hc := omegaFiniteFreeCrossEnergy_chart_value vs hne C hcover g
    (omegaTerminalPoint (omegaChartVertex C x)) A hA
  rw [hpoint] at hc
  calc
    A = omegaChartFreeCrossEnergy C
        (fun y => g (omegaChartVertex C y)) (pt x) := hc
    _ = FTree.dtn T C.terminals.memB
        (fun y => g (omegaChartVertex C y)) x :=
      omegaChartFreeCrossEnergy_terminal C _ x hx
    _ = sumL C.terminals.list (fun y =>
        FTree.dtnMat T C.terminals.memB x y *
          g (omegaChartVertex C y)) :=
      FTree.dtn_terminal_carrier T hB C.terminals.nodup hrep _ x
    _ = sumL C.terminals.list (fun y =>
        omegaChartResponse C x y * g (omegaChartVertex C y)) := by
      apply sumL_congr
      intro y _
      exact congrArg (fun a : QStar => a * g (omegaChartVertex C y))
        (FTree.dtnMat_eq_freeResp C.terminals
          (fun z hz => FTree.hull_contains C.terminals hz) x y)

theorem omegaFiniteDtNRow_exists
    (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (x : OmegaNode TreeN.zero) :
    ∃ K : OmegaNode TreeN.zero → QStar,
      ∀ y, InL y vs → OmegaFiniteDtNEntry vs x y (K y) := by
  have hbuild : ∀ l : List (OmegaNode TreeN.zero),
      ∃ K : OmegaNode TreeN.zero → QStar,
        ∀ y, InL y l → OmegaFiniteDtNEntry vs x y (K y) := by
    intro l
    induction l with
    | nil =>
        refine ⟨fun _ => 𝟘, ?_⟩
        intro y hy
        exact hy.elim
    | cons z l ih =>
        obtain ⟨K, hK⟩ := ih
        obtain ⟨a, ha⟩ := omegaFiniteDtNEntry_exists vs hne x z
        refine ⟨(fun y => if y = z then a else K y), ?_⟩
        intro y hy
        by_cases he : y = z
        · subst y
          change OmegaFiniteDtNEntry vs x z (if z = z then a else K z)
          rw [ite_eq_left (Eq.refl z)]
          exact ha
        · change OmegaFiniteDtNEntry vs x y (if y = z then a else K y)
          rw [ite_eq_right he]
          cases hy with
          | inl hz => exact (he hz).elim
          | inr ht => exact hK y ht
  exact hbuild vs

theorem omegaFiniteTerminalFlux_matrix
    (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : InL x vs)
    (A : QStar) (hA : OmegaFiniteTerminalFlux vs g x A)
    (K : OmegaNode TreeN.zero → QStar)
    (hK : ∀ y, InL y vs → OmegaFiniteDtNEntry vs x y (K y)) :
    A = sumL (FTree.dedupL vs) (fun y => K y * g y) := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  obtain ⟨w, hw, he⟩ := (hcover x).mp hx
  have hFluxC : OmegaFiniteTerminalFlux vs g (omegaChartVertex C w) A := by
    rw [he]
    exact hA
  have hKchart : ∀ z, InL z C.terminals.list →
      K (omegaChartVertex C z) = omegaChartResponse C w z := by
    intro z hz
    have hzOmega : InL (omegaChartVertex C z) vs :=
      (hcover _).mpr ⟨z, hz, rfl⟩
    have hEntry : OmegaFiniteDtNEntry vs
        (omegaChartVertex C w) (omegaChartVertex C z)
        (K (omegaChartVertex C z)) := by
      rw [he]
      exact hK _ hzOmega
    exact omegaFiniteDtNEntry_chart vs hne C hcover w z hw _ hEntry
  let mapped := mapL (omegaChartVertex C) C.terminals.list
  have hnd : NodupL mapped :=
    nodup_mapL_inj (omegaChartVertex C) (omegaChartVertex_injective C)
      C.terminals.list C.terminals.nodup
  have hmem : ∀ y, InL y mapped ↔ InL y (FTree.dedupL vs) := by
    intro y
    constructor
    · intro hy
      obtain ⟨z, hz, eq⟩ := inL_mapL_inv hy
      exact (FTree.mem_dedupL vs y).mpr
        ((hcover y).mpr ⟨z, hz, eq.symm⟩)
    · intro hy
      obtain ⟨z, hz, eq⟩ :=
        (hcover y).mp ((FTree.mem_dedupL vs y).mp hy)
      rw [← eq]
      exact inL_mapL (omegaChartVertex C) hz
  calc
    A = sumL C.terminals.list (fun z =>
        omegaChartResponse C w z * g (omegaChartVertex C z)) :=
      omegaFiniteTerminalFlux_chart_matrix vs hne C hcover g w hw A hFluxC
    _ = sumL C.terminals.list (fun z =>
        K (omegaChartVertex C z) * g (omegaChartVertex C z)) := by
      apply sumL_congr
      intro z hz
      exact congrArg (fun a : QStar => a * g (omegaChartVertex C z))
        (hKchart z hz).symm
    _ = sumL mapped (fun y => K y * g y) :=
      (Ground.sumL_mapL (omegaChartVertex C) C.terminals.list
        (fun y => K y * g y)).symm
    _ = sumL (FTree.dedupL vs) (fun y => K y * g y) :=
      sumL_perm hnd (FTree.nodup_dedupL vs) hmem _

def OmegaFiniteDtNMatrixAction
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (A : QStar) : Prop :=
  ∃ K : OmegaNode TreeN.zero → QStar,
    (∀ y, InL y vs → OmegaFiniteDtNEntry vs x y (K y)) ∧
      A = sumL (FTree.dedupL vs) (fun y => K y * g y)

theorem omegaFiniteTerminalFlux_matrix_iff
    (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : InL x vs)
    (A : QStar) :
    OmegaFiniteTerminalFlux vs g x A ↔
      OmegaFiniteDtNMatrixAction vs g x A := by
  constructor
  · intro hA
    obtain ⟨K, hK⟩ := omegaFiniteDtNRow_exists vs hne x
    exact ⟨K, hK, omegaFiniteTerminalFlux_matrix vs hne g x hx A hA K hK⟩
  · intro hA
    obtain ⟨K, hK, he⟩ := hA
    obtain ⟨E, hE⟩ := omegaFiniteTerminalFlux_exists vs hne g x
    have he' : E = sumL (FTree.dedupL vs) (fun y => K y * g y) :=
      omegaFiniteTerminalFlux_matrix vs hne g x hx E hE K hK
    have hae : A = E := he.trans he'.symm
    rw [hae]
    exact hE

theorem omegaFiniteDtNMatrixAction_exists_unique
    (vs : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) :
    ∃ A : QStar, OmegaFiniteDtNMatrixAction vs g x A ∧
      ∀ B : QStar, OmegaFiniteDtNMatrixAction vs g x B → B = A := by
  obtain ⟨A, hA⟩ := omegaFiniteTerminalFlux_exists vs hne g x
  refine ⟨A, (omegaFiniteTerminalFlux_matrix_iff vs hne g x hx A).mp hA, ?_⟩
  intro B hB
  exact omegaFiniteTerminalFlux_unique vs g x B A
    ((omegaFiniteTerminalFlux_matrix_iff vs hne g x hx B).mpr hB) hA

theorem omegaFiniteDtNMatrixAction_row_independent
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero)
    (K L : OmegaNode TreeN.zero → QStar)
    (hK : ∀ y, InL y vs → OmegaFiniteDtNEntry vs x y (K y))
    (hL : ∀ y, InL y vs → OmegaFiniteDtNEntry vs x y (L y)) :
    sumL (FTree.dedupL vs) (fun y => K y * g y) =
      sumL (FTree.dedupL vs) (fun y => L y * g y) := by
  apply sumL_congr
  intro y hy
  have hyv : InL y vs := (FTree.mem_dedupL vs y).mp hy
  exact congrArg (fun a : QStar => a * g y)
    (omegaFiniteDtNEntry_unique vs x y (K y) (L y)
      (hK y hyv) (hL y hyv))

end Rootless
end LocalStar
