import ConsolidatedR58.StarOmegaG173

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

/-- R60 conditional three-leaf graph candidate. Existence of three children,
    nonzero entry and b = 3 remain separate obligations. -/
def r60StarChartMatrix {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ) :
    OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar :=
  omegaFiniteDtNMatrix
    (omegaChartVertex (r57StarChart hb v origin) (Child.first hb :: v))
    (r57ChartTerminalImages (r57StarChart hb v origin))
    (r57_star_anchor_mem hb v origin)

theorem r60_starTriangle_offdiag_of_three_distinct
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ)
    (i j k : Child b) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    r60StarChartMatrix hb v origin (omegaChartVertex (r57StarChart hb v origin) (i :: v)) (omegaChartVertex (r57StarChart hb v origin) (j :: v)) = -inv (natCast b) ∧
    r60StarChartMatrix hb v origin (omegaChartVertex (r57StarChart hb v origin) (j :: v)) (omegaChartVertex (r57StarChart hb v origin) (k :: v)) = -inv (natCast b) ∧
    r60StarChartMatrix hb v origin (omegaChartVertex (r57StarChart hb v origin) (k :: v)) (omegaChartVertex (r57StarChart hb v origin) (i :: v)) = -inv (natCast b) := by
  exact ⟨r57C_starOmega_G173_offdiag hb v origin i j hij,
    r57C_starOmega_G173_offdiag hb v origin j k hjk,
    r57C_starOmega_G173_offdiag hb v origin k i hki⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r60_starTriangle_offdiag_of_three_distinct
