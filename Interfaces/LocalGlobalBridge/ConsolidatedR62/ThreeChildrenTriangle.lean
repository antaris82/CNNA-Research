-- R62: Finite arity >= 3 supplies an actual three-child witness.
-- Candidate only; uses the original `Child` carrier, no Nat/Fin/mathlib.
import ConsolidatedR61.StarTriangle

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

/-- The third child index (2) is constructed from the original PathLT witness. -/
def r62ThirdChild {b : TreeN} (h : TreeN.PathLT TreeN.two b) : Child b :=
  ⟨TreeN.two, h⟩

/-- Distinct child symbols from any intrinsic arity satisfying 3 <= b. -/
theorem r62_threeChildren_of_ge_three {b : TreeN}
    (h3 : TreeN.PathLE (TreeN.succ TreeN.two) b) :
    ∃ i j k : Child b, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  let h0 : TreeN.PathLT TreeN.zero b :=
    TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.two) h3
  let h1 : TreeN.PathLT TreeN.one b :=
    TreeN.lt_of_lt_of_le
      (TreeN.lt_trans (TreeN.lt_succ_self TreeN.one)
        (TreeN.lt_succ_self TreeN.two)) h3
  let h2 : TreeN.PathLT TreeN.two b :=
    TreeN.lt_of_lt_of_le (TreeN.lt_succ_self TreeN.two) h3
  refine ⟨Child.first h0, Child.second h1, r62ThirdChild h2,
    Child.first_ne_second h0 h1, ?_, ?_⟩
  · intro h
    exact nomatch congrArg Child.idx h
  · intro h
    exact nomatch congrArg Child.idx h

/-- The actual Omega vertices, not just their word coordinates, are distinct. -/
theorem r62_starLeafVertex_ne
    {b : TreeN} (hb : TreeN.PathLT TreeN.zero b)
    (v : Word (Child b)) (origin : TreeZ) (i j : Child b)
    (hij : i ≠ j) :
    omegaChartVertex (r57StarChart hb v origin) (i :: v) ≠
      omegaChartVertex (r57StarChart hb v origin) (j :: v) := by
  intro he
  have hw : (i :: v) = (j :: v) :=
    omegaChartVertex_injective (r57StarChart hb v origin) he
  apply hij
  injection hw

/-- The existential three-leaf version removes pairwise-distinctness as an
    additional premise; only b >= 3 and the real finite R57 star chart remain. -/
theorem r62_starTriangle_realized_of_ge_three
    {b : TreeN} (h3 : TreeN.PathLE (TreeN.succ TreeN.two) b)
    (v : Word (Child b)) (origin : TreeZ) :
    ∃ (i j k : Child b),
      let hb : TreeN.PathLT TreeN.zero b :=
        TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.two) h3
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      r60StarChartMatrix hb v origin
        (omegaChartVertex (r57StarChart hb v origin) (i :: v))
        (omegaChartVertex (r57StarChart hb v origin) (j :: v)) = -inv (natCast b) ∧
      r60StarChartMatrix hb v origin
        (omegaChartVertex (r57StarChart hb v origin) (j :: v))
        (omegaChartVertex (r57StarChart hb v origin) (k :: v)) = -inv (natCast b) ∧
      r60StarChartMatrix hb v origin
        (omegaChartVertex (r57StarChart hb v origin) (k :: v))
        (omegaChartVertex (r57StarChart hb v origin) (i :: v)) = -inv (natCast b) := by
  obtain ⟨i,j,k,hij,hjk,hki⟩ := r62_threeChildren_of_ge_three h3
  let hb : TreeN.PathLT TreeN.zero b :=
    TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.two) h3
  refine ⟨i,j,k, hij, hjk, hki, ?_⟩
  exact r60_starTriangle_offdiag_of_three_distinct hb v origin i j k hij hjk hki

/-- All three effective couplings are nonzero at every positive arity. -/
theorem r62_starOffdiag_nonzero {b : TreeN}
    (hb : TreeN.PathLT TreeN.zero b) :
    -(inv (natCast b : QStar)) ≠ 𝟘 := by
  have hpos : (𝟘 : QStar) < natCast b := natCast_pos hb
  have hnonzero : inv (natCast b : QStar) ≠ 𝟘 :=
    inv_ne_zero (ne_zero_of_pos hpos)
  intro h
  have hn := congrArg (fun x : QStar => -x) h
  rw [neg_neg, neg_zero] at hn
  exact hnonzero hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r62_threeChildren_of_ge_three
#print axioms LocalStar.Rootless.r62_starLeafVertex_ne
#print axioms LocalStar.Rootless.r62_starTriangle_realized_of_ge_three

#print axioms LocalStar.Rootless.r62_starOffdiag_nonzero
