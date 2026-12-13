import Phase3_0014.BandwidthSelection
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.ProjectionLimits
import Phase3_0004.ChainGeometry
import Phase3_0009.PairMasks
import Phase3_0009.PairDynamics
import Phase3_0013.OrderedPair
import Phase3_0011.MatrixUnits
import Phase3_0007.PairedSeries
import Phase3_0010.DiagonalObstruction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "ev" => p3gTwice
local notation "P" => (fun n => p3iPairMask o b x ρ (p3iCutMask n))

def p3oCutCompatible (T : V → V) (n : TreeN) : Prop :=
  ∀ A, T (P n A) = P n (T A)

def p3oEvenCutCompatible (T : V → V) : Prop :=
  ∀ n, p3oCutCompatible o b x ρ T (ev n)

theorem p3o_J_even_cut : p3oEvenCutCompatible o b x ρ J := by
  intro n A
  exact p3i_mask_commutes_J o b x ρ (p3iCutMask (ev n)) (p3i_even_cut_mask n) A

theorem p3o_cut_cross_zero_at (T : V → V) (n : TreeN) (hc : p3oCutCompatible o b x ρ T n)
    (i j : TreeN) (hi : TreeN.PathLT i n) (hj : ¬ TreeN.PathLT j n) :
    c (T (u i)) j = 𝟘 := by
  have hfix := p3i_pair_mask_unit_fixed o b x ρ (p3iCutMask n) i (show p3iCutMask n i = true from decide_eq_true hi)
  have he := hc (u i)
  dsimp only at he
  rw [hfix] at he
  have h := congrArg (fun A => c A j) he
  change c (T (u i)) j = c (P n (T (u i))) j at h
  rw [p3i_pair_mask_coeff,show p3iCutMask n j = false from decide_eq_false hj] at h
  exact h

theorem p3o_cut_cross_zero (T : V → V) (hc : p3oEvenCutCompatible o b x ρ T)
    (n i j : TreeN) (hi : TreeN.PathLT i (ev n)) (hj : ¬ TreeN.PathLT j (ev n)) :
    c (T (u i)) j = 𝟘 :=
  p3o_cut_cross_zero_at o b x ρ T (ev n) (hc n) i j hi hj

theorem p3o_even_cut_column (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hc : p3oEvenCutCompatible o b x ρ T) (n j : TreeN) (hj : j ≠ TreeN.succ (ev n)) :
    c (T (u (ev n))) j = 𝟘 := by
  rcases TreeN.lt_or_eq_or_gt j (ev n) with h | h | h
  · rw [p3n_skew_coeff o b x ρ T hs, p3o_cut_cross_zero o b x ρ T hc n j (ev n) h (TreeN.lt_irrefl _),neg_zero]
  · subst j; exact p3n_skew_diagonal o b x ρ T hs _
  · have hh : TreeN.PathLT (TreeN.succ (ev n)) j := by
      rcases TreeN.lt_or_eq_or_gt (TreeN.succ (ev n)) j with ht | ht | ht
      · exact ht
      · exact False.elim (hj ht.symm)
      · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ ht) h)
    have hi : TreeN.PathLT (ev n) (ev (TreeN.succ n)) := TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)
    have hj' : ¬ TreeN.PathLT j (ev (TreeN.succ n)) := TreeN.not_lt_of_le (TreeN.succ_le_of_lt hh)
    exact p3o_cut_cross_zero o b x ρ T hc (TreeN.succ n) (ev n) j hi hj'

theorem p3o_odd_cut_column (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hc : p3oEvenCutCompatible o b x ρ T) (n j : TreeN) (hj : j ≠ ev n) :
    c (T (u (TreeN.succ (ev n)))) j = 𝟘 := by
  rcases TreeN.lt_or_eq_or_gt j (ev n) with h | h | h
  · have hn : ¬ TreeN.PathLT (TreeN.succ (ev n)) (ev n) := TreeN.not_lt_of_le (TreeN.le_of_lt (TreeN.lt_succ_self _))
    rw [p3n_skew_coeff o b x ρ T hs,p3o_cut_cross_zero o b x ρ T hc n j (TreeN.succ (ev n)) h hn,neg_zero]
  · exact False.elim (hj h)
  · rcases TreeN.lt_or_eq_or_gt (TreeN.succ (ev n)) j with ht | ht | ht
    · have hi : TreeN.PathLT (TreeN.succ (ev n)) (ev (TreeN.succ n)) := TreeN.lt_succ_self _
      have hn : ¬ TreeN.PathLT j (ev (TreeN.succ n)) := TreeN.not_lt_of_le (TreeN.succ_le_of_lt ht)
      exact p3o_cut_cross_zero o b x ρ T hc (TreeN.succ n) (TreeN.succ (ev n)) j hi hn
    · rw [← ht]; exact p3n_skew_diagonal o b x ρ T hs _
    · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ ht) h)

theorem p3o_even_cut_implies_band (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hc : p3oEvenCutCompatible o b x ρ T) : p3nBandOne o b x ρ T := by
  intro i j _ hj hp
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · exact p3o_even_cut_column o b x ρ T hs hc n j hj
  · exact p3o_odd_cut_column o b x ρ T hs hc n j (fun h => hp (congrArg TreeN.succ h))

theorem p3o_prefix_unique (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) = E A A) (hq : ∀ A, T (T A) = A₋ A)
    (hc : p3oEvenCutCompatible o b x ρ T) (ha : p3nResponseAligned o b x ρ T) (A : V) : T A = J A := by
  refine p3m_ordered_J_unique o b x ρ T ?_ A
  refine ⟨hs,hi,hq,fun n => ⟨𝟙,TreeR.le_of_lt TreeR.zero_lt_one,?_⟩⟩
  rw [p3h_pair_scale_one]
  exact p3n_unit_column_positive o b x ρ T hi ha (ev n) (fun j hj => p3o_even_cut_column o b x ρ T hs hc n j hj)

theorem p3o_even_cut_signed_column (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) = E A A) (hc : p3oEvenCutCompatible o b x ρ T) (n : TreeN) :
    ∃ a : TreeR QStar, a*a = 𝟙 ∧ T (u (ev n)) = Aₛ a (u (TreeN.succ (ev n))) := by
  let a := c (T (u (ev n))) (TreeN.succ (ev n))
  have he : T (u (ev n)) = Aₛ a (u (TreeN.succ (ev n))) :=
    p3n_single_column o b x ρ _ _ (fun j hj => p3o_even_cut_column o b x ρ T hs hc n j hj)
  have hn := hi (u (ev n))
  rw [he,p3m_pair_scale_left,p3h_pair_E_scale_right,p3i_pair_unit_energy,mul_one,p3i_pair_unit_energy] at hn
  exact ⟨a,hn,he⟩

theorem p3o_no_odd_extension (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B))
    (hi : ∀ A, E (T A) (T A) = E A A) (hc : p3oEvenCutCompatible o b x ρ T) (n : TreeN) :
    ¬ p3oCutCompatible o b x ρ T (TreeN.succ (ev n)) := by
  intro h
  have hz := p3o_cut_cross_zero_at o b x ρ T _ h (ev n) (TreeN.succ (ev n)) (TreeN.lt_succ_self _) (TreeN.lt_irrefl _)
  obtain ⟨a,ha,he⟩ := p3o_even_cut_signed_column o b x ρ T hs hi hc n
  rw [he,p3i_coeff_scale,p3k_unit_coefficient_self,mul_one] at hz
  rw [hz,zero_mul] at ha
  exact TreeR.zero_ne_one ha

theorem p3o_even_cut_realization (T : V → V) : p3oEvenCutCompatible o b x ρ T ↔
    ∀ n A, p3hPairRealize o b x ρ (T (P (ev n) A)) =
      p3dProjector o b (x::ρ) (ev n) (p3hPairRealize o b x ρ (T A)) := by
  constructor
  · intro h n A
    rw [h n A, p3i_stage_realizes_cut]
  · intro h n A
    apply p3h_pair_realize_injective o b x ρ
    rw [← p3i_stage_realizes_cut]
    exact h n A

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3oCutCompatible
#print axioms LocalStar.Rootless.p3oEvenCutCompatible
#print axioms LocalStar.Rootless.p3o_J_even_cut
#print axioms LocalStar.Rootless.p3o_cut_cross_zero_at
#print axioms LocalStar.Rootless.p3o_cut_cross_zero
#print axioms LocalStar.Rootless.p3o_even_cut_column
#print axioms LocalStar.Rootless.p3o_odd_cut_column
#print axioms LocalStar.Rootless.p3o_even_cut_implies_band
#print axioms LocalStar.Rootless.p3o_prefix_unique
#print axioms LocalStar.Rootless.p3o_even_cut_signed_column
#print axioms LocalStar.Rootless.p3o_no_odd_extension
#print axioms LocalStar.Rootless.p3o_even_cut_realization
