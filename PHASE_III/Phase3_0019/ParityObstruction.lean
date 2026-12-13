import Phase3_0019.LimitRigidity
import Phase3_0006.NamedSeries
import Phase3_0009.ProjectionLimits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "P" => p3gPrefix
local notation "M" => (fun n => p3iPairMask o b x ρ (p3iCutMask n))
local notation "S" => SComplex.sumRL
local notation "H" => p3pRectangle o b x ρ
local notation "ev" => p3gTwice

theorem p3s_invariant_column (T : V → V) (n i : TreeN) (hc : p3oCutCompatible o b x ρ T n)
    (hi : TreeN.PathLT i n) : S (P n) (p3pTransfer o b x ρ T i) = E (T (u i)) (T (u i)) := by
  have h := hc (u i)
  dsimp only at h
  rw [p3i_pair_mask_unit_fixed o b x ρ (p3iCutMask n) i (show p3iCutMask n i = true from decide_eq_true hi)] at h
  have he := congrArg R h
  rw [p3i_pair_mask_realizes_projection] at he
  have hE := congrArg (omegaHaarCompletion_energy o) he
  rw [← omegaHaarCompletion_pair_self o (R (T (u i)))] at hE
  unfold p3gFiniteProjection at hE
  rw [p3f_unit_sum_energy o b x ρ _ (p3g_prefix_nodup n)] at hE
  exact hE.symm

theorem p3s_invariant_isometry_saturates (T : V → V) (hi : ∀ X, E (T X) (T X) = E X X)
    (n : TreeN) (hc : p3oCutCompatible o b x ρ T n) : H T (P n) (P n) = S (P n) (fun _ => 𝟙) := by
  unfold p3pRectangle
  apply SComplex.sumRL_congr
  intro i hm
  rw [p3s_invariant_column o b x ρ T n i hc ((p3g_prefix_mem _ _).1 hm),hi,p3i_pair_unit_energy]

theorem p3s_no_odd_cut (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) = E X X) (n : TreeN) :
    ¬ p3oCutCompatible o b x ρ T (TreeN.succ (ev n)) := by
  intro hc
  have h := p3r_odd_bound o b x ρ T hs (fun X => by rw [hi]; exact TreeR.le_refl _) n
  rw [p3s_invariant_isometry_saturates o b x ρ T hi _ hc] at h
  change (𝟙 : TreeR QStar)+S (P (ev n)) (fun _ => 𝟙) ≤ S (P (ev n)) (fun _ => 𝟙) at h
  have h' := TreeR.add_le_add_right (-S (P (ev n)) (fun _ => (𝟙 : TreeR QStar))) h
  rw [add_assoc,add_neg_cancel,add_zero] at h'
  exact TreeR.not_lt_of_le h' TreeR.zero_lt_one

theorem p3s_compatible_cut_even (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) = E X X) (n : TreeN) (hc : p3oCutCompatible o b x ρ T n) :
    ∃ k, n = ev k := by
  rcases p3i_index_cases n with h | ⟨k,hk⟩
  · exact h
  · rw [hk] at hc
    exact False.elim (p3s_no_odd_cut o b x ρ T hs hi k hc)

theorem p3s_greatest_cut_family (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) = E X X) (n : TreeN) (hc : p3oCutCompatible o b x ρ T n) :
    p3oCutCompatible o b x ρ (p3hPairJ o b x ρ) n := by
  obtain ⟨k,rfl⟩ := p3s_compatible_cut_even o b x ρ T hs hi n hc
  exact p3o_J_even_cut o b x ρ k

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3s_invariant_column
#print axioms LocalStar.Rootless.p3s_invariant_isometry_saturates
#print axioms LocalStar.Rootless.p3s_no_odd_cut
#print axioms LocalStar.Rootless.p3s_compatible_cut_even
#print axioms LocalStar.Rootless.p3s_greatest_cut_family
